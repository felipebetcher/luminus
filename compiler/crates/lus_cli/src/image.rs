//! Images of the elaborated library, kept in memory between the runs of one
//! command.
//!
//! What a module's elaboration leaves depends on its text and on the
//! modules before it in the session, and on nothing after it: an import is
//! never elaborated after its importer, and the session interns the names of
//! each module and reads its file in the order of the modules
//! (`session_of`). So the run as it stood when a module of the library was
//! left serves every later run whose session starts with the same modules,
//! of the same texts, in the same order. Such a run starts from a copy of it
//! and elaborates only the modules after. The kernel checks every global of
//! the run as before, those of the image included: an image saves the
//! elaborator's work and is never a reason to accept a definition.
//!
//! An image is also written to a directory, so that another process starts
//! from it ([`Disk`]): one file for the run of modules the library holds
//! before the first module that is not of the library, named by a hash of
//! the identity of the compiler and the keys of those modules. A file is
//! read only when its identity, its keys and the sum of its bytes are those
//! asked for, and the bytes are read whole; anything else, or a file that
//! cannot be read, is ignored and the run elaborates from the start.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};

use lus_image::{Image as _, Reader, Writer};

use lus_elab::Session;
use lus_elab::passes::Passed;
use lus_elab::session::ModuleState;
use lus_elab::top::Elaboration;

/// What identifies one module of a session for an image: its name, its path,
/// a hash of its text, and whether it is checked.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct ModuleKey {
    name: String,
    path: String,
    text: u64,
    checked: bool,
}

impl ModuleKey {
    /// The path of the module's file.
    pub(crate) fn path(&self) -> &str {
        &self.path
    }
}

/// The keys of the modules of a session, in its order.
pub(crate) fn keys_of(session: &Session) -> Vec<ModuleKey> {
    session
        .modules()
        .iter()
        .map(|module| {
            let mut hasher = DefaultHasher::new();
            session.sources.text(module.file).hash(&mut hasher);
            ModuleKey {
                name: module.name.clone(),
                path: session.sources.path(module.file).to_string(),
                text: hasher.finish(),
                checked: module.state == ModuleState::Ok,
            }
        })
        .collect()
}

lus_image::image_struct!(ModuleKey {
    name,
    path,
    text,
    checked
});

/// One image: the run as it stood when the last module of `key` was left,
/// with what the passes had found.
pub(crate) struct Image {
    key: Vec<ModuleKey>,
    run: Elaboration<'static>,
    passed: Passed,
}

/// The images taken so far.
#[derive(Default)]
pub(crate) struct Images {
    /// Whether runs take and keep images in memory.
    pub(crate) on: bool,
    list: Vec<Image>,
    /// The directory images are written to and read from, when there is one.
    pub(crate) disk: Option<Disk>,
}

impl Images {
    /// The image of the longest run of modules that starts `keys`, with
    /// how many modules it holds.
    pub(crate) fn best(&self, keys: &[ModuleKey]) -> Option<(&Image, usize)> {
        self.list
            .iter()
            .filter(|image| keys.starts_with(&image.key))
            .max_by_key(|image| image.key.len())
            .map(|image| (image, image.key.len()))
    }

    /// Keeps an image of `run` as it stands, the modules of `keys` left.
    pub(crate) fn keep(&mut self, keys: &[ModuleKey], run: &Elaboration<'static>, passed: &Passed) {
        if self.list.iter().any(|image| image.key == keys) {
            return;
        }
        self.list.push(Image {
            key: keys.to_vec(),
            run: run.clone(),
            passed: passed.clone(),
        });
    }
}

impl Image {
    /// A copy of the run of the image, read over `session`.
    pub(crate) fn start<'s>(&self, session: &'s Session) -> (Elaboration<'s>, Passed) {
        (self.run.clone().over(session), self.passed.clone())
    }
}

/// The directory of the images of other processes, and what identifies the
/// compiler that writes and reads them: the format of the file, the
/// version of the compiler, and the size and the time of the last change
/// of its binary. A compiler built again is another compiler, and reads no
/// image of the one before.
pub(crate) struct Disk {
    dir: PathBuf,
    identity: u64,
}

/// The first bytes of an image file: what it is and the version of its
/// format.
const MAGIC: &[u8; 8] = b"LUSIMG01";

impl Disk {
    /// The directory `LUS_IMAGE_DIR` names, when it is set and the binary
    /// of the compiler can be read.
    pub(crate) fn from_env() -> Option<Disk> {
        let dir = PathBuf::from(std::env::var_os("LUS_IMAGE_DIR").filter(|dir| !dir.is_empty())?);
        let exe = std::env::current_exe().ok()?;
        let meta = std::fs::metadata(exe).ok()?;
        let changed = meta
            .modified()
            .ok()?
            .duration_since(std::time::UNIX_EPOCH)
            .ok()?;
        let mut hasher = DefaultHasher::new();
        MAGIC.hash(&mut hasher);
        env!("CARGO_PKG_VERSION").hash(&mut hasher);
        meta.len().hash(&mut hasher);
        changed.as_nanos().hash(&mut hasher);
        Some(Disk {
            dir,
            identity: hasher.finish(),
        })
    }

    /// The file of the image of the modules of `keys`.
    fn file(&self, keys: &[ModuleKey]) -> PathBuf {
        let mut hasher = DefaultHasher::new();
        self.identity.hash(&mut hasher);
        for key in keys {
            key.name.hash(&mut hasher);
            key.path.hash(&mut hasher);
            key.text.hash(&mut hasher);
            key.checked.hash(&mut hasher);
        }
        self.dir.join(format!("{:016x}.lusimg", hasher.finish()))
    }

    /// The run of the longest image of the directory whose modules start
    /// `keys`, read over `session`, with what the passes had found and how
    /// many modules it holds. Only a prefix that ends in the library and
    /// leaves a module after it is looked for.
    pub(crate) fn start(
        &self,
        session: &'static Session,
        keys: &[ModuleKey],
        library: &str,
    ) -> Option<(Elaboration<'static>, Passed, usize)> {
        let last = last_of_library(keys, library)?;
        let prefix = keys.get(..=last)?;
        let bytes = std::fs::read(self.file(prefix)).ok()?;
        let (run, passed) = self.read(session, prefix, &bytes)?;
        Some((run, passed, prefix.len()))
    }

    /// The run in `bytes`, when they are an image of this compiler of the
    /// modules of `keys`, whole and unchanged.
    fn read(
        &self,
        session: &'static Session,
        keys: &[ModuleKey],
        bytes: &[u8],
    ) -> Option<(Elaboration<'static>, Passed)> {
        let mut r = Reader::new(bytes);
        if r.take(MAGIC.len()).ok()? != MAGIC || r.u64().ok()? != self.identity {
            return None;
        }
        if Vec::<ModuleKey>::get(&mut r).ok()? != keys {
            return None;
        }
        let sum = r.u64().ok()?;
        let len = usize::try_from(r.u64().ok()?).ok()?;
        let body = r.take(len).ok()?;
        if r.left() != 0 || lus_image::checksum(body) != sum {
            return None;
        }
        let mut r = Reader::new(body);
        let run = Elaboration::from_image(session, &mut r).ok()?;
        let passed = Passed::get(&mut r).ok()?;
        (r.left() == 0).then_some((run, passed))
    }

    /// Writes the image of `run`, the modules of `keys` left, unless the
    /// run cannot be written as it stands. The file is written whole under
    /// another name first and then renamed, so a reader finds the whole
    /// file or none.
    pub(crate) fn write(&self, keys: &[ModuleKey], run: &Elaboration<'static>, passed: &Passed) {
        let began = std::time::Instant::now();
        let mut body = Writer::new();
        run.put_image(&mut body);
        passed.put(&mut body);
        let body = match body.finish() {
            Ok(body) => body,
            Err(why) => {
                if std::env::var_os("LUS_IMAGE_SAY").is_some() {
                    eprintln!("lus: no image written: {why}");
                }
                return;
            }
        };
        let mut w = Writer::new();
        keys.to_vec().put(&mut w);
        let Ok(head) = w.finish() else {
            return;
        };
        let mut bytes = Vec::with_capacity(body.len() + head.len() + 32);
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&self.identity.to_le_bytes());
        bytes.extend_from_slice(&head);
        bytes.extend_from_slice(&lus_image::checksum(&body).to_le_bytes());
        bytes.extend_from_slice(&(body.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&body);
        let file = self.file(keys);
        let written = write_whole(&self.dir, &file, &bytes);
        if std::env::var_os("LUS_IMAGE_SAY").is_some() {
            match written {
                Ok(()) => eprintln!(
                    "lus: image written: {} modules, {} bytes, {:.1} ms",
                    keys.len(),
                    bytes.len(),
                    began.elapsed().as_secs_f64() * 1000.0
                ),
                Err(why) => eprintln!("lus: no image written: {why}"),
            }
        }
    }
}

/// Writes `bytes` to `file` in `dir` through a file of its own, renamed
/// once it is whole.
fn write_whole(dir: &Path, file: &Path, bytes: &[u8]) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    let partial = file.with_extension(format!("{}.part", std::process::id()));
    std::fs::write(&partial, bytes)?;
    std::fs::rename(&partial, file).inspect_err(|_| {
        let _ = std::fs::remove_file(&partial);
    })
}

/// The place of the last module of the library before the first one that
/// is not of it, when one follows: the image a run of `keys` writes and
/// reads.
pub(crate) fn last_of_library(keys: &[ModuleKey], library: &str) -> Option<usize> {
    let outside = keys
        .iter()
        .position(|key| !key.path.starts_with(library))
        .unwrap_or(keys.len().saturating_sub(1));
    outside.checked_sub(1)
}
