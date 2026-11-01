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

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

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
    /// Whether runs take and keep images.
    pub(crate) on: bool,
    list: Vec<Image>,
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
