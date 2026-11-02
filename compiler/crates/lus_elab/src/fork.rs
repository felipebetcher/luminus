//! A copy of the process, made to decide part of the holes of a definition
//! beside the elaborator. The copy shares every page with the process until
//! one of them writes it, so it starts with the whole state of the
//! elaborator at once, and gives back only bytes.
#![allow(unsafe_code)]

/// A copy that runs, and the end of the pipe its bytes come through.
pub struct Child {
    pid: libc::pid_t,
    read: libc::c_int,
}

/// Makes a copy of the process that runs `body` and writes what it gives
/// to a pipe, then leaves without running any destructor. `None` where the
/// system made no copy, and then nothing ran.
pub fn spawn(body: impl FnOnce() -> Vec<u8>) -> Option<Child> {
    let mut ends: [libc::c_int; 2] = [0; 2];
    // SAFETY: `ends` is an array of two descriptors, as `pipe` asks.
    if unsafe { libc::pipe(ends.as_mut_ptr()) } != 0 {
        return None;
    }
    let [read, write] = ends;
    // SAFETY: the copy runs only `body` and the calls below, then `_exit`:
    // it never returns into the caller, never joins or signals another
    // thread, and leaves without running destructors that could reach
    // state another thread held when the copy was made.
    let pid = unsafe { libc::fork() };
    if pid < 0 {
        close(read);
        close(write);
        return None;
    }
    if pid == 0 {
        close(read);
        let bytes = body();
        let mut at = 0usize;
        while at < bytes.len() {
            let rest = bytes.get(at..).unwrap_or_default();
            // SAFETY: `rest` is a live slice of `bytes` and its length is
            // the count written from it.
            let wrote = unsafe { libc::write(write, rest.as_ptr().cast(), rest.len()) };
            if wrote <= 0 {
                break;
            }
            at = at.saturating_add(usize::try_from(wrote).unwrap_or(0));
        }
        // SAFETY: `_exit` ends the copy at once, which is what it is for.
        unsafe { libc::_exit(0) }
    }
    close(write);
    Some(Child { pid, read })
}

/// Waits for a copy and gives what it wrote.
pub fn join(child: Child) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut buffer = vec![0u8; 1 << 16];
    loop {
        // SAFETY: `buffer` is live and writable for its whole length.
        let got = unsafe { libc::read(child.read, buffer.as_mut_ptr().cast(), buffer.len()) };
        if got <= 0 {
            break;
        }
        let got = usize::try_from(got).unwrap_or(0);
        bytes.extend_from_slice(buffer.get(..got).unwrap_or_default());
    }
    close(child.read);
    let mut status = 0;
    // SAFETY: `pid` is a child of this process that was not waited for.
    unsafe { libc::waitpid(child.pid, &mut status, 0) };
    bytes
}

/// Waits for every copy that ended and was not waited for.
pub fn reap() {
    let mut status = 0;
    // SAFETY: waiting with `WNOHANG` for any child never blocks and only
    // takes back children that ended.
    while unsafe { libc::waitpid(-1, &mut status, libc::WNOHANG) } > 0 {}
}

fn close(descriptor: libc::c_int) {
    // SAFETY: the descriptor is one of the pipe's own, closed once.
    unsafe { libc::close(descriptor) };
}
