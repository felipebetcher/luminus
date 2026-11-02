//! Processes: a fork of this one, its end, and the wait for one
//! (`crate::parallel`).
#![allow(unsafe_code)]

unsafe extern "C" {
    fn fork() -> i32;
    fn _exit(status: i32) -> !;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
}

/// Forks this process: `Some(0)` in the child, the child's id in the
/// parent, and `None` where no child could be made.
pub(crate) fn fork_pid() -> Option<i32> {
    // SAFETY: `fork` takes no argument. The child holds only the thread
    // that forked; it touches no lock another thread may hold but the
    // allocator's, which jemalloc takes and gives back around a fork (its
    // `pthread_atfork` handlers), and it ends with `_exit`, so no
    // destructor or handler of the parent runs in it.
    let pid = unsafe { fork() };
    (pid >= 0).then_some(pid)
}

/// Waits for one child to end.
pub(crate) fn wait_for(pid: i32) {
    let mut status = 0;
    // SAFETY: `status` is a live `i32` the call writes once; `pid` is a
    // child of this process and `0` blocks until it ends.
    let _ = unsafe { waitpid(pid, &raw mut status, 0) };
}

/// Ends the child at once, with no destructor, no handler of `atexit`
/// and no flush of buffers it shares with its parent.
pub(crate) fn exit_now() -> ! {
    // SAFETY: `_exit` takes a status and never returns; it is safe in a
    // forked child, where `exit` would run the parent's handlers.
    unsafe { _exit(0) }
}
