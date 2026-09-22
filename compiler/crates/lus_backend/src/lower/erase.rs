//! Erasure, asked as a judgment and never run as a pass: whether a binder, a
//! binding, a field, a loop state or a definition exists at runtime, and what
//! kind of `match` a `match` is. The answer rests on the marks (`lang.md` 1.2)
//! and on the size of the type at the instance (`lang.md` 3.3), and on nothing
//! else (`lang.md` 5).
