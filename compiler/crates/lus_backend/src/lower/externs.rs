//! The externs the backend knows: each one that `lang.md` 5 calls an
//! instruction is written in place with the size of its type filled in, and
//! every other extern reached at runtime is a C symbol that receives the
//! leaves of its runtime arguments.
