//! The body of one instance of a definition, lowered to the blocks of one
//! function: each term becomes the values of its leaves, a `match` on a
//! variant a switch, a `loop` a block and a jump, a lambda a function of its
//! own, and a call in tail position within one recursion cycle a jump
//! (`lang.md` 5).
