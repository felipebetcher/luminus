//! Leaves and layout of a closed type: the runtime types a value of it is made
//! of, and how it sits in memory as a C struct (`lang.md` 5). This is where
//! the variant of a type of two constructors or more and the struct of a
//! record are made, once for each closed type, and where a type with no
//! layout is found (LUS6002).
