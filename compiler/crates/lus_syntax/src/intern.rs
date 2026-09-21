//! The interner: every name of a run becomes a small number.

use std::collections::HashMap;
use std::num::NonZeroU32;

/// One interned text. The index into the interner is the number minus one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Symbol(NonZeroU32);

/// Holds the text of every symbol of a run. One interner serves the whole run.
#[derive(Default)]
pub struct Interner {
    texts: Vec<Box<str>>,
    /// From the text to its symbol. It is never iterated, so no output of the
    /// compiler can depend on the order of a hash map.
    symbols: HashMap<Box<str>, Symbol>,
}

impl Interner {
    /// An interner that holds nothing.
    pub fn new() -> Self {
        Interner::default()
    }

    /// The symbol of `text`, the same one on every call with the same text.
    pub fn intern(&mut self, text: &str) -> Symbol {
        if let Some(&symbol) = self.symbols.get(text) {
            return symbol;
        }
        let stored: Box<str> = Box::from(text);
        self.texts.push(stored.clone());
        // The count is the index plus one, so it is never zero. A run interns
        // at most one symbol for each token, so it stays far below `u32::MAX`.
        let count = u32::try_from(self.texts.len()).unwrap_or(u32::MAX);
        let symbol = Symbol(NonZeroU32::new(count).unwrap_or(NonZeroU32::MAX));
        self.symbols.insert(stored, symbol);
        symbol
    }

    /// The text of `sym`. A symbol from another interner gives the empty text.
    pub fn get(&self, sym: Symbol) -> &str {
        let index = sym.0.get() as usize - 1;
        self.texts.get(index).map_or("", |text| &**text)
    }

    /// How many symbols the interner holds.
    pub fn len(&self) -> usize {
        self.texts.len()
    }

    /// True when the interner holds no symbol.
    pub fn is_empty(&self) -> bool {
        self.texts.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_same_text_gives_the_same_symbol() {
        let mut interner = Interner::new();
        let first = interner.intern("vec");
        let second = interner.intern("vec");
        assert_eq!(first, second);
        assert_eq!(interner.len(), 1);
    }

    #[test]
    fn two_texts_give_two_symbols() {
        let mut interner = Interner::new();
        let vec = interner.intern("vec");
        let nat = interner.intern("Nat");
        assert_ne!(vec, nat);
        assert_eq!(interner.get(vec), "vec");
        assert_eq!(interner.get(nat), "Nat");
        assert_eq!(interner.len(), 2);
    }

    #[test]
    fn a_new_interner_is_empty() {
        let interner = Interner::new();
        assert!(interner.is_empty());
        assert_eq!(interner.len(), 0);
    }

    #[test]
    fn the_empty_text_is_a_text_like_any_other() {
        let mut interner = Interner::new();
        let empty = interner.intern("");
        assert_eq!(interner.get(empty), "");
        assert_eq!(interner.intern(""), empty);
        assert_eq!(interner.len(), 1);
    }

    #[test]
    fn a_symbol_of_another_interner_gives_the_empty_text() {
        let mut one = Interner::new();
        let mut other = Interner::new();
        let _ = other.intern("a");
        let b = other.intern("b");
        let a = one.intern("a");
        assert_eq!(one.get(a), "a");
        assert_eq!(one.get(b), "");
    }

    #[test]
    fn a_symbol_is_four_bytes_and_an_option_of_one_too() {
        assert_eq!(size_of::<Symbol>(), 4);
        assert_eq!(size_of::<Option<Symbol>>(), 4);
    }

    #[test]
    fn many_texts_keep_their_own_symbol() {
        let mut interner = Interner::new();
        let mut symbols = Vec::new();
        for index in 0..1000u32 {
            symbols.push(interner.intern(&format!("name{index}")));
        }
        for (index, symbol) in symbols.iter().enumerate() {
            assert_eq!(interner.get(*symbol), format!("name{index}"));
        }
        assert_eq!(interner.len(), 1000);
        // Interning them again finds them and adds nothing.
        for (index, symbol) in symbols.iter().enumerate() {
            assert_eq!(interner.intern(&format!("name{index}")), *symbol);
        }
        assert_eq!(interner.len(), 1000);
    }
}
