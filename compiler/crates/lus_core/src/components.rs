//! The strongly connected components of a graph. Termination reads them
//! over the globals that mention each other (`lang.md` 2.8), the cycles of
//! the items of a file over their mentions (2.2), and the check of the
//! universe levels over their constraints (1.4).

/// The strongly connected components of a graph over `0..count`, where
/// `edges[a]` lists the nodes `a` points to. A component comes after every
/// component it points into, and the members of a component come in the
/// order of their numbers.
///
/// This is Tarjan's algorithm with a stack of its own, so a graph of
/// thousands of nodes never goes deep on the machine stack.
///
/// # Cost
///
/// Visits every node and every edge once: linear in `count` plus the number of
/// edges. Each component is sorted, so a component of `k` members costs `k log
/// k`. It allocates the state of `count` nodes and one list per component. The
/// stack is a vector, so a long chain costs memory and not machine stack.
///
/// # Called by
///
/// [`crate::level::LevelGraph::check`], `lus_elab::passes::type_groups`,
/// `lus_elab::passes::global_groups`.
pub fn components(count: usize, edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut state = Tarjan {
        index: vec![None; count],
        low: vec![0; count],
        on_stack: vec![false; count],
        stack: Vec::new(),
        next: 0,
        out: Vec::new(),
    };
    for start in 0..count {
        if state.index_of(start).is_some() {
            continue;
        }
        state.walk(start, edges);
    }
    state.out
}

/// What the walk above carries. Every read goes through a method that gives a
/// safe answer for a number the graph does not have.
struct Tarjan {
    index: Vec<Option<usize>>,
    low: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    next: usize,
    out: Vec<Vec<usize>>,
}

impl Tarjan {
    fn index_of(&self, node: usize) -> Option<usize> {
        self.index.get(node).copied().flatten()
    }

    fn low_of(&self, node: usize) -> usize {
        self.low.get(node).copied().unwrap_or(0)
    }

    fn lower(&mut self, node: usize, value: usize) {
        if let Some(found) = self.low.get_mut(node) {
            *found = (*found).min(value);
        }
    }

    fn open(&mut self, node: usize) {
        if let Some(found) = self.index.get_mut(node) {
            *found = Some(self.next);
        }
        if let Some(found) = self.low.get_mut(node) {
            *found = self.next;
        }
        self.next = self.next.saturating_add(1);
        self.stack.push(node);
        if let Some(found) = self.on_stack.get_mut(node) {
            *found = true;
        }
    }

    fn walk(&mut self, start: usize, edges: &[Vec<usize>]) {
        self.open(start);
        let mut work: Vec<(usize, usize)> = vec![(start, 0)];
        while let Some((node, at)) = work.pop() {
            let neighbours = edges.get(node).map(Vec::as_slice).unwrap_or(&[]);
            if let Some(&to) = neighbours.get(at) {
                work.push((node, at.saturating_add(1)));
                match self.index_of(to) {
                    None => {
                        self.open(to);
                        work.push((to, 0));
                    }
                    Some(number) => {
                        if self.on_stack.get(to).copied().unwrap_or(false) {
                            self.lower(node, number);
                        }
                    }
                }
                continue;
            }
            if self.index_of(node) == Some(self.low_of(node)) {
                let mut group = Vec::new();
                while let Some(top) = self.stack.pop() {
                    if let Some(found) = self.on_stack.get_mut(top) {
                        *found = false;
                    }
                    group.push(top);
                    if top == node {
                        break;
                    }
                }
                group.sort_unstable();
                self.out.push(group);
            }
            let low = self.low_of(node);
            if let Some(&(parent, _)) = work.last() {
                self.lower(parent, low);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::components;

    #[test]
    fn a_component_comes_after_the_ones_it_points_into() {
        // 0 -> 1 <-> 2 -> 3, and 4 alone points to itself.
        let edges = vec![vec![1], vec![2], vec![1, 3], vec![], vec![4]];
        assert_eq!(
            components(5, &edges),
            [vec![3], vec![1, 2], vec![0], vec![4]]
        );
    }

    #[test]
    fn a_long_chain_needs_no_deep_stack() {
        let count = 10_000;
        let edges: Vec<Vec<usize>> = (0..count).map(|at| vec![(at + 1) % count]).collect();
        let found = components(count, &edges);
        assert_eq!(found.len(), 1);
    }
}
