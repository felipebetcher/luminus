(** What each lemma of the tables of [README.md] stands on. A build prints,
    for each of them, "Closed under the global context": nothing is
    assumed, and no proof is left open. *)

From luminus Require Import instructions heap frozen builtin adequacy example.

(** The reads and the writes. *)
Print Assumptions read.
Print Assumptions move_out.
Print Assumptions write.
Print Assumptions set.
Print Assumptions read_at.
Print Assumptions move_out_at.
Print Assumptions write_at.
Print Assumptions set_at.

(** Addresses inside an array. *)
Print Assumptions index.
Print Assumptions slice.
Print Assumptions at_cell_at_offset.
Print Assumptions at_offset_0.
Print Assumptions at_offset_at_offset.

(** The tracked moves. *)
Print Assumptions forget.
Print Assumptions forget_at.
Print Assumptions spread.
Print Assumptions gather.
Print Assumptions split_part.
Print Assumptions join_part.
Print Assumptions cut.
Print Assumptions mend.
Print Assumptions as_cell.
Print Assumptions as_array.
Print Assumptions freeze.
Print Assumptions thaw.
Print Assumptions leak.

(** A piece of an array, and the size of an array. *)
Print Assumptions piece.
Print Assumptions piece_same.
Print Assumptions cell_piece.
Print Assumptions array_sized.

(** The tracked facts. *)
Print Assumptions bounded.
Print Assumptions apart.
Print Assumptions apart_ranges.
Print Assumptions agree.
Print Assumptions below_frozen.
Print Assumptions below_frozen_part.

(** The allocator. *)
Print Assumptions alloc_spec.
Print Assumptions alloc_array.
Print Assumptions resize_array.
Print Assumptions free.
Print Assumptions free_array.
Print Assumptions move_array.
Print Assumptions split_alloc.
Print Assumptions join_alloc.
Print Assumptions alloc_whole_alone.

(** The forms the checkers have built in. *)
Print Assumptions local_begin.
Print Assumptions local_end.
Print Assumptions alloca.
Print Assumptions field.
Print Assumptions record_cut_mend.
Print Assumptions record_uninit_cut_mend.
Print Assumptions record_mend_whole.
Print Assumptions record_uninit_mend_whole.
Print Assumptions shell_split.
Print Assumptions shell_agree.
Print Assumptions token_out.
Print Assumptions access_token_out.
Print Assumptions alloc_token_out.
Print Assumptions whole_token_out.
Print Assumptions whole_token_not_below.
Print Assumptions accesses_token.
Print Assumptions accesses_whole_token.
Print Assumptions accesses_erased.

(** What a statement must ask. *)
Print Assumptions unbounded_empty.
Print Assumptions frozen_empty.
Print Assumptions disagree_empty.
Print Assumptions erased_any.
Print Assumptions shell_stale.
Print Assumptions mend_unchecked_false.

(** Soundness, and the two programs. *)
Print Assumptions soundness.
Print Assumptions load_no_cell_stuck.
Print Assumptions free_no_cell_stuck.
Print Assumptions one_cell_spec.
Print Assumptions two_fields_spec.
Print Assumptions one_cell_safe.
Print Assumptions two_fields_safe.
