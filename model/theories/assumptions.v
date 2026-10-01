(** What each lemma of the table of [README.md] stands on. A build prints,
    for each of them, "Closed under the global context": nothing is
    assumed, and no proof is left open. *)

From luminus Require Import instructions heap frozen builtin example.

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

(** The tracked facts. *)
Print Assumptions bounded.
Print Assumptions apart.
Print Assumptions apart_in_array.
Print Assumptions agree.
Print Assumptions agree_full.
Print Assumptions agree_array.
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
Print Assumptions field.
Print Assumptions record_cut_mend.
Print Assumptions record_uninit_cut_mend.
Print Assumptions access_token_out.
Print Assumptions alloc_token_out.
Print Assumptions whole_token_out.

(** What the written statements miss. *)
Print Assumptions unbounded_empty.
Print Assumptions frozen_empty.
Print Assumptions spread_gather.
Print Assumptions erased_any.

(** The two programs. *)
Print Assumptions one_cell_spec.
Print Assumptions two_fields_spec.
