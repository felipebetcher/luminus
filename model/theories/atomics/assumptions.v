(** What the lemmas of atomics stand on. Each line prints "Closed under the
    global context": no axiom, and nothing admitted. *)

From luminus.atomics Require Import cell views shared masks mutex arc counter.
From luminus.atomics Require Import window prophecy sequential view_data.
From luminus Require Import erasure.
From luminus.threads Require Import spawn.
From luminus.invariants Require Import world.

(** The cell: [share], [unshare], the parts of a [Seen], and the facts. *)
Print Assumptions cell_make.
Print Assumptions cell_unmake.
Print Assumptions cell_whole_seen.
Print Assumptions aseen_split.
Print Assumptions aseen_cut.
Print Assumptions aseen_join.
Print Assumptions cell_wrote.
Print Assumptions cell_turn_last.
Print Assumptions turn_exclusive.

(** The eight bytes of a [u64] as one atomic cell: the access taken
    apart, the cells made atomic and given back, and the instructions on
    the eight cells at once. *)
Print Assumptions access_u64_split.
Print Assumptions wbody_make.
Print Assumptions wbody_unmake.
Print Assumptions wbody_range.
Print Assumptions cell_range.
Print Assumptions cell_wrote_range.
Print Assumptions wide_load.
Print Assumptions wide_store.
Print Assumptions wide_cas.
Print Assumptions wide_rmw.

(** The instructions on a cell, at every order. *)
Print Assumptions cell_load.
Print Assumptions cell_store.
Print Assumptions cell_cas.
Print Assumptions cell_rmw.
Print Assumptions read_atomic.
Print Assumptions write_atomic.
Print Assumptions cas_atomic.
Print Assumptions rmw_atomic.

(** Views, [At], [Pending], [Released], and the fences. *)
Print Assumptions view_le_refl.
Print Assumptions view_le_trans.
Print Assumptions at_intro.
Print Assumptions at_elim.
Print Assumptions at_mono.
Print Assumptions in_mono.
Print Assumptions in_none.
Print Assumptions in_join.
Print Assumptions sees_intro.
Print Assumptions sees_elim.
Print Assumptions sees_forget.
Print Assumptions at_sep.
Print Assumptions at_objective.
Print Assumptions objective_capture.
Print Assumptions in_capture_not_objective.
Print Assumptions at_step.
Print Assumptions at_step_capture.
Print Assumptions tracked_fn_persistent.
Print Assumptions tracked_fn_objective.
Print Assumptions tracked_fn_capture.
Print Assumptions tracked_fn_intro.
Print Assumptions at_step_fn.
Print Assumptions pending_at.
Print Assumptions pending_objective.
Print Assumptions pending_sep.
Print Assumptions released_at.
Print Assumptions released_objective.
Print Assumptions released_sep.
Print Assumptions acquires_none.
Print Assumptions released_none.
Print Assumptions pending_eq.
Print Assumptions released_eq.
Print Assumptions acquires_join.
Print Assumptions releases_join.
Print Assumptions vlwp_rel_revert_view_at.
Print Assumptions fence_acquire.
Print Assumptions fence_release.
Print Assumptions fence_sequential.

(** The views of the library, which are data, read as the views of ORC11:
    the encoding, [none], [join] and the order, and the moves over the
    readings of [In], [At], [Acquires], [Releases] and a [Write]. *)
Print Assumptions time_at_join.
Print Assumptions decode_encode.
Print Assumptions canonical_encode.
Print Assumptions decode_none.
Print Assumptions canonical_none.
Print Assumptions decode_join.
Print Assumptions canonical_join.
Print Assumptions view_le_decode.
Print Assumptions view_le_encode.
Print Assumptions view_le_encode_mono.
Print Assumptions canonical_le.
Print Assumptions write_of_inj.
Print Assumptions in_none_data.
Print Assumptions in_mono_data.
Print Assumptions in_join_data.
Print Assumptions sees_intro_data.
Print Assumptions sees_elim_data.
Print Assumptions sees_forget_data.
Print Assumptions at_intro_data.
Print Assumptions at_elim_data.
Print Assumptions at_mono_data.
Print Assumptions pending_at_data.
Print Assumptions acquires_none_data.
Print Assumptions released_none_data.
Print Assumptions released_at_data.
Print Assumptions pending_data.
Print Assumptions released_data.
Print Assumptions acquires_join_data.
Print Assumptions releases_join_data.
Print Assumptions in_after.
Print Assumptions releases_after.
Print Assumptions wrote_last_data.
Print Assumptions turn_last_data.
Print Assumptions cell_turn_data.
Print Assumptions above_data.

(** A cell in an invariant, with what its state guards. *)
Print Assumptions shared_create.
Print Assumptions shared_cancel.
Print Assumptions shared_load.
Print Assumptions shared_store.
Print Assumptions shared_store_held.
Print Assumptions shared_cas.
Print Assumptions shared_rmw.
Print Assumptions fetch_add_spec.
Print Assumptions fetch_sub_spec.

(** Invariants: a content that names its invariant, and the masks. *)
Print Assumptions world.create_named.
Print Assumptions create_shared_named.
Print Assumptions world.opened_not_whole.
Print Assumptions vlwp_hist_inv.
Print Assumptions world.stake_split.
Print Assumptions block_objective.
Print Assumptions stake_objective.
Print Assumptions once_objective.
Print Assumptions create_atomic.
Print Assumptions open_atomic.
Print Assumptions close_atomic.
Print Assumptions cancel_atomic.
Print Assumptions opened_atomic_not_whole.
Print Assumptions create_local_masks.
Print Assumptions open_local_masks.
Print Assumptions close_local_masks.
Print Assumptions cancel_local_masks.
Print Assumptions masks_atomic.
Print Assumptions masks_tracked.

(** The count of handles. *)
Print Assumptions count_new.
Print Assumptions count_clone.
Print Assumptions count_drop.
Print Assumptions count_none.

(** The mutex. *)
Print Assumptions tickets.
Print Assumptions tickets_too_many.
Print Assumptions mutex_make.
Print Assumptions mutex_lock.
Print Assumptions mutex_unlock.
Print Assumptions mutex_cancel.
Print Assumptions mutex_client_safe.

(** [Arc]. *)
Print Assumptions arc_new_spec.
Print Assumptions arc_clone_spec.
Print Assumptions arc_get_spec.
Print Assumptions arc_drop_spec.
Print Assumptions arc_step_clone.
Print Assumptions arc_step_drop.
Print Assumptions arc_client_safe.

(** The counter. *)
Print Assumptions counter.bump_spec.
Print Assumptions counter.peek_spec.
Print Assumptions counter_client_safe.

(** An invariant of each kind under one [Mask]. *)
Print Assumptions window_client_safe.

(** Prophecies: a new one, and an atomic instruction that resolves one. *)
Print Assumptions prophecy_new.
Print Assumptions prophecy_resolve.
Print Assumptions prophecy_resolve_atomic.
Print Assumptions prophecy_once.
Print Assumptions new_spec.
Print Assumptions resolve_spec.
Print Assumptions resolve_valid.
Print Assumptions prophecy_end.
Print Assumptions Prophecy_objective.
Print Assumptions resolve_atomic.
Print Assumptions foresee_safe.

(** Prophecies are erased: a safe program is safe with them taken out, and
    so is a program proved with the lemmas of the model. *)
Print Assumptions erase_mem_expr.
Print Assumptions prophecy_erasure.
Print Assumptions soundness_erased.

(** A cell whose every access is at [.Sequential]: the rules of the
    machine, the cell, and the mutual exclusion of Dekker. *)
Print Assumptions AtomicSeen_read_sc.
Print Assumptions AtomicSeen_concurrent_write_sc.
Print Assumptions AtomicSeen_CON_CAS_int_sc.
Print Assumptions AtomicSeen_CON_RMW_sc.
Print Assumptions seqcell_make.
Print Assumptions seqcell_unmake.
Print Assumptions seqcell_load.
Print Assumptions seqcell_store.
Print Assumptions seqcell_cas.
Print Assumptions seqcell_rmw.
Print Assumptions seqcell_range.
Print Assumptions dekker_side_spec.
Print Assumptions dekker_safe.

(** A rising cell: one writer, values that rise, and views in their order. *)
Print Assumptions rising_le.
Print Assumptions rising_insert.
Print Assumptions rcell_make.
Print Assumptions rcell_unmake.
Print Assumptions rcell_whole_seen.
Print Assumptions rcell_turn_last.
Print Assumptions rcell_below.
Print Assumptions rcell_risen.
Print Assumptions rcell_load.
Print Assumptions rcell_store.

(** Threads: [join] frees its block, and a handle is joined once. *)
Print Assumptions spawn_spec.
Print Assumptions join_spec.
Print Assumptions thread_once.
Print Assumptions par_client_safe.
