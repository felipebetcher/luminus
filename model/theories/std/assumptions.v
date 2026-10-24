(** What the lemmas that name the thread stand on. Each line prints "Closed
    under the global context": no axiom, and nothing admitted. *)

From luminus.std Require Import invariant atomic moves.
From luminus.std Require ghost trade device effects memory bytes parts.
From luminus.invariants Require Import world.

(** The thread that runs. *)
Print Assumptions thread_auth_halves.
Print Assumptions thread_auth_join.
Print Assumptions instr_run.
Print Assumptions instr_wand.
Print Assumptions thread_wp_instr.
Print Assumptions thread_wp_atomic.
Print Assumptions thread_wp_tracked.
Print Assumptions thread_wp_tracked_post.
Print Assumptions thread_wp_hist_inv.
Print Assumptions thread_wp_run.
Print Assumptions thread_wp_vlwp.
Print Assumptions running_released_view.

(** The structural rules of the weakest precondition of a thread. *)
Print Assumptions thread_wp_value.
Print Assumptions thread_wp_strong_mono.
Print Assumptions thread_wp_wand.
Print Assumptions fupd_thread_wp.
Print Assumptions thread_wp_bind.
Print Assumptions thread_wp_pure_step.

(** The masks. *)
Print Assumptions take_mask.
Print Assumptions give_mask.
Print Assumptions opened_not_root.
Print Assumptions give_mask_unrecorded_false.
Print Assumptions instr_mask.
Print Assumptions thread_wp_mask.
Print Assumptions released_view.
Print Assumptions thread_wp_fork.
Print Assumptions thread_wp_root_vlwp.
Print Assumptions soundness_threads.

(** The moves of views that name a thread, and the fences. *)
Print Assumptions pending_at_thread.
Print Assumptions pending_objective_thread.
Print Assumptions pending_sep_thread.
Print Assumptions released_none_thread.
Print Assumptions released_at_thread.
Print Assumptions released_objective_thread.
Print Assumptions released_sep_thread.
Print Assumptions released_view_thread.
Print Assumptions fence_acquire_thread.
Print Assumptions fence_release_thread.
Print Assumptions fence_sequential_thread.
Print Assumptions fence_relaxed_thread.
Print Assumptions fence_acquire_release_thread.

(** The instructions on a cell. *)
Print Assumptions load_thread.
Print Assumptions store_thread.
Print Assumptions compare_exchange_thread.
Print Assumptions rmw_thread.
Print Assumptions load_open_thread.

(** The same at an order of the library: none is the machine's [SeqCst]. *)
Print Assumptions cell_orders_not_sequential.
Print Assumptions load_order.
Print Assumptions store_order.
Print Assumptions compare_exchange_order.
Print Assumptions rmw_order.

(** The instructions on a sequential cell. *)
Print Assumptions seq_load_thread.
Print Assumptions seq_store_thread.
Print Assumptions seq_compare_exchange_thread.
Print Assumptions seq_fetch_add_thread.
Print Assumptions seq_fetch_sub_thread.

(** The moves of an invariant, over every kind. *)
Print Assumptions opened_agree.
Print Assumptions split_stake.
Print Assumptions join_stake.
Print Assumptions moves.create.
Print Assumptions open_any.
Print Assumptions moves.open.
Print Assumptions open_permanent.
Print Assumptions moves.close.
Print Assumptions moves.cancel.
Print Assumptions moves.make_permanent.
Print Assumptions opened_not_lent.
Print Assumptions one_mask_twice.
Print Assumptions lend_bind.
Print Assumptions lend_instr.
Print Assumptions lend_tracked.
Print Assumptions soundness_threads_program.

(** Ghost state over any algebra. *)
Print Assumptions pieces.pieces_ra_mixin.
Print Assumptions pieces.pieces_ucmra_mixin.
Print Assumptions pieces.piece_valid.
Print Assumptions pieces.piece_join.
Print Assumptions pieces.piece_update.
Print Assumptions ghost.make.
Print Assumptions ghost.cut.
Print Assumptions ghost.join.
Print Assumptions ghost.valid.
Print Assumptions ghost.update.
Print Assumptions ghost.forget.
Print Assumptions ghost.valid_both.

(** A trade. *)
Print Assumptions trade.make.
Print Assumptions trade.use.
Print Assumptions trade.trade_below.
Print Assumptions trade.trade_depth.
Print Assumptions trade.trade_local.

(** A [Device]. *)
Print Assumptions device.read.
Print Assumptions device.write.
Print Assumptions device.split_device.
Print Assumptions device.join_device.
Print Assumptions device.cut_device.
Print Assumptions device.mend_device.
Print Assumptions device.as_cell_device.
Print Assumptions device.as_array_device.

(** The effects of [std/effects.lus]. *)
Print Assumptions effects.puts_spec.
Print Assumptions effects.exit_spec.
Print Assumptions effects.str_access_split.
Print Assumptions effects.str_access_agree.
Print Assumptions effects.str_access_bounded.
Print Assumptions effects.str_freeze.
Print Assumptions effects.str_thaw.
Print Assumptions effects.str_below_frozen.
Print Assumptions effects.literal_spec.

(** The same address at another type, of [std/memory.lus]. *)
Print Assumptions luminus.std.memory.retype_spec.
Print Assumptions luminus.std.memory.retype_same.
Print Assumptions luminus.std.memory.retype_retype.
Print Assumptions luminus.std.memory.address_retype.
Print Assumptions luminus.std.memory.cell_fits.
Print Assumptions luminus.std.memory.at_cell_retype.

(** The bytes of [std/bytes.lus]. *)
Print Assumptions luminus.std.bytes.number.
Print Assumptions luminus.std.bytes.value.
Print Assumptions luminus.std.bytes.value_number.
Print Assumptions luminus.std.bytes.value_piece.
Print Assumptions luminus.std.bytes.address_as_number.
Print Assumptions luminus.std.bytes.address_as_pieces.
Print Assumptions luminus.std.bytes.pack_spec.
Print Assumptions luminus.std.bytes.unpack_spec.
Print Assumptions luminus.std.bytes.unpack_pack.
Print Assumptions luminus.std.bytes.pack_unpack.
Print Assumptions luminus.std.bytes.held.
Print Assumptions luminus.std.bytes.held_bounded.
Print Assumptions luminus.std.bytes.layout_apart.
Print Assumptions luminus.std.bytes.byte_contents_held.
Print Assumptions luminus.std.bytes.as_full_bytes.
Print Assumptions luminus.std.bytes.as_value.
Print Assumptions luminus.std.bytes.from_to_bytes.
Print Assumptions luminus.std.bytes.as_bytes.
Print Assumptions luminus.std.bytes.as_uninit.
Print Assumptions luminus.std.bytes.copy_bytes.
Print Assumptions luminus.std.bytes.freeze_cells_spec.
Print Assumptions luminus.std.bytes.freeze_bytes.
Print Assumptions luminus.std.bytes.placed_at_bytes.
Print Assumptions luminus.std.bytes.placed_at_value.

(** The parts of [std/memory.lus], read as positive rationals. *)
Print Assumptions parts.part_top_pos.
Print Assumptions parts.part_bottom_pos.
Print Assumptions parts.part_q_fraction.
Print Assumptions parts.part_q_inj.
Print Assumptions parts.part_q_onto.
Print Assumptions parts.part_q_surj.
Print Assumptions parts.part_literal.
Print Assumptions parts.part_q_sum.
Print Assumptions parts.part_q_half.
Print Assumptions parts.part_q_of.
Print Assumptions parts.part_le.
Print Assumptions parts.part_lt.
Print Assumptions parts.part_fraction_one.
Print Assumptions parts.part_q_one.
