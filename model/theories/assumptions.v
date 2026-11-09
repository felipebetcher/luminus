(** What each lemma of the tables of [README.md] stands on. A build prints,
    for each of them, "Closed under the global context": nothing is
    assumed, and no proof is left open; but for the arithmetic of floats,
    which stands on the axioms of the real numbers of Rocq's library. *)

From luminus Require Import instructions heap frozen builtin variant_cells adequacy example.

(** The reads and the writes. *)
Print Assumptions read.
Print Assumptions move_out.
Print Assumptions write.
Print Assumptions read_at.
Print Assumptions move_out_at.
Print Assumptions write_at.

(** A value of several bytes. *)
Print Assumptions read_integer.
Print Assumptions write_integer.
Print Assumptions read_ref.
Print Assumptions write_ref.
Print Assumptions read_option_ref.
Print Assumptions write_option_ref.

(** Addresses inside an array. *)
Print Assumptions index.
Print Assumptions slice.
Print Assumptions at_cell_at_offset.
Print Assumptions at_offset_0.
Print Assumptions at_offset_at_offset.

(** The tracked moves. *)
Print Assumptions forget.
Print Assumptions forget_at.
Print Assumptions array_len.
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
Print Assumptions open_heap.
Print Assumptions close_heap.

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
Print Assumptions free_libc.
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
Print Assumptions variant_cut_mend.
Print Assumptions variant_mend_whole.
Print Assumptions variant_uninit_mend_whole.
Print Assumptions variant_shell_tag.
Print Assumptions shell_reads_tag.
Print Assumptions untagged_cut_mend.
Print Assumptions untagged_mend_whole.
Print Assumptions untagged_uninit_mend_whole.
Print Assumptions niche_cut_mend.
Print Assumptions niche_mend_whole.
Print Assumptions niche_uninit_mend_whole.
Print Assumptions shell_split.
Print Assumptions shell_agree.
Print Assumptions token_out.
Print Assumptions access_token_out.
Print Assumptions alloc_token_out.
Print Assumptions whole_token_out.
Print Assumptions token_one_value.
Print Assumptions whole_token_one_value.
Print Assumptions shell_named_erased.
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

(** The number of an address: the machine, the fact of an allocation, and
    the lemmas of [address], [with_address], [expose], [from_exposed], [==]
    and [placed]. *)
From luminus.gpfsl.lang Require lang.
From luminus.gpfsl.base_logic Require history base_lifting weakestpre.
From luminus.gpfsl.logic Require lifting new_delete.
From luminus Require machine numbers.
Print Assumptions lang.place_pos.
Print Assumptions lang.addr_shift.
Print Assumptions lang.addr_inj_block.
Print Assumptions lang.with_address_addr.
Print Assumptions lang.with_address_same.
Print Assumptions lang.with_address_twice.
Print Assumptions lang.fresh_number_above.
Print Assumptions lang.fresh_number_block_fresh.
Print Assumptions lang.fresh_number_block_fits.
Print Assumptions lang.alloc_fresh_base_step.
Print Assumptions lang.alloc_fail_base_step.
Print Assumptions lang.alloc_prim_step.
Print Assumptions base_lifting.pure_addr.
Print Assumptions base_lifting.pure_with_addr.
Print Assumptions base_lifting.pure_eq_addr.
Print Assumptions new_delete.wp_new_at_offset.
Print Assumptions lifting.wp_freeze_poison.
Print Assumptions new_delete.wp_new_offset.
Print Assumptions machine.in_block_offset.
Print Assumptions machine.in_block_number.
Print Assumptions numbers.address_spec.
Print Assumptions numbers.with_address_spec.
Print Assumptions numbers.outer_spec.
Print Assumptions numbers.with_address_address.
Print Assumptions numbers.with_address_with_address.
Print Assumptions lang.nopro_lang.base_step_mem_expr.
Print Assumptions lang.expose_proph_step.
Print Assumptions lang.from_exposed_proph_step.
Print Assumptions history.exposed_own_elem_of.
Print Assumptions history.exposed_interp_add.
Print Assumptions lifting.wp_expose.
Print Assumptions lifting.wp_from_exposed.
Print Assumptions numbers.expose_spec.
Print Assumptions numbers.from_exposed_spec.
Print Assumptions numbers.eq_ref_spec.
Print Assumptions numbers.eq_ref_same_block.
Print Assumptions numbers.placed.
Print Assumptions numbers.renumber_spec.
Print Assumptions numbers.renumber_safe.

(** The three facts of the address of an access: what holds them, how they
    pass to a part of a cell and back, and how an allocation at the
    alignment of a type gives them. *)
From luminus Require types access heap builtin.
Print Assumptions types.aligned_divide.
Print Assumptions types.placed_at_inner.
Print Assumptions types.placed_at_outer.
Print Assumptions access.access_placed.
Print Assumptions access.sep_pure_2.
Print Assumptions access.pure_sep_iff.
Print Assumptions access.placed_at_array_0.
Print Assumptions access.placed_at_past.
Print Assumptions access.placed_at_array_cons.
Print Assumptions access.access_empty.
Print Assumptions machine.new_at_spec.
Print Assumptions machine.new_spec.
Print Assumptions machine.alloc_cells_spec.
Print Assumptions heap.align_range.
Print Assumptions heap.placed_at_alloc.
Print Assumptions heap.cells_poison_access.
Print Assumptions builtin.record_placed.
Print Assumptions builtin.fields_placed_cons.

(** Two live cells have two numbers: the fact of the memory, that every
    step keeps it, and the rule of the comparison. *)
From luminus Require access.
Print Assumptions lang.numbers_inv_empty.
Print Assumptions lang.machine_step_live.
Print Assumptions lang.base_step_numbers_inv.
Print Assumptions base_lifting.wp_lift_atomic_mem_step_fupd_numbers.
Print Assumptions lifting.wp_eq_addr_live.
Print Assumptions access.access_live.
Print Assumptions numbers.numbers_apart.
Print Assumptions numbers.two_cells_spec.
Print Assumptions numbers.two_cells_safe.

(** Bytes in the machine: the comparison of a piece, and the update in
    place in its two forms. *)
Print Assumptions lang.rmw_base_step.
Print Assumptions base_lifting.pure_eq_piece.
Print Assumptions base_lifting.iwp_rmw_at_sc.
Print Assumptions base_lifting.iwp_rmw_byte_sc.

(** A cell holds a byte: the steps of a write ask one, so a cell of the
    logic and every word of a value is one. *)
From luminus Require wide.
From luminus.invariants Require tokens.
Print Assumptions lang.write_base_step.
Print Assumptions lang.update_base_step.
Print Assumptions base_lifting.iwp_write_sc.
Print Assumptions base_lifting.iwp_cas_sc.
Print Assumptions base_lifting.iwp_rmw_sc.
Print Assumptions machine.cell_byte.
Print Assumptions machine.cells_bytes.
Print Assumptions machine.cells_vec_acc.
Print Assumptions machine.store_spec.
Print Assumptions machine.copy_spec.
Print Assumptions wide.mem_int_bytes.
Print Assumptions wide.mem_loc_bytes.
Print Assumptions types.owned_proper_bytes.
Print Assumptions instructions.store_one.
Print Assumptions instructions.read_u64.
Print Assumptions tokens.access_u8_own.
Print Assumptions tokens.own_code.
Print Assumptions tokens.own_code_objective.

(** The layout of a type and the view of its values: the definitions of
    [layout.v] over them agree with the model at every former. The laws
    are fields of [type], so each former is printed: its obligations are
    its proofs of them. *)
From luminus Require layout.
Print Assumptions layout.filled_rep_no_array.
Print Assumptions layout.serialize_len.
Print Assumptions layout.integer_bytes_byte_of.
Print Assumptions types.word.
Print Assumptions types.integer.
Print Assumptions types.byte_ty.
Print Assumptions types.ref.
Print Assumptions types.option_ref.
Print Assumptions types.unaligned.
Print Assumptions types.erased.
Print Assumptions types.token.
Print Assumptions types.whole_token.
Print Assumptions types.record.
Print Assumptions types.array.
Print Assumptions types.fields_layout_offsets.
Print Assumptions types.ty_view_serialize.
Print Assumptions types.ty_view_filled_iff.
Print Assumptions types.valid_reads.
Print Assumptions types.ty_to_bytes.
Print Assumptions types.bytes_held_below.

(** The integers of every width, and the operations of [fixed_integers.lus]. *)
From luminus Require widths.
Print Assumptions widths.int_nat.
Print Assumptions widths.int_range_low.
Print Assumptions widths.int_range_high.
Print Assumptions widths.int_inj.
Print Assumptions widths.pattern_bound.
Print Assumptions widths.pattern_unsigned.
Print Assumptions widths.Is_int.
Print Assumptions widths.fits_range.
Print Assumptions widths.misses_range.
Print Assumptions widths.quot_range.
Print Assumptions widths.rem_range.
Print Assumptions widths.wrap_z_range.
Print Assumptions widths.wrap_z_mod.
Print Assumptions widths.wrap_z_fits.
Print Assumptions widths.add_exact_spec.
Print Assumptions widths.sub_exact_spec.
Print Assumptions widths.mul_exact_spec.
Print Assumptions widths.udiv_spec.
Print Assumptions widths.sdiv_spec.
Print Assumptions widths.srem_spec.
Print Assumptions widths.div_exact_spec.
Print Assumptions widths.rem_exact_spec.
Print Assumptions widths.lt_spec.
Print Assumptions widths.eq_spec.
Print Assumptions widths.add_wrap_spec.
Print Assumptions widths.sub_wrap_spec.
Print Assumptions widths.mul_wrap_spec.
Print Assumptions widths.add_checked_spec.
Print Assumptions widths.sub_checked_spec.
Print Assumptions widths.mul_checked_spec.
Print Assumptions widths.div_checked_spec.
Print Assumptions widths.rem_checked_spec.
Print Assumptions widths.bitwise_bits_op.
Print Assumptions widths.bits_op_range.
Print Assumptions widths.and_spec.
Print Assumptions widths.or_spec.
Print Assumptions widths.xor_spec.
Print Assumptions widths.shl_spec.
Print Assumptions widths.shr_spec.
Print Assumptions widths.shl_checked_spec.
Print Assumptions widths.shr_checked_spec.
Print Assumptions widths.convert_spec.
Print Assumptions widths.convert_checked_spec.
Print Assumptions widths.convert_wrap_spec.
Print Assumptions widths.ones_ctpop.
Print Assumptions widths.leading_zeros_ctlz.
Print Assumptions widths.trailing_zeros_cttz.
Print Assumptions widths.reverse_digits_reverse.
Print Assumptions widths.rotation_mod.
Print Assumptions widths.not_spec.
Print Assumptions widths.popcount_spec.
Print Assumptions widths.clz_spec.
Print Assumptions widths.ctz_spec.
Print Assumptions widths.bswap_spec.
Print Assumptions widths.bitreverse_spec.
Print Assumptions widths.min_spec.
Print Assumptions widths.max_spec.
Print Assumptions widths.rotate_left_spec.
Print Assumptions widths.rotate_right_spec.
Print Assumptions widths.mul_wide_spec.
Print Assumptions widths.add_carry_spec.
Print Assumptions widths.sub_borrow_spec.

(** The floats of both precisions, of [std/floats.lus]. *)
From luminus Require floats.
Print Assumptions floats.to_bits_spec.
Print Assumptions floats.from_bits_spec.
Print Assumptions floats.bits_inj.
Print Assumptions floats.negate_spec.
Print Assumptions floats.abs_spec.
Print Assumptions floats.copysign_spec.
Print Assumptions floats.is_negative_spec.
Print Assumptions floats.is_nan_spec.
Print Assumptions floats.is_infinite_spec.
Print Assumptions floats.is_zero_spec.
Print Assumptions floats.is_subnormal_spec.
Print Assumptions floats.less_spec.
Print Assumptions floats.less_equal_spec.
Print Assumptions floats.equal_spec.
Print Assumptions floats.to_integer_spec.
Print Assumptions floats.from_integer_spec.

(** The arithmetic of floats against Flocq. Each rests on the axioms of the
    real numbers of Rocq's library, as Flocq does. *)
From luminus Require rounding.
Print Assumptions rounding.sum_outcome_spec.
Print Assumptions rounding.difference_outcome_spec.
Print Assumptions rounding.product_outcome_spec.
Print Assumptions rounding.quotient_outcome_spec.
Print Assumptions rounding.fused_outcome_spec.
Print Assumptions rounding.root_outcome_spec.
Print Assumptions rounding.converted_outcome_spec.

(** The vectors of fixed integers, of [std/simd.lus]. *)
From luminus Require simd.
Print Assumptions simd.lane_bound.
Print Assumptions simd.vector_inj.
Print Assumptions simd.vector_splat_spec.
Print Assumptions simd.vector_extract_spec.
Print Assumptions simd.vector_insert_spec.
Print Assumptions simd.vector_add_wrap_spec.
Print Assumptions simd.vector_sub_wrap_spec.
Print Assumptions simd.vector_mul_wrap_spec.
Print Assumptions simd.vector_min_spec.
Print Assumptions simd.vector_max_spec.
Print Assumptions simd.vector_and_spec.
Print Assumptions simd.vector_or_spec.
Print Assumptions simd.vector_xor_spec.
Print Assumptions simd.vector_not_spec.
Print Assumptions simd.vector_shl_spec.
Print Assumptions simd.vector_shr_spec.
Print Assumptions simd.vector_rotate_left_spec.
Print Assumptions simd.vector_rotate_right_spec.
Print Assumptions simd.vector_popcount_spec.
Print Assumptions simd.vector_clz_spec.
Print Assumptions simd.vector_ctz_spec.
Print Assumptions simd.vector_bswap_spec.
Print Assumptions simd.vector_bitreverse_spec.
Print Assumptions simd.vector_lt_spec.
Print Assumptions simd.vector_eq_spec.
Print Assumptions simd.vector_select_spec.
Print Assumptions simd.vector_reduce_add_spec.
Print Assumptions simd.vector_reduce_and_spec.
Print Assumptions simd.vector_reduce_or_spec.
Print Assumptions simd.vector_reduce_xor_spec.
Print Assumptions simd.vector_reduce_min_spec.
Print Assumptions simd.vector_reduce_max_spec.
Print Assumptions simd.vector_shuffle_spec.
Print Assumptions simd.vector_load_lanes_spec.
Print Assumptions simd.vector_load_lanes_aligned_spec.
Print Assumptions simd.vector_store_lanes_spec.
Print Assumptions simd.vector_store_lanes_aligned_spec.
Print Assumptions simd.value_of_pattern.
Print Assumptions simd.pattern_inj.
Print Assumptions simd.int_floor_div.
Print Assumptions simd.top_set_high.
Print Assumptions simd.vector_bytes_length.
Print Assumptions simd.vector_bytes_digits.
Print Assumptions simd.indices_below_lookup.
Print Assumptions simd.num_bytes_pattern.
Print Assumptions simd.vector_bytes_cells.
Print Assumptions simd.vector_bytes_cells_digits.
Print Assumptions simd.load_lanes_bytes.
Print Assumptions simd.store_lanes_bytes.

(** The bytes of an integer, of [std/bytes.lus]. *)
Print Assumptions widths.nat_low_byte.
Print Assumptions widths.bytes_from_numbers.
Print Assumptions widths.pattern_from_numbers.
Print Assumptions widths.integer_bytes_num_bytes.
Print Assumptions widths.from_numbers_decode.

(** The types of several constructors, of the tag shape, with no tag and
    of the niche shape, the layout of a type with a tag as the checker
    computes it, the numbers a tag, an address, an integer under a proof
    and a record leave out, and their codes in the content of an
    invariant. *)
From luminus Require variants.
Print Assumptions variants.tagged.
Print Assumptions variants.untagged.
Print Assumptions variants.tagged_records_layout.
Print Assumptions variants.niche.
Print Assumptions variants.tagged_leaves_out.
Print Assumptions variants.ref_leaves_out.
Print Assumptions variants.digits_inj.
Print Assumptions variants.digits_avoid.
Print Assumptions variants.taken_outside.
Print Assumptions variants.integer_leaves_out.
Print Assumptions variants.integer_leaves_out_taken.
Print Assumptions variants.integer_leaves_out_zero.
Print Assumptions variants.record_leaves_out.
Print Assumptions variants.record_ref_leaves_out.
Print Assumptions variants.niche_free_leaves_out.
From luminus.invariants Require tokens.
Print Assumptions tokens.tinterp_tagged.
Print Assumptions tokens.tinterp_untagged.
Print Assumptions tokens.tinterp_niche.
