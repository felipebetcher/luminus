(** What the lemmas of invariants and of threads over the machine of weak
    memory stand on. Each line prints "Closed under the global context":
    no axiom, and nothing admitted. *)

From luminus.threads Require Import soundness mutex local spawn.
From luminus.invariants Require Import world.

(** The rules of the library. *)
Print Assumptions world.create.
Print Assumptions world.open.
Print Assumptions world.close.
Print Assumptions world.cancel.
Print Assumptions world.make_permanent.
Print Assumptions create_shared.
Print Assumptions open_shared.
Print Assumptions close_shared.
Print Assumptions cancel_shared.
Print Assumptions create_local.
Print Assumptions open_local.
Print Assumptions close_local.
Print Assumptions cancel_local.
Print Assumptions root_mask_mask.
Print Assumptions root_mask_once.

(** What a content has to be. *)
Print Assumptions keep_shared_intro.
Print Assumptions keep_shared_at.
Print Assumptions objective_sound.
Print Assumptions seen_not_objective.

(** The program logic. *)
Print Assumptions vlwp_base.
Print Assumptions vlwp_atomic.
Print Assumptions vlwp_tracked.
Print Assumptions vlwp_tracked_post.
Print Assumptions vlwp_bind.
Print Assumptions vlwp_pure_step.
Print Assumptions vlwp_fork.

(** Soundness. *)
Print Assumptions vlwp_adequacy.
Print Assumptions vlwp_safe.
Print Assumptions vlwp_safe_start.
Print Assumptions soundness_invariants.
Print Assumptions soundness_program.
Print Assumptions soundness_memory.

(** The mutex. *)
Print Assumptions mutex_create.
Print Assumptions lock_spec.
Print Assumptions unlock_spec.
Print Assumptions mutex.client_safe.

(** An invariant of one thread. *)
Print Assumptions local_client_safe.

(** Threads. *)
Print Assumptions spawn_spec.
Print Assumptions store_state.
Print Assumptions load_state.
Print Assumptions join_spec.
Print Assumptions thread_once.
Print Assumptions words_cells.
Print Assumptions copy_words.
Print Assumptions block_parts.
Print Assumptions par_client_safe.
