import OMAStatements.S_mo_456218
import Mathlib
open Cardinal OMA.S_mo_456218
theorem OMA.solution : type_of% @OMA.S_mo_456218.main := by
  classical
  intro I M _ _ _ U A hA hfin
  have hI := aleph0_le_mk I
  refine le_antisymm (calc _ ≤ #(I → M) := mk_le_of_surjective Quotient.mk_surjective
    _ = #M ^ #I := (power_def M I).symm
    _ ≤ #I ^ #I := power_le_power_right (mk_le_aleph0.trans hI)
    _ = 2 ^ #I := power_self_eq hI) ?_
  have (i : I) : Nonempty (({j | i ∈ A j} → Bool) ↪ M) := by
    have := (hfin i).to_subtype
    exact (le_def _ _).1 ((lt_aleph0_of_finite _).le.trans (aleph0_le_mk M))
  have c i := (this i).some
  rw [← mk_set]
  refine mk_le_of_injective (f := fun S : Set I => Quotient.mk (ultrapowerSetoid U) fun i => c i fun j => decide (j.1 ∈ S)) fun S T h => ?_
  ext j
  obtain ⟨i, hi, hj⟩ := (Filter.Eventually.and (Quotient.exact h) (hA j)).exists
  simpa using congrFun ((c i).injective hi) ⟨j, hj⟩
