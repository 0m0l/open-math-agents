import OMAStatements.S_mo_405409

open Matrix
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_405409.main := by
  classical
  intro n A _
  constructor
  · rintro ⟨k, hk⟩ hp
    have h : (A.det : ZMod 2) = (A.permanent : ZMod 2) := by
      simp only [Matrix.det_apply, Matrix.permanent, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
      · simp [hσ]
      · simp [hσ, ZMod.neg_eq_self_mod_two]
    rw [hp, Int.cast_zero, hk] at h
    push_cast at h
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [htwo, zero_mul, zero_add] at h
    exact one_ne_zero h
  · intro h
    have hle : |A.permanent| ≤ (Matrix.of fun i j => |A i j|).permanent := by
      unfold Matrix.permanent
      simpa only [Finset.abs_prod, Matrix.of_apply] using
        (Finset.abs_sum_le_sum_abs (fun σ : Equiv.Perm (Fin n) => ∏ i, A (σ i) i) Finset.univ)
    rw [h] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
