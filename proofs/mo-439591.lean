import OMAStatements.S_mo_439591
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp

theorem OMA.solution : type_of% @OMA.S_mo_439591.main := by
  intro n p₀ p₁ p θ h₀ h₁ hp ht hu he f
  have hs : 0 < 1 - θ := sub_pos.mpr hu
  have H : Real.HolderTriple (p₀ / (1 - θ)) (p₁ / θ) p := by
    refine (Real.holderTriple_iff _ _ _).mpr ⟨?_, div_pos h₀ hs, div_pos h₁ ht⟩
    simpa only [inv_div, one_div] using he.symm
  have L := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun i => |f i| ^ (1 - θ)) (g := fun i => |f i| ^ θ) H
    (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
    (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp_rw [← Real.rpow_add_of_nonneg (abs_nonneg _) hs.le ht.le,
    sub_add_cancel, Real.rpow_one, ← Real.rpow_mul (abs_nonneg _),
    mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ ht.ne'] at L
  have A : 0 ≤ ∑ i, |f i| ^ p₀ :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have B : 0 ≤ ∑ i, |f i| ^ p₁ :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have K := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
    L (one_div_pos.mpr hp).le
  rw [Real.mul_rpow (Real.rpow_nonneg A _) (Real.rpow_nonneg B _),
    ← Real.rpow_mul A, ← Real.rpow_mul B] at K
  rw [← Real.rpow_mul A, ← Real.rpow_mul B]
  convert K using 2 <;> congr 1 <;> field_simp
