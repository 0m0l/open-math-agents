import OMAReductions.R_oeis_a000952_R1_H2_R1

-- Step oeis-a000952.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a000952.R1.H2.R1
-- Credit: @Greenwoodyy
-- H1 := ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →     ∀ d : F, d ≠ 0 → ∑ x : F, quadraticChar F x * quadraticChar F (x + d) = -1

open Finset in
theorem OMA_a000952_key_sum (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (d : F) (hd : d ≠ 0) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x + d) = -1 := by
  classical
  have hpt : ∀ x : F, quadraticChar F x * quadraticChar F (x + d)
      = quadraticChar F (1 + d * x⁻¹) - (if x = 0 then 1 else 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · rw [if_neg hx, sub_zero, ← map_mul]
      have : x * (x + d) = x ^ 2 * (1 + d * x⁻¹) := by
        field_simp
      rw [this, map_mul, quadraticChar_sq_one' hx, one_mul]
  let e : F ≃ F :=
    { toFun := fun x => 1 + d * x⁻¹
      invFun := fun y => (d⁻¹ * (y - 1))⁻¹
      left_inv := fun x => by
        simp only
        rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hd, one_mul, inv_inv]
      right_inv := fun y => by
        simp only
        rw [inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel] }
  have hsum : ∑ x : F, quadraticChar F (1 + d * x⁻¹) = 0 := by
    have := Equiv.sum_comp e (fun y => quadraticChar F y)
    rw [show (∑ x : F, quadraticChar F (1 + d * x⁻¹)) = ∑ x : F, quadraticChar F (e x) from rfl,
      this]
    exact quadraticChar_sum_zero hF
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, hsum,
    Finset.sum_ite_eq' Finset.univ (0 : F) (fun _ => (1 : ℤ))]
  simp

theorem OMA.solution : OMA.R_oeis_a000952_R1_H2_R1.H1 := by
  intro F _ _ _ hF d hd
  exact OMA_a000952_key_sum F hF d hd
