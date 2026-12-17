import OMAStatements.S_mo_362278
import Mathlib

/-!
Each term satisfies `-(B * ‖v j‖ * ‖v k‖) ≤ re (R i j k * v j * conj (v k))`. Summing over `j, k`
gives `-(B * T ^ 2)` with `T = ∑ ‖v j‖`, and Cauchy-Schwarz gives `T ^ 2 ≤ n * ∑ ‖v j‖ ^ 2`.
Dividing by `1 + h i > 0` and summing over `i` gives the claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_362278.main := by
  intro n R v h hh B hB hR
  have hT : (∑ j, ‖v j‖) ^ 2 ≤ (n : ℝ) * ∑ j, ‖v j‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun j => ‖v j‖)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have ha : ∀ i j k, -(B * ‖v j‖ * ‖v k‖) ≤ (R i j k * v j * (starRingEnd ℂ) (v k)).re := by
    intro i j k
    have h1 := Complex.abs_re_le_norm (R i j k * v j * (starRingEnd ℂ) (v k))
    rw [norm_mul, norm_mul, Complex.norm_conj] at h1
    have h2 : ‖R i j k‖ * ‖v j‖ * ‖v k‖ ≤ B * ‖v j‖ * ‖v k‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hR i j k) (norm_nonneg _))
        (norm_nonneg _)
    exact (abs_le.mp (le_trans h1 h2)).1
  have hsum : ∑ j, ∑ k, B * ‖v j‖ * ‖v k‖ = B * (∑ j, ‖v j‖) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have hrow : ∀ i, -((n : ℝ) * B * ∑ j, ‖v j‖ ^ 2) ≤
      ∑ j, ∑ k, (R i j k * v j * (starRingEnd ℂ) (v k)).re := by
    intro i
    have h1 : ∑ j, ∑ k, -(B * ‖v j‖ * ‖v k‖) ≤
        ∑ j, ∑ k, (R i j k * v j * (starRingEnd ℂ) (v k)).re :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => ha i j k))
    simp only [Finset.sum_neg_distrib] at h1
    rw [hsum] at h1
    have h2 := mul_le_mul_of_nonneg_left hT hB
    linarith
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      -((n : ℝ) * B) * (∑ j, ‖v j‖ ^ 2) * (1 / (1 + h i)) ≤
        (∑ j, ∑ k, (R i j k * v j * (starRingEnd ℂ) (v k)).re) / (1 + h i) := by
    intro i _
    rw [div_eq_mul_one_div (∑ j, ∑ k, (R i j k * v j * (starRingEnd ℂ) (v k)).re) (1 + h i)]
    have h3 := mul_le_mul_of_nonneg_right (hrow i) (le_of_lt (one_div_pos.mpr (hh i)))
    linarith
  calc -((n : ℝ) * B) * (∑ j, ‖v j‖ ^ 2) * (∑ i, 1 / (1 + h i))
      = ∑ i, -((n : ℝ) * B) * (∑ j, ‖v j‖ ^ 2) * (1 / (1 + h i)) := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum hterm
