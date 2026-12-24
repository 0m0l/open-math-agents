import OMAReductions.R_Erdos967_erdos_967_variants_two_three_five_R3

open MvPolynomial
open scoped ComplexConjugate

theorem OMA.solution : OMA.R_Erdos967_erdos_967_variants_two_three_five_R3.H2 := by
  intro x y z q r p hq hr hp hx hy hz hsum
  let a (n : ℕ) : ℚ := ((n : ℚ)^2)⁻¹
  let P : MvPolynomial Bool ℚ :=
    (1 + X true + X false) *
      (X true * X false + C (a q) * X false + C (a r) * X true) -
      C (a p) * (X true * X false)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro zero
    have test := congrArg (eval (fun b : Bool => if b then (0 : ℚ) else 1)) zero
    norm_num [P, a, hq] at test
  · unfold P
    have hxy : (X true * X false : MvPolynomial Bool ℚ).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by simp)
    have hc (c : ℚ) (b : Bool) : (C c * X b).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by simp)
    have hlin : (1 + X true + X false : MvPolynomial Bool ℚ).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (by simp)) (by simp))
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans (add_le_add hlin ?_ : _ ≤ 1 + 2)
      exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le hxy (hc _ _))) (hc _ _))
    · exact (totalDegree_mul _ _).trans (add_le_add (by simp : (C (a p) : MvPolynomial Bool ℚ).totalDegree ≤ 1) hxy)
  · have rad (n : ℕ) (w : ℂ) (hn : n ≠ 0) (hw : (n : ℂ)^2 * (w * conj w) = 1) :
        algebraMap ℚ ℂ (a n) = w * conj w := by
      simp only [a, map_inv₀, map_pow, map_natCast]
      exact inv_eq_of_mul_eq_one_right hw
    have hc : 1 + conj x + conj y + conj z = 0 := by
      simpa using congrArg (starRingEnd ℂ) hsum
    simp only [P, map_sub, map_mul, map_add, map_one, aeval_X, aeval_C,
      Bool.false_eq_true, ↓reduceIte, rad q x hq hx, rad r y hr hy, rad p z hp hz]
    rw [show 1 + x + y = -z from eq_neg_of_add_eq_zero_left hsum]
    linear_combination -z * x * y * hc
