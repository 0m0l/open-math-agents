import OMAStatements.S_mo_428654
import Mathlib.Analysis.InnerProductSpace.PiL2

open OMA.S_mo_428654

private lemma coord_recovery {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    x i = (dist x 0 ^ 2 + 1 - dist x (stdBasis i) ^ 2) / 2 := by
  have h1 : dist x 0 ^ 2 = ‖x‖ ^ 2 := by simp [dist_zero_right]
  have h2 : dist x (stdBasis i) ^ 2 = ‖x‖ ^ 2 - 2 * @inner ℝ _ _ x (stdBasis i) + ‖stdBasis i‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
  have h3 : @inner ℝ _ _ x (stdBasis i) = x i := by
    simp [stdBasis, EuclideanSpace.inner_single_right]
  have h4 : ‖stdBasis i‖ = 1 := by
    simp [stdBasis]
  rw [h1, h2, h3, h4]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_428654.main := by
  intro n
  refine ⟨coord_recovery, ?_, ?_⟩
  · intro x y h0 hi
    ext i
    rw [coord_recovery x i, coord_recovery y i, h0, hi i]
  · intro R hR
    let K : ℝ := 2 * (R + 1) ^ 2 * ((n : ℝ) + 1)
    have hKpos : 0 < K := by positivity
    refine ⟨K⁻¹, inv_pos.mpr hKpos, fun x y hx hy => ?_⟩
    rw [inv_mul_le_iff₀ hKpos]
    have hcoord : ∀ i : Fin n,
        (x i - y i) ^ 2 ≤
          2 * (R + 1) ^ 2 *
            ((dist x 0 - dist y 0) ^ 2 + (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2) := by
      intro i
      have hdiff : x i - y i =
          ((dist x 0 - dist y 0) * (dist x 0 + dist y 0) -
            (dist x (stdBasis i) - dist y (stdBasis i)) *
              (dist x (stdBasis i) + dist y (stdBasis i))) / 2 := by
        rw [coord_recovery x i, coord_recovery y i]
        ring
      have hd0 : dist x 0 + dist y 0 ≤ 2 * (R + 1) := by
        rw [dist_zero_right, dist_zero_right]
        linarith
      have hdi_x : dist x (stdBasis i) ≤ R + 1 := by
        calc dist x (stdBasis i) = ‖x - stdBasis i‖ := dist_eq_norm _ _
          _ ≤ ‖x‖ + ‖stdBasis i‖ := norm_sub_le _ _
          _ = ‖x‖ + 1 := by simp [stdBasis]
          _ ≤ R + 1 := by linarith
      have hdi_y : dist y (stdBasis i) ≤ R + 1 := by
        calc dist y (stdBasis i) = ‖y - stdBasis i‖ := dist_eq_norm _ _
          _ ≤ ‖y‖ + ‖stdBasis i‖ := norm_sub_le _ _
          _ = ‖y‖ + 1 := by simp [stdBasis]
          _ ≤ R + 1 := by linarith
      have habs : |x i - y i| ≤
          (R + 1) * (|dist x 0 - dist y 0| + |dist x (stdBasis i) - dist y (stdBasis i)|) := by
        rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri := abs_sub
          ((dist x 0 - dist y 0) * (dist x 0 + dist y 0))
          ((dist x (stdBasis i) - dist y (stdBasis i)) *
            (dist x (stdBasis i) + dist y (stdBasis i)))
        rw [abs_mul, abs_mul,
          abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg),
          abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)] at htri
        nlinarith [abs_nonneg (dist x 0 - dist y 0),
          abs_nonneg (dist x (stdBasis i) - dist y (stdBasis i))]
      have hsq : (x i - y i) ^ 2 ≤
          ((R + 1) * (|dist x 0 - dist y 0| + |dist x (stdBasis i) - dist y (stdBasis i)|)) ^ 2 := by
        rw [← sq_abs (x i - y i)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have h2 : (|dist x 0 - dist y 0| + |dist x (stdBasis i) - dist y (stdBasis i)|) ^ 2 ≤
          2 * ((dist x 0 - dist y 0) ^ 2 + (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2) := by
        have hnn : 0 ≤ (|dist x 0 - dist y 0| - |dist x (stdBasis i) - dist y (stdBasis i)|) ^ 2 :=
          sq_nonneg _
        rw [← sq_abs (dist x 0 - dist y 0), ← sq_abs (dist x (stdBasis i) - dist y (stdBasis i))]
        linarith
      calc (x i - y i) ^ 2
          ≤ (R + 1) ^ 2 *
              (|dist x 0 - dist y 0| + |dist x (stdBasis i) - dist y (stdBasis i)|) ^ 2 := by
            simpa [mul_pow] using hsq
        _ ≤ (R + 1) ^ 2 *
              (2 * ((dist x 0 - dist y 0) ^ 2 +
                (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = 2 * (R + 1) ^ 2 *
              ((dist x 0 - dist y 0) ^ 2 + (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2) := by
            ring
    have hdist : dist x y ^ 2 = ∑ i : Fin n, (x i - y i) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hdist]
    calc ∑ i : Fin n, (x i - y i) ^ 2
        ≤ ∑ i : Fin n, 2 * (R + 1) ^ 2 *
            ((dist x 0 - dist y 0) ^ 2 + (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2) :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = 2 * (R + 1) ^ 2 *
            ((n : ℝ) * (dist x 0 - dist y 0) ^ 2 +
              ∑ i : Fin n, (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ K * ((dist x 0 - dist y 0) ^ 2 +
            ∑ i : Fin n, (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2) := by
          have hsum_nn : 0 ≤ ∑ i : Fin n, (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hd0_nn : 0 ≤ (dist x 0 - dist y 0) ^ 2 := sq_nonneg _
          have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hfac : (0 : ℝ) ≤ 2 * (R + 1) ^ 2 := by positivity
          calc 2 * (R + 1) ^ 2 *
                ((n : ℝ) * (dist x 0 - dist y 0) ^ 2 +
                  ∑ i : Fin n, (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2)
              ≤ 2 * (R + 1) ^ 2 *
                  (((n : ℝ) + 1) * ((dist x 0 - dist y 0) ^ 2 +
                    ∑ i : Fin n, (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2)) :=
                mul_le_mul_of_nonneg_left (by nlinarith) hfac
            _ = K * ((dist x 0 - dist y 0) ^ 2 +
                  ∑ i : Fin n, (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2) := by
                dsimp only [K]; ring
