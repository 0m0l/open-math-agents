import OMAStatements.S_arxiv_2012_10759
import Mathlib

theorem Yden (c V : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => Real.sqrt (c ^ 2 + (a * V) ^ 2) ^ 3) 0 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const V).pow 2).const_add (c ^ 2)).sqrt
    (by simp; positivity)
  exact (h.pow 3).congr_deriv (by simp)

theorem Yterm (N : ℝ → ℝ) (N' : ℝ) (hN : HasDerivAt N N' 0) (c V : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a => N a / Real.sqrt (c ^ 2 + (a * V) ^ 2) ^ 3) (N' / c ^ 3) 0 := by
  have h0 : Real.sqrt (c ^ 2 + (0 * V) ^ 2) ^ 3 = c ^ 3 := by
    simp [Real.sqrt_sq hc.le]
  have h := hN.div (Yden c V hc) (by rw [h0]; positivity)
  refine h.congr_deriv ?_
  rw [h0]
  field_simp
  ring

theorem Ysin_pos (n j : ℕ) (hj : j ∈ Finset.Ico 1 n) :
    0 < Real.sin (OMA.S_arxiv_2012_10759.halfAngle n j) := by
  rw [Finset.mem_Ico] at hj
  unfold OMA.S_arxiv_2012_10759.halfAngle
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    positivity
  · rw [div_lt_iff₀ hn]
    have : (j : ℝ) < n := by exact_mod_cast hj.2
    nlinarith [Real.pi_pos]

theorem Yrefl (n k : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * k * OMA.S_arxiv_2012_10759.halfAngle n j) /
      Real.sin (OMA.S_arxiv_2012_10759.halfAngle n j) ^ 3 = 0 := by
  set F : ℕ → ℝ := fun j => Real.sin (2 * k * OMA.S_arxiv_2012_10759.halfAngle n j) /
      Real.sin (OMA.S_arxiv_2012_10759.halfAngle n j) ^ 3 with hF
  have hr : ∑ j ∈ Finset.Ico 1 n, F (n - j) = ∑ j ∈ Finset.Ico 1 n, F j := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [Finset.sum_Ico_reflect F 1 (show n ≤ n + 1 by omega),
        show n + 1 - n = 1 by omega, show n + 1 - 1 = n by omega]
  have hneg : ∀ j ∈ Finset.Ico 1 n, F (n - j) = - F j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have ha : OMA.S_arxiv_2012_10759.halfAngle n (n - j) =
        Real.pi - OMA.S_arxiv_2012_10759.halfAngle n j := by
      unfold OMA.S_arxiv_2012_10759.halfAngle
      rw [Nat.cast_sub (by omega)]
      field_simp
    simp only [hF, ha, Real.sin_pi_sub]
    have : 2 * (k : ℝ) * (Real.pi - OMA.S_arxiv_2012_10759.halfAngle n j) =
        ((2 * k : ℕ) : ℝ) * Real.pi - 2 * k * OMA.S_arxiv_2012_10759.halfAngle n j := by
      push_cast; ring
    rw [this, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    have he : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; simp
    rw [he]
    ring
  have : ∑ j ∈ Finset.Ico 1 n, F j = - ∑ j ∈ Finset.Ico 1 n, F j := by
    conv_lhs => rw [← hr]
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  linarith

theorem Yident (n k j : ℕ) (t : ℝ) (hj : j ∈ Finset.Ico 1 n) :
    OMA.S_arxiv_2012_10759.verticalDifference n k j t / OMA.S_arxiv_2012_10759.chord n j ^ 3 =
      (1 / 4) * (Real.sin (k * OMA.S_arxiv_2012_10759.halfAngle n j) ^ 2 /
        Real.sin (OMA.S_arxiv_2012_10759.halfAngle n j) ^ 3) * Real.sin t -
      (1 / 8) * Real.cos t * (Real.sin (2 * k * OMA.S_arxiv_2012_10759.halfAngle n j) /
        Real.sin (OMA.S_arxiv_2012_10759.halfAngle n j) ^ 3) := by
  have hs := (Ysin_pos n j hj).ne'
  unfold OMA.S_arxiv_2012_10759.verticalDifference OMA.S_arxiv_2012_10759.chord
    OMA.S_arxiv_2012_10759.delay
  set θ := OMA.S_arxiv_2012_10759.halfAngle n j
  have h1 : 2 * (k : ℝ) * θ = 2 * (k * θ) := by ring
  rw [h1, Real.sin_add, Real.cos_two_mul, Real.cos_sq']
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759.main := by
  intro n k t i hn
  unfold OMA.S_arxiv_2012_10759.verticalForce
  have hc : ∀ j ∈ Finset.Ico 1 n, 0 < OMA.S_arxiv_2012_10759.chord n j := fun j hj => by
    unfold OMA.S_arxiv_2012_10759.chord; have := Ysin_pos n j hj; positivity
  fin_cases i
  · have hd := HasDerivAt.fun_sum (u := Finset.Ico 1 n) (fun j hj =>
      Yterm (fun a => OMA.S_arxiv_2012_10759.numerator n k j t a 0) 0
        (by
          have : (fun a => OMA.S_arxiv_2012_10759.numerator n k j t a 0) =
              fun _ => 1 - Real.cos (2 * OMA.S_arxiv_2012_10759.halfAngle n j) := by
            funext a; simp [OMA.S_arxiv_2012_10759.numerator]
          rw [this]; exact hasDerivAt_const _ _)
        _ (OMA.S_arxiv_2012_10759.verticalDifference n k j t) (hc j hj))
    exact hd.congr_deriv (by simp)
  · have hd := HasDerivAt.fun_sum (u := Finset.Ico 1 n) (fun j hj =>
      Yterm (fun a => OMA.S_arxiv_2012_10759.numerator n k j t a 1) 0
        (by
          have : (fun a => OMA.S_arxiv_2012_10759.numerator n k j t a 1) =
              fun _ => -Real.sin (2 * OMA.S_arxiv_2012_10759.halfAngle n j) := by
            funext a; simp [OMA.S_arxiv_2012_10759.numerator]
          rw [this]; exact hasDerivAt_const _ _)
        _ (OMA.S_arxiv_2012_10759.verticalDifference n k j t) (hc j hj))
    exact hd.congr_deriv (by simp)
  · have hd := HasDerivAt.fun_sum (u := Finset.Ico 1 n) (fun j hj =>
      Yterm (fun a => OMA.S_arxiv_2012_10759.numerator n k j t a 2)
        (OMA.S_arxiv_2012_10759.verticalDifference n k j t)
        (by
          have : (fun a => OMA.S_arxiv_2012_10759.numerator n k j t a 2) =
              fun a => a * OMA.S_arxiv_2012_10759.verticalDifference n k j t := by
            funext a; simp [OMA.S_arxiv_2012_10759.numerator]
          rw [this]
          exact ((hasDerivAt_id (0 : ℝ)).mul_const _).congr_deriv (by simp))
        _ (OMA.S_arxiv_2012_10759.verticalDifference n k j t) (hc j hj))
    refine hd.congr_deriv ?_
    rw [Finset.sum_congr rfl (fun j hj => Yident n k j t hj), Finset.sum_sub_distrib,
      ← Finset.mul_sum, Yrefl, mul_zero, sub_zero, ← Finset.sum_mul, ← Finset.mul_sum]
    simp [OMA.S_arxiv_2012_10759.sk]
