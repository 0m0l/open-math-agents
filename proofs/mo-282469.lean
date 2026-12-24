import OMAStatements.S_mo_282469
import Mathlib

private lemma poch_one (n : ℕ) :
    ∏ j ∈ Finset.range n, ((1 : ℝ) + (j : ℝ)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    ring

private lemma poch_two (n : ℕ) :
    ∏ j ∈ Finset.range n, ((2 : ℝ) + (j : ℝ)) = ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n + 1), Nat.cast_mul]
    push_cast
    ring

private lemma norm_sq_sub_conj (z w : ℂ) :
    ‖z - star w‖ ^ 2 - ‖z - w‖ ^ 2 = 4 * z.im * w.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma one_sub_tanh_sq_eq (r : ℝ) :
    1 - Real.tanh (r / 2) ^ 2 = ((Real.cosh r + 1) / 2)⁻¹ := by
  have hc_pos : 0 < Real.cosh (r / 2) := Real.cosh_pos (r / 2)
  have hc_ne : Real.cosh (r / 2) ≠ 0 := ne_of_gt hc_pos
  have h1 : 1 - Real.tanh (r / 2) ^ 2 = (Real.cosh (r / 2) ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc_ne]
    linarith [Real.cosh_sq_sub_sinh_sq (r / 2)]
  have h2 : Real.cosh (r / 2) ^ 2 = (Real.cosh r + 1) / 2 := by
    have hdup : Real.cosh r = Real.cosh (2 * (r / 2)) := by ring_nf
    rw [hdup, Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq (r / 2)]
  rw [h1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_282469.main := by
  intro z w hzw
  dsimp only
  set r : ℝ := Real.arcosh (1 + ‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (2 * z.im * w.im))
  set u : ℝ := 1 - Real.tanh (r / 2) ^ 2
  set poch : ℝ → ℕ → ℝ := fun a n ↦ ∏ j ∈ Finset.range n, (a + (j : ℝ))
  set term : ℕ → ℝ := fun n ↦
    (poch 1 n * poch 1 n) / (poch 2 n * (n.factorial : ℝ)) * u ^ n
  have hzim : 0 < z.im := z.2
  have hwim : 0 < w.im := w.2
  have hprod_pos : 0 < z.im * w.im := mul_pos hzim hwim
  have hzw_ne : (z : ℂ) - (w : ℂ) ≠ 0 := by
    intro h
    apply hzw
    exact UpperHalfPlane.ext (sub_eq_zero.mp h)
  have hdiff_pos : 0 < ‖(z : ℂ) - (w : ℂ)‖ ^ 2 := by positivity
  have hc_ge : 1 ≤ 1 + ‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (2 * z.im * w.im) := by
    linarith [div_nonneg (le_of_lt hdiff_pos) (le_of_lt (show 0 < 2 * z.im * w.im by positivity))]
  have hsq_id : ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 = ‖(z : ℂ) - (w : ℂ)‖ ^ 2 + 4 * z.im * w.im := by
    have h0 := norm_sq_sub_conj (z : ℂ) (w : ℂ)
    change ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 - ‖(z : ℂ) - (w : ℂ)‖ ^ 2 = 4 * z.im * w.im at h0
    linarith
  have hden_pos : 0 < ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 := by linarith
  have hden_ne : (z : ℂ) - star (w : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hden_pos
    exact lt_irrefl 0 hden_pos
  have hu_eq : u = 4 * z.im * w.im / ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 := by
    change 1 - Real.tanh (r / 2) ^ 2 = _
    rw [one_sub_tanh_sq_eq r, Real.cosh_arcosh hc_ge]
    have h2pos : (2 * z.im * w.im : ℝ) ≠ 0 := by positivity
    have hdp : ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 ≠ 0 := ne_of_gt hden_pos
    field_simp [h2pos, hdp]
    linarith [hsq_id]
  have h1u_eq : 1 - u = ‖((z : ℂ) - (w : ℂ)) / ((z : ℂ) - star (w : ℂ))‖ ^ 2 := by
    rw [hu_eq, norm_div, div_pow]
    have hdp : ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 ≠ 0 := ne_of_gt hden_pos
    field_simp [hdp]
    linarith [hsq_id]
  have hu_pos : 0 < u := by
    rw [hu_eq]
    positivity
  have hu_lt : u < 1 := by
    have : 0 < 1 - u := by
      rw [h1u_eq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hzw_ne hden_ne))
    linarith
  have habs : |u| < 1 := by
    rw [abs_of_pos hu_pos]
    exact hu_lt
  have hterm : ∀ n : ℕ, term n = u ^ n / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    show (poch 1 n * poch 1 n) / (poch 2 n * (n.factorial : ℝ)) * u ^ n = _
    have hp1 : poch 1 n = (n.factorial : ℝ) := poch_one n
    have hp2 : poch 2 n = ((n + 1).factorial : ℝ) := poch_two n
    rw [hp1, hp2, Nat.factorial_succ, Nat.cast_mul]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hfac, hn1]
  have hlog_sum : HasSum (fun n : ℕ ↦ u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - u)) := by
    simpa [Nat.cast_add_one] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsum_term : Summable term := by
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hmul : Summable (fun n : ℕ ↦ u⁻¹ * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) :=
      hlog_sum.summable.mul_left u⁻¹
    refine hmul.congr fun n ↦ ?_
    rw [hterm n, pow_succ]
    field_simp [hu_ne]
  have hu_tsum : u * ∑' n : ℕ, term n = -Real.log (1 - u) := by
    calc u * ∑' n : ℕ, term n
        = ∑' n : ℕ, u * term n := (tsum_mul_left).symm
      _ = ∑' n : ℕ, u ^ (n + 1) / ((n + 1 : ℕ) : ℝ) :=
          tsum_congr fun n ↦ by rw [hterm n, pow_succ]; ring
      _ = -Real.log (1 - u) := hlog_sum.tsum_eq
  have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hmain_eq :
      -(Real.Gamma 1 ^ 2 / (4 * Real.pi * Real.Gamma 2)) * u * (∑' n : ℕ, term n) =
        (1 / (2 * Real.pi)) * Real.log ‖((z : ℂ) - (w : ℂ)) / ((z : ℂ) - star (w : ℂ))‖ := by
    rw [mul_assoc, hu_tsum, hG1, hG2, h1u_eq, Real.log_pow]
    push_cast
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  exact ⟨hu_pos, hu_lt, hu_eq, h1u_eq, hsum_term, hmain_eq⟩
