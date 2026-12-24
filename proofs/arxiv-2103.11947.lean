import OMAStatements.S_arxiv_2103_11947

open OMA.S_arxiv_2103_11947 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947.main := by
  intro q θ hq
  set x : ℝ := 2 * Real.pi * θ with hx
  set E : ℂ := Complex.exp ((x : ℂ) * Complex.I) with hE
  set F : ℂ := Complex.exp (-(x : ℂ) * Complex.I) with hF
  have hEn : ‖E‖ = 1 := by rw [hE, Complex.norm_exp_ofReal_mul_I]
  have hFn : ‖F‖ = 1 := by
    rw [hF, show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hEF : E * F = 1 := by
    rw [hE, hF, ← Complex.exp_add]; simp
  set z : ℂ := (q : ℂ) * E with hz
  set w : ℂ := (q : ℂ) * F with hw
  have hqn : ‖(q : ℂ)‖ < 1 := by simpa using hq
  have hzn : ‖z‖ < 1 := by rw [hz, norm_mul, hEn, mul_one]; exact hqn
  have hwn : ‖w‖ < 1 := by rw [hw, norm_mul, hFn, mul_one]; exact hqn
  have h1 : HasSum (fun n : ℕ => spectralTerm q θ n) (1 - z)⁻¹ := by
    have e : (fun n : ℕ => spectralTerm q θ n) = fun n : ℕ => z ^ n := by
      funext n
      simp only [spectralTerm, hz, mul_pow, hE, ← Complex.exp_nat_mul]
      simp only [Int.natAbs_natCast, Int.cast_natCast]
      congr 2
      rw [hx]; push_cast; ring
    rw [e]; exact hasSum_geometric_of_norm_lt_one hzn
  have h2 : HasSum (fun n : ℕ => spectralTerm q θ (-(n + 1))) (w * (1 - w)⁻¹) := by
    have e : (fun n : ℕ => spectralTerm q θ (-(n + 1))) = fun n : ℕ => w * w ^ n := by
      funext n
      rw [← pow_succ']
      simp only [spectralTerm, hw, mul_pow, hF, ← Complex.exp_nat_mul]
      have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [this]
      congr 2
      push_cast
      rw [hx]; push_cast; ring
    rw [e]; exact (hasSum_geometric_of_norm_lt_one hwn).mul_left w
  have hs := h1.of_nat_of_neg_add_one h2
  rw [hs.tsum_eq]
  have hz1 : (1 - z) ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    rw [this] at hzn; simp at hzn
  have hw1 : (1 - w) ≠ 0 := by
    intro h; have : w = 1 := by linear_combination -h
    rw [this] at hwn; simp at hwn
  have hcos : (2 * (Real.cos x : ℂ)) = E + F := by
    rw [Complex.ofReal_cos, Complex.cos, hE, hF]; ring_nf
  have hden : 1 - 2 * (q : ℂ) * (Real.cos x : ℂ) + (q : ℂ) ^ 2 = (1 - z) * (1 - w) := by
    rw [hz, hw]
    linear_combination (-(q:ℂ)) * hcos + (-(q : ℂ)^2) * hEF
  rw [hden]
  field_simp
  rw [hz, hw]
  linear_combination (-(q:ℂ)^2) * hEF
