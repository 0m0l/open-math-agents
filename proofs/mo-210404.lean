import OMAStatements.S_mo_210404

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Filter Topology

namespace Mo210404Proof

noncomputable def r : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => r n - (r n) ^ 2 / 2

noncomputable def R (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, Real.cos (r k / 2)

noncomputable def Θ (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, r k / 2

noncomputable def ySeq (n : ℕ) : ℂ := (r n : ℂ)

noncomputable def xSeq (n : ℕ) : ℂ :=
  (R n : ℂ) * Complex.exp ((Θ n : ℂ) * Complex.I)

def XSet : Set ℂ := Metric.closedBall 0 1

def YSet : Set ℂ := (Complex.ofReal) '' Set.Icc (0 : ℝ) 1

def T₁ (z : ℂ) : ℂ := ((z.re - z.re ^ 2 : ℝ) : ℂ)

noncomputable def T₂ (x y : ℂ) : ℂ :=
  Complex.exp ((y.re : ℂ) * Complex.I) * x

-- The step sizes decrease, but their sum dominates a harmonic series.
private lemma r_bounds (n : ℕ) :
    1 / (2 * (n + 1 : ℝ)) ≤ r n ∧ r n ≤ 1 / 2 := by
  induction n with
  | zero => norm_num [r]
  | succ n ih =>
    rw [r, Nat.cast_succ]
    refine ⟨?_, by nlinarith [ih.2]⟩
    calc
      _ ≤ 1 / (2 * (n + 1 : ℝ)) - (1 / (2 * (n + 1 : ℝ)))^2 / 2 := by
        field_simp
        nlinarith
      _ ≤ _ := by nlinarith [ih.1, ih.2]

private lemma r_pos (n : ℕ) : 0 < r n :=
  lt_of_lt_of_le (by positivity) (r_bounds n).1

-- Each cosine loses at most (r n - r (n+1))/4, so the radius stays positive.
private lemma radius (n : ℕ) : 7 / 8 + r n / 4 ≤ R n := by
  induction n with
  | zero => norm_num [R, r]
  | succ n ih =>
    have hr := r_pos n
    have hc := Real.one_sub_sq_div_two_le_cos (x := r n / 2)
    have hu := (r_bounds n).2
    rw [r, show R (n + 1) = R n * Real.cos (r n / 2) from Finset.prod_range_succ _ _]
    calc
      _ ≤ (7 / 8 + r n / 4) * (1 - (r n / 2)^2 / 2) := by
        nlinarith [mul_nonneg (sq_nonneg (r n)) (sub_nonneg.mpr hu)]
      _ ≤ _ := mul_le_mul ih hc (by nlinarith) (by linarith)

private lemma xSeq_step (n : ℕ) :
    xSeq (n + 1) = (1 - (1 / 2 : ℝ)) • xSeq n + (1 / 2 : ℝ) • T₂ (xSeq n) (ySeq n) := by
  have key : (Real.cos (r n / 2) : ℂ) * Complex.exp (((r n / 2 : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((r n : ℂ) * Complex.I) + 1) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, div_mul_eq_mul_div, add_mul, ← Complex.exp_add,
      ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    push_cast
    ring_nf
  simp only [xSeq, R, Θ, Finset.sum_range_succ, Finset.prod_range_succ, T₂, ySeq,
    Complex.ofReal_re, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add,
    add_mul, Complex.exp_add]
  rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) by intros; ring, key]
  push_cast
  ring

private lemma not_tendsto_xSeq (xbar : ℂ) : ¬ Tendsto xSeq atTop (𝓝 xbar) := by
  intro ht
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (1 / 2) (by norm_num)
  -- Find the first quarter turn after N. The overshoot is at most 1/4.
  have hex : ∃ m, N ≤ m ∧ Real.pi / 2 ≤ Θ m - Θ N := by
    obtain ⟨m, hm, hsum⟩ := ((eventually_ge_atTop N).and
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
        (eventually_ge_atTop (4 * (Θ N + Real.pi / 2))))).exists
    have hb : (∑ k ∈ Finset.range m, (1 / (k + 1) : ℝ)) ≤ 4 * Θ m := by
      rw [Θ, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk := (r_bounds k).1
      rw [mul_comm (2 : ℝ), div_mul_eq_div_div] at hk
      linarith
    exact ⟨m, hm, by linarith⟩
  classical
  let m := Nat.find hex
  have ⟨hm, hlow⟩ : N ≤ m ∧ Real.pi / 2 ≤ Θ m - Θ N := Nat.find_spec hex
  have hgt : N < m := hm.lt_of_ne (by intro e; rw [← e] at hlow; linarith [Real.pi_pos])
  have hp : Θ (m - 1) - Θ N < Real.pi / 2 :=
    lt_of_not_ge fun h => Nat.find_min hex (show m - 1 < m by omega) ⟨by omega, h⟩
  have step : Θ m = Θ (m - 1) + r (m - 1) / 2 := by
    simpa [Θ, Nat.sub_add_cancel (show 1 ≤ m by omega)] using
      (Finset.sum_range_succ (fun k => r k / 2) (m - 1))
  have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hlow
    (by linarith [(r_bounds (m - 1)).2, Real.pi_gt_three])
  -- Rotate the earlier point onto the positive axis. The later point has nonpositive real part.
  let u := Complex.exp (((-Θ N : ℝ) : ℂ) * Complex.I)
  have proj (k : ℕ) : (xSeq k * u).re = R k * Real.cos (Θ k - Θ N) := by
    unfold xSeq u
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← sub_eq_add_neg]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero]
  have h := Complex.re_le_norm ((xSeq N - xSeq m) * u)
  rw [norm_mul, show ‖u‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one,
    sub_mul, Complex.sub_re, proj, proj, sub_self, Real.cos_zero, mul_one] at h
  have hd := hN N le_rfl m hm
  rw [dist_eq_norm] at hd
  linarith [radius N, r_pos N,
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ R m by linarith [radius m, r_pos m]) hc]

end Mo210404Proof

open Mo210404Proof in
theorem OMA.solution : type_of% @OMA.S_mo_210404.main := by
  intro hall
  have hX_comp : IsCompact XSet := isCompact_closedBall 0 1
  have hX_conv : Convex ℝ XSet := convex_closedBall 0 1
  have hY_comp : IsCompact YSet :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hY_conv : Convex ℝ YSet :=
    (convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
  have hT₁_maps : ∀ y ∈ YSet, T₁ y ∈ YSet := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t - t ^ 2, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp [T₁]
  have hT₁_lip : LipschitzOnWith 1 T₁ YSet := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [T₁, Complex.ofReal_re, NNReal.coe_one, one_mul]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real]
    have hfac : (s - s ^ 2) - (t - t ^ 2) = (s - t) * (1 - (s + t)) := by ring
    rw [hfac, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hle : |1 - (s + t)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (s - t)]
  have hT₂_maps : ∀ x ∈ XSet, ∀ y ∈ YSet,
      T₂ x y ∈ XSet := by
    intro x hx y _
    rw [XSet, Metric.mem_closedBall, dist_zero_right] at hx ⊢
    unfold T₂
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hx
  have hT₂_lip1 : ∀ y ∈ YSet,
      LipschitzOnWith 1 (fun x => T₂ x y) XSet := by
    intro y _
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x₁ _ x₂ _
    simp only [T₂, NNReal.coe_one, one_mul]
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hT₂_lip2 : ∃ K : NNReal, ∀ x ∈ XSet,
      LipschitzOnWith K (T₂ x) YSet := by
    refine ⟨1, fun x hx => ?_⟩
    rw [XSet, Metric.mem_closedBall, dist_zero_right] at hx
    rw [lipschitzOnWith_iff_norm_sub_le]
    rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩
    simp only [T₂, Complex.ofReal_re, NNReal.coe_one, one_mul]
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (norm_nonneg _) hx).trans ?_
    have fac : Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [fac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hx₀ : (1 : ℂ) ∈ XSet := by
    simp [XSet]
  have hy₀ : ((1 / 2 : ℝ) : ℂ) ∈ YSet :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hx0_eq : xSeq 0 = 1 := by
    simp [xSeq, R, Θ]
  have hy0_eq : ySeq 0 = ((1 / 2 : ℝ) : ℂ) := by
    simp [ySeq, r]
  have hy_step : ∀ n, ySeq (n + 1) =
      (1 - (1 / 2 : ℝ)) • ySeq n +
        (1 / 2 : ℝ) • T₁ (ySeq n) := by
    intro n
    simp only [ySeq, r, T₁, Complex.ofReal_re,
      Complex.real_smul]
    push_cast
    ring
  obtain ⟨xbar, _, _, hxtend, _⟩ :=
    hall ℂ XSet YSet T₁ T₂
      hX_comp hX_conv hY_comp hY_conv hT₁_maps hT₁_lip hT₂_maps hT₂_lip1 hT₂_lip2
      (1 / 2) (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      1 hx₀ ((1 / 2 : ℝ) : ℂ) hy₀ xSeq ySeq
      hx0_eq hy0_eq hy_step xSeq_step
  exact not_tendsto_xSeq xbar hxtend
