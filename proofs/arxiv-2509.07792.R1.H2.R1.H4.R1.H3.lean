import OMAReductions.R_arxiv_2509_07792_R1_H2_R1_H4_R1

namespace OMA.P_arxiv_2509_07792_R1_H2_R1_H4_R1_H3

open Complex Filter Topology Asymptotics

noncomputable def term (w : ℂ) : ℂ := Complex.log (w + 1) - Complex.log w - 1 / w

noncomputable def R (s : ℂ) : ℂ := ∑' j : ℕ, term (s + j)

noncomputable def D (s : ℂ) : ℂ := Complex.digamma s - Complex.log s - R s

theorem re_add_nat {s : ℂ} (j : ℕ) : (s + j).re = s.re + j := by simp

theorem re_pos_add_nat {s : ℂ} (hs : 0 < s.re) (j : ℕ) : 0 < (s + j).re := by
  rw [re_add_nat]
  positivity

theorem ne_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -m := by
  intro h
  have := congrArg Complex.re h
  simp only [neg_re, natCast_re] at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem log_add_one_sub_log {w : ℂ} (hw : 0 < w.re) :
    Complex.log (w + 1) - Complex.log w = Complex.log (1 + 1 / w) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hw1 : 0 < (w + 1).re := by simp; linarith
  have hw10 : w + 1 ≠ 0 := fun h => by simp [h] at hw1
  have h1 : |arg (w + 1)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw1)
  have h2 : |arg w| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have key : Complex.exp (Complex.log (w + 1) - Complex.log w) = 1 + 1 / w := by
    rw [Complex.exp_sub, Complex.exp_log hw10, Complex.exp_log hw0]
    field_simp
  rw [← key, Complex.log_exp]
  · rw [sub_im, log_im, log_im]
    have := abs_lt.mp h1
    have := abs_lt.mp h2
    linarith
  · rw [sub_im, log_im, log_im]
    have := abs_lt.mp h1
    have := abs_lt.mp h2
    linarith

theorem norm_term_le {w : ℂ} (hw : 0 < w.re) (h2 : 2 ≤ ‖w‖) : ‖term w‖ ≤ 1 / ‖w‖ ^ 2 := by
  have hw0 : 0 < ‖w‖ := by linarith
  have hz : ‖1 / w‖ = 1 / ‖w‖ := by rw [norm_div, norm_one]
  have hz2 : ‖1 / w‖ ≤ 1 / 2 := by
    rw [hz]
    rw [div_le_div_iff₀ hw0 (by norm_num)]
    linarith
  have hlt : ‖1 / w‖ < 1 := by linarith
  have hb := Complex.norm_log_one_add_sub_self_le hlt
  have hinv : (1 - ‖1 / w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have ht : term w = Complex.log (1 + 1 / w) - 1 / w := by
    unfold term
    rw [log_add_one_sub_log hw]
  rw [ht]
  calc ‖Complex.log (1 + 1 / w) - 1 / w‖ ≤ ‖1 / w‖ ^ 2 * (1 - ‖1 / w‖)⁻¹ / 2 := hb
    _ ≤ ‖1 / w‖ ^ 2 * 2 / 2 := by gcongr
    _ = 1 / ‖w‖ ^ 2 := by rw [hz]; ring

theorem differentiableAt_term {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ term w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hw1 : 0 < (w + 1).re := by simp; linarith
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z + 1)) w :=
    (differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hw1))).comp w
      (differentiableAt_id.add_const 1)
  have h2 : DifferentiableAt ℂ Complex.log w :=
    differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hw))
  have h3 : DifferentiableAt ℂ (fun z : ℂ => 1 / z) w :=
    (differentiableAt_const _).div differentiableAt_id hw0
  exact (h1.sub h2).sub h3

theorem norm_add_nat_sq {s : ℂ} (hs : 0 < s.re) (j : ℕ) :
    ‖s‖ ^ 2 + (j : ℝ) ^ 2 ≤ ‖s + j‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem nat_le_norm_add {s : ℂ} (hs : 0 < s.re) (j : ℕ) : (j : ℝ) ≤ ‖s + j‖ := by
  have h := re_le_norm (s + j)
  rw [re_add_nat] at h
  linarith

theorem summable_term {s : ℂ} (hs : 0 < s.re) : Summable fun j : ℕ => term (s + j) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun j : ℕ => 1 / (j : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.mpr (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hn := nat_le_norm_add hs j
  have hb := norm_term_le (re_pos_add_nat hs j) (hj2.trans hn)
  refine hb.trans ?_
  gcongr

theorem R_eq {s : ℂ} (hs : 0 < s.re) : R s = term s + R (s + 1) := by
  unfold R
  rw [(summable_term hs).tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  refine tsum_congr fun j => ?_
  ring_nf

theorem summable_inv_sq_add_two : Summable fun j : ℕ => 1 / ((j : ℝ) + 2) ^ 2 := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow (p := 2) |>.mpr (by norm_num))
  refine h.congr fun j => ?_
  push_cast
  ring

theorem differentiableOn_R : DifferentiableOn ℂ R {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have htail : DifferentiableOn ℂ (fun s => ∑' j : ℕ, term (s + ((j + 2 : ℕ) : ℂ)))
      {s : ℂ | 0 < s.re} := by
    refine differentiableOn_tsum_of_summable_norm summable_inv_sq_add_two ?_ hU ?_
    · intro j s hs
      exact (differentiableAt_term (re_pos_add_nat hs (j + 2))).comp s
        (differentiableAt_id.add_const _) |>.differentiableWithinAt
    · intro j s hs
      have hs' : 0 < s.re := hs
      have hn := nat_le_norm_add hs' (j + 2)
      push_cast at hn
      have h2 : (2 : ℝ) ≤ ‖s + ((j + 2 : ℕ) : ℂ)‖ := by
        push_cast
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      have hb := norm_term_le (re_pos_add_nat hs' (j + 2)) h2
      refine hb.trans ?_
      have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      push_cast at hb ⊢
      gcongr
  have heq : Set.EqOn R (fun s => term s + term (s + 1) + ∑' j : ℕ, term (s + ((j + 2 : ℕ) : ℂ)))
      {s : ℂ | 0 < s.re} := by
    intro s hs
    unfold R
    rw [← (summable_term hs).sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  refine DifferentiableOn.congr ?_ heq
  refine DifferentiableOn.add (DifferentiableOn.add ?_ ?_) htail
  · intro s hs
    exact (differentiableAt_term hs).differentiableWithinAt
  · intro s hs
    have hs' : 0 < (s + 1).re := by simp; linarith [show 0 < s.re from hs]
    exact ((differentiableAt_term hs').comp s (differentiableAt_id.add_const _)).differentiableWithinAt

theorem differentiableOn_digamma : DifferentiableOn ℂ Complex.digamma {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s (ne_neg_nat_of_re_pos hs)).differentiableWithinAt
  have hdG := hG.deriv hU
  rw [Complex.digamma_def]
  intro s hs
  have : logDeriv Complex.Gamma = fun s => deriv Complex.Gamma s / Complex.Gamma s := by
    funext s
    rw [logDeriv_apply]
  rw [this]
  exact (hdG s hs).div (hG s hs) (Complex.Gamma_ne_zero (ne_neg_nat_of_re_pos hs))

theorem differentiableOn_D : DifferentiableOn ℂ D {s : ℂ | 0 < s.re} := by
  refine (differentiableOn_digamma.sub ?_).sub differentiableOn_R
  intro s hs
  exact (differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hs))).differentiableWithinAt

theorem D_add_one {s : ℂ} (hs : 0 < s.re) : D (s + 1) = D s := by
  have hR := R_eq hs
  have hψ := Complex.digamma_apply_add_one s (ne_neg_nat_of_re_pos hs)
  unfold D
  rw [hψ, hR]
  unfold term
  rw [one_div]
  ring

theorem D_add_nat {s : ℂ} (hs : 0 < s.re) (n : ℕ) : D (s + n) = D s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < (s + n).re := re_pos_add_nat hs n
    rw [Nat.cast_succ, ← add_assoc, D_add_one h, ih]

theorem digamma_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ) := by
  have hxc : ∀ m : ℕ, (x : ℂ) ≠ -m := ne_neg_nat_of_re_pos (by simpa using hx)
  have hxr : ∀ m : ℕ, x ≠ -m := by
    intro m h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (Complex.differentiableAt_Gamma _ hxc).hasDerivAt
  have h1 := hd.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (Real.Gamma y : ℂ)) ((deriv Real.Gamma x : ℝ) : ℂ) x :=
    (Real.differentiableAt_Gamma hxr).hasDerivAt.ofReal_comp
  have h3 : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y : ℝ => (Real.Gamma y : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [h3] at h1
  have h4 := h1.unique h2
  rw [Complex.digamma_def, logDeriv_apply, h4, Complex.Gamma_ofReal]
  push_cast
  rfl

theorem real_digamma_bounds {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) ≤ deriv Real.Gamma x / Real.Gamma x ∧
      deriv Real.Gamma x / Real.Gamma x ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hxr : ∀ m : ℕ, x ≠ -m := by
    intro m h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hΓ := (Real.differentiableAt_Gamma hxr).hasDerivAt
  have hΓpos := Real.Gamma_pos_of_pos hx0
  have hΓ1 := Real.Gamma_pos_of_pos hx1
  have hf : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma x / Real.Gamma x) x :=
    hΓ.log hΓpos.ne'
  have hconv := Real.convexOn_log_Gamma
  have hup := hconv.deriv_le_slope (x := x) (y := x + 1) hx0 (show (0 : ℝ) < x + 1 by linarith)
    (by linarith) hf.differentiableAt
  have hlo := hconv.slope_le_deriv (x := x - 1) (y := x) hx1 hx0 (by linarith)
    hf.differentiableAt
  have e1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx0.ne'
  have e2 : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
    have := Real.Gamma_add_one (s := x - 1) hx1.ne'
    rwa [sub_add_cancel] at this
  have hs1 : slope (Real.log ∘ Real.Gamma) x (x + 1) = Real.log x := by
    rw [slope_def_field]
    simp only [Function.comp_apply]
    rw [e1, Real.log_mul hx0.ne' hΓpos.ne']
    ring
  have hs2 : slope (Real.log ∘ Real.Gamma) (x - 1) x = Real.log (x - 1) := by
    rw [slope_def_field]
    simp only [Function.comp_apply]
    rw [e2, Real.log_mul hx1.ne' hΓ1.ne']
    ring
  rw [hs1, hf.deriv] at hup
  rw [hs2, hf.deriv] at hlo
  exact ⟨hlo, hup⟩

theorem norm_digamma_sub_log_real {a : ℝ} (ha : 2 ≤ a) :
    ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ)‖ ≤ 1 / (a - 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  obtain ⟨hlo, hup⟩ := real_digamma_bounds (show 1 < a by linarith)
  rw [digamma_ofReal ha0, ← Complex.ofReal_log ha0.le, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  have hl : Real.log a - Real.log (a - 1) ≤ 1 / (a - 1) := by
    rw [← Real.log_div ha0.ne' ha1.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha0 ha1)
    have e : a / (a - 1) - 1 = 1 / (a - 1) := by
      field_simp
      ring
    linarith
  have hpos : 0 < 1 / (a - 1) := div_pos one_pos ha1
  constructor <;> linarith

theorem hasSum_telescope {a : ℝ} (ha : 2 ≤ a) :
    HasSum (fun j : ℕ => 2 * (1 / (a + j - 1) - 1 / (a + j))) (2 / (a - 1)) := by
  have hnn : ∀ j : ℕ, 0 ≤ 1 / (a + j - 1) - 1 / (a + j) := by
    intro j
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h : HasSum (fun j : ℕ => 1 / (a + j - 1) - 1 / (a + j)) (1 / (a - 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hf : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / (a + i - 1) - 1 / (a + i)) =
        1 / (a - 1) - 1 / (a + n - 1) := by
      intro n
      have := Finset.sum_range_sub' (fun i : ℕ => 1 / (a + i - 1)) n
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring_nf
    have ht : Tendsto (fun n : ℕ => 1 / (a + n - 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have e : (fun n : ℕ => a + (n : ℝ) - 1) = fun n : ℕ => (n : ℝ) + (a - 1) := by
        funext n
        ring
      rw [e]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := (tendsto_const_nhds (x := 1 / (a - 1))).sub ht
    rw [sub_zero] at this
    exact this.congr fun n => (hf n).symm
  have e : (2 : ℝ) / (a - 1) = 2 * (1 / (a - 1)) := by ring
  rw [e]
  exact h.mul_left 2

theorem norm_R_le {s : ℂ} (hs : 0 < s.re) (h2 : 2 ≤ ‖s‖) : ‖R s‖ ≤ 2 / (‖s‖ - 1) := by
  unfold R
  refine tsum_of_norm_bounded (hasSum_telescope h2) fun j => ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hsq := norm_add_nat_sq hs j
  have hn0 := norm_nonneg (s + (j : ℂ))
  have hn2 : 2 ≤ ‖s + j‖ := by nlinarith
  have hb := norm_term_le (re_pos_add_nat hs j) hn2
  refine hb.trans ?_
  have hpos2 : 0 < ‖s‖ ^ 2 + (j : ℝ) ^ 2 := by positivity
  have hapos : 0 < ‖s‖ + j - 1 := by linarith
  have hapos' : 0 < ‖s‖ + j := by linarith
  calc 1 / ‖s + j‖ ^ 2 ≤ 1 / (‖s‖ ^ 2 + (j : ℝ) ^ 2) := one_div_le_one_div_of_le hpos2 hsq
    _ ≤ 2 * (1 / (‖s‖ + j - 1) - 1 / (‖s‖ + j)) := by
      have e : 1 / (‖s‖ + j - 1) - 1 / (‖s‖ + j) = 1 / ((‖s‖ + j - 1) * (‖s‖ + j)) := by
        field_simp
        ring
      rw [e, mul_one_div, div_le_div_iff₀ hpos2 (mul_pos hapos hapos')]
      nlinarith [sq_nonneg (‖s‖ - (j : ℝ))]

theorem norm_D_real_le {a : ℝ} (ha : 2 ≤ a) : ‖D (a : ℂ)‖ ≤ 3 / (a - 1) := by
  have hre : 0 < ((a : ℝ) : ℂ).re := by simp; linarith
  have hnorm : ‖((a : ℝ) : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 := norm_digamma_sub_log_real ha
  have h2 := norm_R_le hre (by rw [hnorm]; exact ha)
  rw [hnorm] at h2
  unfold D
  calc ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ) - R (a : ℂ)‖
      ≤ ‖Complex.digamma (a : ℂ) - Complex.log (a : ℂ)‖ + ‖R (a : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 / (a - 1) + 2 / (a - 1) := add_le_add h1 h2
    _ = 3 / (a - 1) := by ring

theorem D_eq_zero_real {x : ℝ} (hx : 0 < x) : D (x : ℂ) = 0 := by
  have hb : ∀ n : ℕ, 2 ≤ n → ‖D (x : ℂ)‖ ≤ 3 / (x + n - 1) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : D (x : ℂ) = D ((x + n : ℝ) : ℂ) := by
      push_cast
      exact (D_add_nat (by simpa using hx) n).symm
    rw [hD]
    exact norm_D_real_le (by linarith)
  have ht : Tendsto (fun n : ℕ => 3 / (x + n - 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have e : (fun n : ℕ => x + (n : ℝ) - 1) = fun n : ℕ => (n : ℝ) + (x - 1) := by
      funext n
      ring
    rw [e]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hle : ‖D (x : ℂ)‖ ≤ 0 := ge_of_tendsto ht (eventually_atTop.mpr ⟨2, hb⟩)
  exact norm_le_zero_iff.mp hle

theorem D_eq_zero {s : ℂ} (hs : 0 < s.re) : D s = 0 := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ D {s : ℂ | 0 < s.re} := differentiableOn_D.analyticOnNhd hU
  have hP : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), D z = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine ht.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
    exact D_eq_zero_real ht
  have := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hP h1 hfreq hs
  simpa using this

noncomputable def G (w : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (Real.pi * w / 2)

theorem G_eq : G = fun w : ℂ =>
    2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (Real.pi * w / 2) := rfl

theorem two_pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)

theorem cos_ne {u : ℂ} (hu : u.im ≠ 0) : Complex.cos (Real.pi * u / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have h1 := congrArg Complex.im hk
  have e1 : ((Real.pi : ℂ) * u / 2).im = Real.pi * u.im / 2 := by simp
  have e2 : ((2 * (k : ℂ) + 1) * Real.pi / 2).im = 0 := by simp
  rw [e1, e2] at h1
  have : u.im = 0 := by
    have hpi := Real.pi_pos
    nlinarith [h1]
  exact hu this

theorem not_neg_nat {u : ℂ} (hre : 0 < u.re) : ∀ m : ℕ, u ≠ -m := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem G_ne {u : ℂ} (hre : 0 < u.re) (him : u.im ≠ 0) : G u ≠ 0 := by
  unfold G
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) (cos_ne him)
  · intro h
    exact two_pi_ne ((Complex.cpow_eq_zero_iff _ _).mp h).1
  · exact Complex.Gamma_ne_zero (not_neg_nat hre)

noncomputable def ell (u : ℂ) : ℂ :=
  -Complex.log (2 * Real.pi) + Complex.digamma u -
    Real.pi / 2 * (Complex.sin (Real.pi * u / 2) / Complex.cos (Real.pi * u / 2))

theorem hasDerivAt_G {u : ℂ} (hre : 0 < u.re) (him : u.im ≠ 0) :
    HasDerivAt G (G u * ell u) u := by
  have hn := not_neg_nat hre
  have hΓ0 := Complex.Gamma_ne_zero hn
  have hc0 := cos_ne him
  have h1 : HasDerivAt (fun w : ℂ => (2 * (Real.pi : ℂ)) ^ (-w))
      ((2 * (Real.pi : ℂ)) ^ (-u) * Complex.log (2 * Real.pi) * (-1)) u :=
    (hasDerivAt_neg u).const_cpow (Or.inl two_pi_ne)
  have hΓ : HasDerivAt Complex.Gamma (Complex.digamma u * Complex.Gamma u) u := by
    have hd := (Complex.differentiableAt_Gamma u hn).hasDerivAt
    have e : deriv Complex.Gamma u = Complex.digamma u * Complex.Gamma u := by
      rw [Complex.digamma_def, logDeriv_apply]
      field_simp
    rwa [e] at hd
  have hl : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) u := by
    simpa using ((hasDerivAt_id u).const_mul (Real.pi : ℂ)).div_const 2
  have hc : HasDerivAt (fun w : ℂ => Complex.cos (Real.pi * w / 2))
      (-Complex.sin (Real.pi * u / 2) * (Real.pi / 2)) u :=
    (Complex.hasDerivAt_cos _).comp u hl
  have hG := ((h1.const_mul 2).mul hΓ).mul hc
  rw [G_eq]
  refine hG.congr_deriv ?_
  simp only [ell, Pi.mul_apply]
  field_simp
  ring

theorem deriv_G {u : ℂ} (hre : 0 < u.re) (him : u.im ≠ 0) : deriv G u = G u * ell u :=
  (hasDerivAt_G hre him).deriv

noncomputable def lam (u : ℂ) : ℂ := Complex.log (I * u) - Complex.log (2 * Real.pi)

theorem digamma_eq {u : ℂ} (hre : 0 < u.re) : Complex.digamma u = Complex.log u + R u := by
  have h := D_eq_zero hre
  unfold D at h
  linear_combination h

theorem log_I_mul {u : ℂ} (hre : 0 < u.re) (him : u.im < 0) :
    Complex.log (I * u) = Real.pi / 2 * I + Complex.log u := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  have harg1 : Complex.arg u < 0 := Complex.arg_neg_iff.mpr him
  have harg2 : |Complex.arg u| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have harg3 := (abs_lt.mp harg2).1
  rw [(Complex.log_mul_eq_add_log_iff I_ne_zero hu0).mpr, Complex.log_I]
  rw [Complex.arg_I]
  constructor <;> linarith [Real.pi_pos]

theorem ell_sub_lam {u : ℂ} (hre : 0 < u.re) (him : u.im < 0) :
    ell u - lam u = R u - Real.pi / 2 *
      (Complex.sin (Real.pi * u / 2) / Complex.cos (Real.pi * u / 2) + I) := by
  unfold ell lam
  rw [digamma_eq hre, log_I_mul hre him]
  ring

theorem tan_bound {u : ℂ} (him : u.im ≤ -1) :
    ‖Complex.sin (Real.pi * u / 2) / Complex.cos (Real.pi * u / 2) + I‖ ≤
      4 * Real.exp (Real.pi * u.im) := by
  set z : ℂ := Real.pi * u / 2 with hz
  have hzi : z.im = Real.pi * u.im / 2 := by rw [hz]; simp
  set a := Complex.exp (z * I) with ha
  set b := Complex.exp (-z * I) with hb
  have hna : ‖a‖ = Real.exp (-(Real.pi * u.im / 2)) := by
    rw [ha, Complex.norm_exp]
    congr 1
    simp [hzi]
  have hnb : ‖b‖ = Real.exp (Real.pi * u.im / 2) := by
    rw [hb, Complex.norm_exp]
    congr 1
    simp [hzi]
  have hY : Real.pi / 2 ≤ -(Real.pi * u.im / 2) := by nlinarith [Real.pi_pos]
  have hea : 2 ≤ ‖a‖ := by
    rw [hna]
    have h1 : Real.pi / 2 + 1 ≤ Real.exp (Real.pi / 2) := by
      linarith [Real.add_one_le_exp (Real.pi / 2)]
    have h2 : Real.exp (Real.pi / 2) ≤ Real.exp (-(Real.pi * u.im / 2)) := Real.exp_le_exp.mpr hY
    linarith [Real.pi_gt_three]
  have hnb1 : ‖b‖ ≤ 1 := by
    rw [hnb]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hab : ‖a‖ / 2 ≤ ‖a + b‖ := by
    have := norm_sub_norm_le a (-b)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have hab0 : 0 < ‖a + b‖ := by linarith
  have hsin : Complex.sin z = (b - a) * I / 2 := by rw [Complex.sin]
  have hcos : Complex.cos z = (a + b) / 2 := by rw [Complex.cos]
  have hne : a + b ≠ 0 := norm_pos_iff.mp hab0
  have e : Complex.sin z / Complex.cos z + I = 2 * I * b / (a + b) := by
    rw [hsin, hcos]
    field_simp
    ring_nf
  rw [e, norm_div, norm_mul, norm_mul, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num,
    div_le_iff₀ hab0]
  have hexp : Real.exp (Real.pi * u.im) * ‖a‖ = ‖b‖ := by
    rw [hna, hnb, ← Real.exp_add]
    ring_nf
  nlinarith [norm_nonneg b, Real.exp_pos (Real.pi * u.im)]

theorem exp_neg_le {y : ℝ} (hy : 0 < y) : Real.exp (-(Real.pi * y)) ≤ 1 / (Real.pi * y) := by
  have hp : 0 < Real.pi * y := by positivity
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le hp
  linarith [Real.add_one_le_exp (Real.pi * y)]

theorem eps_bound {u : ℂ} (hre1 : 1 / 4 ≤ u.re) (_hre2 : u.re ≤ 2) (him : u.im ≤ -3) :
    ‖ell u - lam u‖ ≤ 5 / (-u.im) := by
  have hre : 0 < u.re := by linarith
  have hy : 0 < -u.im := by linarith
  rw [ell_sub_lam hre (by linarith)]
  have hnu : -u.im ≤ ‖u‖ := by
    have := Complex.abs_im_le_norm u
    rw [abs_of_neg (by linarith)] at this
    exact this
  have hR := norm_R_le hre (by linarith)
  have hR' : ‖R u‖ ≤ 3 / (-u.im) := by
    refine hR.trans ?_
    rw [div_le_div_iff₀ (by linarith) hy]
    nlinarith
  have hT := tan_bound (u := u) (by linarith)
  have hE : Real.exp (Real.pi * u.im) ≤ 1 / (Real.pi * -u.im) := by
    have := exp_neg_le hy
    rwa [show -(Real.pi * -u.im) = Real.pi * u.im by ring] at this
  have hT' : ‖(Real.pi : ℂ) / 2 * (Complex.sin (Real.pi * u / 2) /
      Complex.cos (Real.pi * u / 2) + I)‖ ≤ 2 / (-u.im) := by
    rw [norm_mul, show ‖(Real.pi : ℂ) / 2‖ = Real.pi / 2 by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num]
    calc Real.pi / 2 * ‖Complex.sin (Real.pi * u / 2) / Complex.cos (Real.pi * u / 2) + I‖ ≤
        Real.pi / 2 * (4 * Real.exp (Real.pi * u.im)) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ ≤ Real.pi / 2 * (4 * (1 / (Real.pi * -u.im))) := by
          gcongr
      _ = 2 / (-u.im) := by field_simp; ring
  calc ‖R u - (Real.pi : ℂ) / 2 * (Complex.sin (Real.pi * u / 2) /
        Complex.cos (Real.pi * u / 2) + I)‖ ≤ ‖R u‖ + ‖(Real.pi : ℂ) / 2 *
        (Complex.sin (Real.pi * u / 2) / Complex.cos (Real.pi * u / 2) + I)‖ := norm_sub_le _ _
    _ ≤ 3 / (-u.im) + 2 / (-u.im) := add_le_add hR' hT'
    _ = 5 / (-u.im) := by ring

theorem lam_hasDerivAt {u : ℂ} (him : u.im < 0) : HasDerivAt lam (1 / u) u := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at him
    simp at him
  have hs : I * u ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp
    linarith
  have h := ((hasDerivAt_id u).const_mul I).clog hs
  have h2 := h.sub_const (Complex.log (2 * Real.pi))
  unfold lam
  refine h2.congr_deriv ?_
  simp only [id]
  field_simp

theorem log_two_pi_le : Real.log (2 * Real.pi) ≤ 6 := by
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
  linarith [Real.pi_lt_d2]

theorem clog_two_pi : Complex.log (2 * Real.pi) = (Real.log (2 * Real.pi) : ℂ) := by
  rw [Complex.ofReal_log (by positivity)]
  push_cast
  rfl

theorem lam_bound {u : ℂ} (hre0 : 0 ≤ u.re) (hre2 : u.re ≤ 2) (him : u.im ≤ -3) :
    ‖lam u‖ ≤ Real.log (-u.im) + 10 := by
  have hy : 3 ≤ -u.im := by linarith
  have hnu1 : -u.im ≤ ‖u‖ := by
    have := Complex.abs_im_le_norm u
    rw [abs_of_neg (by linarith)] at this
    exact this
  have hnu2 : ‖u‖ ≤ 2 * (-u.im) := by
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg hre0, abs_of_neg (by linarith)]
    linarith
  have hIu : ‖I * u‖ = ‖u‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have hlog : ‖Complex.log (I * u)‖ ≤ Real.log (-u.im) + 4 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im, hIu]
    have h1 : 0 ≤ Real.log ‖u‖ := Real.log_nonneg (by linarith)
    have h2 : Real.log ‖u‖ ≤ Real.log 2 + Real.log (-u.im) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) hnu2
    have h3 := Complex.abs_arg_le_pi (I * u)
    rw [abs_of_nonneg h1]
    linarith [Real.log_two_lt_d9, Real.pi_lt_d2]
  have h2pi : ‖Complex.log (2 * Real.pi)‖ ≤ 6 := by
    rw [clog_two_pi, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    exact log_two_pi_le
  unfold lam
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem log_one_add_bound {z : ℂ} (hz : ‖z‖ ≤ 5 / 8) : ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have hz1 : ‖z‖ < 1 := by linarith
  have h := Complex.norm_log_one_add_sub_self_le hz1
  have hinv : (1 - ‖z‖)⁻¹ ≤ 8 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hz0 := norm_nonneg z
  calc ‖Complex.log (1 + z)‖ = ‖(Complex.log (1 + z) - z) + z‖ := by ring_nf
    _ ≤ ‖Complex.log (1 + z) - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 + ‖z‖ := add_le_add h le_rfl
    _ ≤ ‖z‖ ^ 2 * (8 / 3) / 2 + ‖z‖ := by gcongr
    _ ≤ 2 * ‖z‖ := by nlinarith

theorem lam_vs_L {t : ℝ} (ht : 2 ≤ t) :
    ‖lam (5 / 4 - t * I) - (Real.log (t / (2 * Real.pi)) : ℂ)‖ ≤ 3 / t := by
  have ht0 : 0 < t := by linarith
  have e1 : I * (5 / 4 - t * I) = (t : ℂ) * (1 + (5 / (4 * t) : ℝ) * I) := by
    have : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hne : (1 + ((5 / (4 * t) : ℝ) : ℂ) * I) ≠ 0 := by
    set r : ℝ := 5 / (4 * t) with hr
    intro h
    have := congrArg Complex.re h
    simp at this
  have hz : ‖((5 / (4 * t) : ℝ) : ℂ) * I‖ = 5 / (4 * t) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hz58 : ‖((5 / (4 * t) : ℝ) : ℂ) * I‖ ≤ 5 / 8 := by
    rw [hz, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  unfold lam
  rw [e1, Complex.log_ofReal_mul ht0 hne, clog_two_pi,
    Real.log_div ht0.ne' (by positivity : (2 * Real.pi) ≠ 0)]
  push_cast
  have e2 : (Real.log t : ℂ) + Complex.log (1 + ((5 / (4 * t) : ℝ) : ℂ) * I) -
      (Real.log (2 * Real.pi) : ℂ) - ((Real.log t : ℂ) - (Real.log (2 * Real.pi) : ℂ)) =
      Complex.log (1 + ((5 / (4 * t) : ℝ) : ℂ) * I) := by ring
  have e3 : ((5 / (4 * t) : ℝ) : ℂ) = 5 / (4 * (t : ℂ)) := by push_cast; ring
  rw [← e3, e2]
  refine (log_one_add_bound hz58).trans ?_
  rw [hz, show 2 * (5 / (4 * t)) = 5 / (2 * t) by field_simp; ring,
    div_le_div_iff₀ (by positivity) ht0]
  nlinarith

noncomputable def P (j : ℕ) (u : ℂ) : ℂ := iteratedDeriv j G u / G u

theorem G_analytic : AnalyticOnNhd ℂ G {u : ℂ | 0 < u.re} :=
  (OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.G_diff G G_eq).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

theorem iter_hasDerivAt (j : ℕ) {u : ℂ} (hre : 0 < u.re) :
    HasDerivAt (iteratedDeriv j G) (iteratedDeriv (j + 1) G u) u := by
  have h : DifferentiableAt ℂ (iteratedDeriv j G) u := by
    rw [iteratedDeriv_eq_iterate]
    exact (G_analytic.iterated_deriv j u hre).differentiableAt
  rw [iteratedDeriv_succ]
  exact h.hasDerivAt

theorem P_hasDerivAt (j : ℕ) {u : ℂ} (hre : 0 < u.re) (him : u.im ≠ 0) :
    HasDerivAt (P j) (P (j + 1) u - ell u * P j u) u := by
  have hG0 := G_ne hre him
  have h := (iter_hasDerivAt j hre).div (hasDerivAt_G hre him) hG0
  unfold P
  refine h.congr_deriv ?_
  field_simp

theorem pow_pred_mul' (j : ℕ) (x : ℝ) : (j : ℝ) * x ^ (j - 1) * x = j * x ^ j := by
  rcases j with _ | j
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem norm_pow_sub_pow_le (a b : ℂ) {M : ℝ} (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (j : ℕ) : ‖a ^ j - b ^ j‖ ≤ j * M ^ (j - 1) * ‖a - b‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : a ^ (j + 1) - b ^ (j + 1) = a * (a ^ j - b ^ j) + (a - b) * b ^ j := by ring
    rw [e]
    have hbj : ‖b ^ j‖ ≤ M ^ j := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb j
    have hab := norm_nonneg (a - b)
    calc ‖a * (a ^ j - b ^ j) + (a - b) * b ^ j‖ ≤ ‖a‖ * ‖a ^ j - b ^ j‖ + ‖a - b‖ * ‖b ^ j‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ M * (j * M ^ (j - 1) * ‖a - b‖) + ‖a - b‖ * M ^ j := by
          refine add_le_add (mul_le_mul ha ih (norm_nonneg _) hM)
            (mul_le_mul_of_nonneg_left hbj hab)
      _ = ((j : ℝ) * M ^ (j - 1) * M) * ‖a - b‖ + ‖a - b‖ * M ^ j := by ring
      _ = ((j + 1 : ℕ) : ℝ) * M ^ (j + 1 - 1) * ‖a - b‖ := by
          rw [pow_pred_mul', Nat.add_sub_cancel]
          push_cast
          ring

theorem log_shift_le {y z : ℝ} (hy : 2 ≤ y) (hz1 : y - 1 ≤ z) (hz2 : z ≤ y + 1) (_hz0 : 1 ≤ z) :
    Real.log z ≤ 2 * Real.log y := by
  have h2 : Real.log (y ^ 2) = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  rw [← h2]
  exact Real.log_le_log (by linarith) (by nlinarith)

theorem claim (j : ℕ) : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 / 4 → ∃ C T0 : ℝ, 3 ≤ T0 ∧ 0 ≤ C ∧
    ∀ u : ℂ, |u.re - 5 / 4| ≤ ρ → u.im ≤ -T0 →
      ‖P j u - lam u ^ j‖ ≤ C * Real.log (-u.im) ^ j / (-u.im) := by
  induction j with
  | zero =>
    intro ρ _ hρ
    refine ⟨0, 3, le_rfl, le_rfl, fun u hu him => ?_⟩
    have hre : 0 < u.re := by have := (abs_le.mp hu).1; linarith
    have hG0 := G_ne hre (by linarith : u.im < 0).ne
    simp [P, hG0]
  | succ j ih =>
    intro ρ hρ0 hρ
    set ρ' := (ρ + 1 / 4) / 2 with hρ'
    set δ := ρ' - ρ with hδ
    have hδ0 : 0 < δ := by rw [hδ, hρ']; linarith
    have hδ1 : δ ≤ 1 / 8 := by rw [hδ, hρ']; linarith
    obtain ⟨C', T0', hT0', hC'0, hC'⟩ := ih ρ' (by rw [hρ']; linarith) (by rw [hρ']; linarith)
    set K : ℝ := C' * 2 ^ j * 2 / δ + j * 11 ^ j + 11 * C' + 5 * (11 ^ j + C') with hK
    have hK0 : 0 ≤ K := by positivity
    refine ⟨K, T0' + 1, by linarith, hK0, fun u hu him => ?_⟩
    set y := -u.im with hy
    have hy4 : 4 ≤ y := by linarith
    have hy0 : 0 < y := by linarith
    have hu' := abs_le.mp hu
    have hre1 : 1 ≤ u.re := by linarith
    have hre2 : u.re ≤ 3 / 2 := by linarith
    have him0 : u.im < 0 := by linarith
    have hl1 : 1 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le hy0]
      linarith [Real.exp_one_lt_d9]
    set ℓ := Real.log y with hℓ
    set f : ℂ → ℂ := fun z => P j z - lam z ^ j with hf
    have hfd : ∀ z : ℂ, 0 < z.re → z.im < 0 →
        HasDerivAt f (P (j + 1) z - ell z * P j z - j * lam z ^ (j - 1) * (1 / z)) z := by
      intro z hz1 hz2
      exact (P_hasDerivAt j hz1 hz2.ne).sub ((lam_hasDerivAt hz2).pow j)
    have hball : ∀ z ∈ Metric.closedBall u δ, |z.re - u.re| ≤ δ ∧ |z.im - u.im| ≤ δ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      refine ⟨?_, ?_⟩
      · have := Complex.abs_re_le_norm (z - u)
        rw [Complex.sub_re] at this
        linarith
      · have := Complex.abs_im_le_norm (z - u)
        rw [Complex.sub_im] at this
        linarith
    have hdiff : DifferentiableOn ℂ f (Metric.closedBall u δ) := by
      intro z hz
      obtain ⟨h1, h2⟩ := hball z hz
      have h1' := abs_le.mp h1
      have h2' := abs_le.mp h2
      exact (hfd z (by linarith) (by linarith)).differentiableAt.differentiableWithinAt
    have hdcc : DiffContOnCl ℂ f (Metric.ball u δ) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball u hδ0.ne']
      exact hdiff
    have hsph : ∀ z ∈ Metric.sphere u δ, ‖f z‖ ≤ C' * (2 * ℓ) ^ j * (2 / y) := by
      intro z hz
      obtain ⟨h1, h2⟩ := hball z (Metric.sphere_subset_closedBall hz)
      have h1' := abs_le.mp h1
      have h2' := abs_le.mp h2
      have hzr : |z.re - 5 / 4| ≤ ρ' := by
        rw [abs_le]
        constructor <;> linarith
      have hzi : z.im ≤ -T0' := by linarith
      have hb := hC' z hzr hzi
      have hyz1 : y - 1 ≤ -z.im := by linarith
      have hyz2 : -z.im ≤ y + 1 := by linarith
      have hyz0 : 3 ≤ -z.im := by linarith
      have hlz : Real.log (-z.im) ≤ 2 * ℓ := log_shift_le (by linarith) hyz1 hyz2 (by linarith)
      have hlz0 : 0 ≤ Real.log (-z.im) := Real.log_nonneg (by linarith)
      have hinv : 1 / (-z.im) ≤ 2 / y := by
        rw [div_le_div_iff₀ (by linarith) hy0]
        linarith
      calc ‖f z‖ = ‖P j z - lam z ^ j‖ := rfl
        _ ≤ C' * Real.log (-z.im) ^ j / (-z.im) := hb
        _ = C' * Real.log (-z.im) ^ j * (1 / (-z.im)) := by ring
        _ ≤ C' * (2 * ℓ) ^ j * (2 / y) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlz0 hlz j) hC'0) hinv
            (by positivity) (by positivity)
    have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ0 hdcc hsph
    rw [(hfd u (by linarith) him0).deriv] at hcau
    have hlam := lam_bound (u := u) (by linarith) (by linarith) (by linarith)
    have heps := eps_bound (u := u) (by linarith) (by linarith) (by linarith)
    have hIH := hC' u (by rw [abs_le]; constructor <;> linarith) (by linarith)
    rw [← hy] at hlam heps hIH
    have hlam11 : ‖lam u‖ ≤ 11 * ℓ := by linarith
    have hnu : y ≤ ‖u‖ := by
      have := Complex.abs_im_le_norm u
      rw [abs_of_neg him0] at this
      linarith
    have hinvu : ‖1 / u‖ ≤ 1 / y := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hy0 hnu
    have hℓj : ℓ ^ j ≤ ℓ ^ (j + 1) := pow_le_pow_right₀ hl1 (by omega)
    have hℓj1 : ℓ ^ (j - 1) ≤ ℓ ^ (j + 1) := pow_le_pow_right₀ hl1 (by omega)
    have h11 : (11 : ℝ) ^ (j - 1) ≤ 11 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    have hℓ0 : 0 ≤ ℓ := by linarith
    have hPj : ‖P j u‖ ≤ (11 ^ j + C') * ℓ ^ j := by
      have h1 : ‖lam u ^ j‖ ≤ 11 ^ j * ℓ ^ j := by
        rw [norm_pow, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hlam11 j
      have h2 : C' * ℓ ^ j / y ≤ C' * ℓ ^ j := by
        rw [div_le_iff₀ hy0]
        have : 0 ≤ C' * ℓ ^ j := by positivity
        nlinarith
      calc ‖P j u‖ = ‖lam u ^ j + (P j u - lam u ^ j)‖ := by ring_nf
        _ ≤ ‖lam u ^ j‖ + ‖P j u - lam u ^ j‖ := norm_add_le _ _
        _ ≤ 11 ^ j * ℓ ^ j + C' * ℓ ^ j := add_le_add h1 (hIH.trans h2)
        _ = (11 ^ j + C') * ℓ ^ j := by ring
    have e : P (j + 1) u - lam u ^ (j + 1) =
        (P (j + 1) u - ell u * P j u - j * lam u ^ (j - 1) * (1 / u)) +
        j * lam u ^ (j - 1) * (1 / u) + lam u * (P j u - lam u ^ j) + (ell u - lam u) * P j u := by
      ring
    rw [e]
    have b1 : ‖P (j + 1) u - ell u * P j u - j * lam u ^ (j - 1) * (1 / u)‖ ≤
        C' * 2 ^ j * 2 / δ * (ℓ ^ (j + 1) / y) := by
      refine hcau.trans ?_
      rw [mul_pow]
      have : C' * (2 ^ j * ℓ ^ j) * (2 / y) / δ = C' * 2 ^ j * 2 / δ * (ℓ ^ j / y) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right hℓj hy0.le
    have b2 : ‖(j : ℂ) * lam u ^ (j - 1) * (1 / u)‖ ≤ j * 11 ^ j * (ℓ ^ (j + 1) / y) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hp : ‖lam u‖ ^ (j - 1) ≤ 11 ^ j * ℓ ^ (j + 1) := by
        calc ‖lam u‖ ^ (j - 1) ≤ (11 * ℓ) ^ (j - 1) := pow_le_pow_left₀ (norm_nonneg _) hlam11 _
          _ = 11 ^ (j - 1) * ℓ ^ (j - 1) := mul_pow _ _ _
          _ ≤ 11 ^ j * ℓ ^ (j + 1) := mul_le_mul h11 hℓj1 (by positivity) (by positivity)
      calc (j : ℝ) * ‖lam u‖ ^ (j - 1) * ‖1 / u‖ ≤ j * (11 ^ j * ℓ ^ (j + 1)) * (1 / y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg j)) hinvu (norm_nonneg _)
              (by positivity)
        _ = j * 11 ^ j * (ℓ ^ (j + 1) / y) := by ring
    have b3 : ‖lam u * (P j u - lam u ^ j)‖ ≤ 11 * C' * (ℓ ^ (j + 1) / y) := by
      rw [norm_mul]
      calc ‖lam u‖ * ‖P j u - lam u ^ j‖ ≤ (11 * ℓ) * (C' * ℓ ^ j / y) :=
            mul_le_mul hlam11 hIH (norm_nonneg _) (by positivity)
        _ = 11 * C' * (ℓ * ℓ ^ j / y) := by ring
        _ = 11 * C' * (ℓ ^ (j + 1) / y) := by rw [← pow_succ']
    have b4 : ‖(ell u - lam u) * P j u‖ ≤ 5 * (11 ^ j + C') * (ℓ ^ (j + 1) / y) := by
      rw [norm_mul]
      calc ‖ell u - lam u‖ * ‖P j u‖ ≤ (5 / y) * ((11 ^ j + C') * ℓ ^ j) :=
            mul_le_mul heps hPj (norm_nonneg _) (by positivity)
        _ = 5 * (11 ^ j + C') * (ℓ ^ j / y) := by ring
        _ ≤ 5 * (11 ^ j + C') * (ℓ ^ (j + 1) / y) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right hℓj hy0.le
    calc ‖(P (j + 1) u - ell u * P j u - j * lam u ^ (j - 1) * (1 / u)) +
          j * lam u ^ (j - 1) * (1 / u) + lam u * (P j u - lam u ^ j) +
          (ell u - lam u) * P j u‖ ≤
        ‖P (j + 1) u - ell u * P j u - j * lam u ^ (j - 1) * (1 / u)‖ +
          ‖(j : ℂ) * lam u ^ (j - 1) * (1 / u)‖ + ‖lam u * (P j u - lam u ^ j)‖ +
          ‖(ell u - lam u) * P j u‖ := norm_add₄_le
      _ ≤ C' * 2 ^ j * 2 / δ * (ℓ ^ (j + 1) / y) + j * 11 ^ j * (ℓ ^ (j + 1) / y) +
          11 * C' * (ℓ ^ (j + 1) / y) + 5 * (11 ^ j + C') * (ℓ ^ (j + 1) / y) := by
          gcongr
      _ = K * ℓ ^ (j + 1) / y := by rw [hK]; ring

theorem w_re (t : ℝ) : (5 / 4 - t * I : ℂ).re = 5 / 4 := by simp

theorem w_im (t : ℝ) : (5 / 4 - t * I : ℂ).im = -t := by simp

theorem P_contAt (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun t : ℝ => P j (5 / 4 - t * I)) t := by
  have h := (P_hasDerivAt j (u := 5 / 4 - t * I) (by rw [w_re]; norm_num)
    (by rw [w_im]; linarith)).continuousAt
  exact h.comp (f := fun t : ℝ => (5 / 4 - t * I : ℂ)) (by fun_prop)

theorem solution_core : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.H3 := by
  intro j
  obtain ⟨C, T0, hT0, hC0, hC⟩ := claim j 0 le_rfl (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => P j (5 / 4 - t * I) -
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ j) (Set.Icc 2 T0) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    have hlog : ContinuousAt (fun t : ℝ => (Real.log (t / (2 * Real.pi)) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log (by positivity)).comp (f := fun t : ℝ => t / (2 * Real.pi))
          (by fun_prop))
    exact (P_contAt j ht0).sub (hlog.pow j)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max (C + 3 * j * 11 ^ j) (|B| * T0), fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hre : 0 < (5 / 4 - t * I : ℂ).re := by rw [w_re]; norm_num
  have him : (5 / 4 - t * I : ℂ).im ≠ 0 := by rw [w_im]; linarith
  have hG0 := G_ne hre him
  show ‖iteratedDeriv j G (5 / 4 - t * I) - G (5 / 4 - t * I) *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤
    max (C + 3 * j * 11 ^ j) (|B| * T0) * ‖G (5 / 4 - t * I)‖ * (1 + Real.log t) ^ j / t
  have e : ∀ w : ℂ, G w ≠ 0 → iteratedDeriv j G w - G w *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ j =
      G w * (P j w - (Real.log (t / (2 * Real.pi)) : ℂ) ^ j) := by
    intro w hw
    unfold P
    field_simp
  rw [e _ hG0, norm_mul]
  have hl0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hl1 : 1 ≤ (1 + Real.log t) ^ j := one_le_pow₀ (by linarith)
  suffices hs : ‖P j (5 / 4 - t * I) - (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤
      max (C + 3 * j * 11 ^ j) (|B| * T0) * (1 + Real.log t) ^ j / t by
    calc ‖G (5 / 4 - t * I)‖ * ‖P j (5 / 4 - t * I) - (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤
        ‖G (5 / 4 - t * I)‖ * (max (C + 3 * j * 11 ^ j) (|B| * T0) * (1 + Real.log t) ^ j / t) :=
          mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ = max (C + 3 * j * 11 ^ j) (|B| * T0) * ‖G (5 / 4 - t * I)‖ * (1 + Real.log t) ^ j / t := by
          ring
  rcases le_or_gt t T0 with htT | htT
  · have hb := hB t ⟨ht, htT⟩
    have hT0t : 1 ≤ T0 / t := by rw [le_div_iff₀ ht0]; linarith
    calc ‖P j (5 / 4 - t * I) - (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤ |B| :=
          hb.trans (le_abs_self B)
      _ = |B| * 1 * 1 := by ring
      _ ≤ |B| * (T0 / t) * (1 + Real.log t) ^ j :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT0t (abs_nonneg B)) hl1 zero_le_one
            (by positivity)
      _ = |B| * T0 * (1 + Real.log t) ^ j / t := by ring
      _ ≤ max (C + 3 * j * 11 ^ j) (|B| * T0) * (1 + Real.log t) ^ j / t := by
          gcongr
          exact le_max_right _ _
  · have hu := hC (5 / 4 - t * I) (by rw [w_re]; norm_num) (by rw [w_im]; linarith)
    rw [w_im, neg_neg] at hu
    have hlam := lam_bound (u := 5 / 4 - t * I) (by rw [w_re]; norm_num) (by rw [w_re]; norm_num)
      (by rw [w_im]; linarith)
    rw [w_im, neg_neg] at hlam
    have hL := OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.log_ratio_le ht
    have hM : 0 ≤ 11 * (1 + Real.log t) := by linarith
    have hpow := norm_pow_sub_pow_le (lam (5 / 4 - t * I)) (Real.log (t / (2 * Real.pi)) : ℂ) hM
      (by linarith) (by linarith) j
    have hvs := lam_vs_L ht
    have hpow2 : ‖lam (5 / 4 - t * I) ^ j - (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤
        3 * j * 11 ^ j * (1 + Real.log t) ^ j / t := by
      refine hpow.trans ?_
      have h1 : (11 * (1 + Real.log t)) ^ (j - 1) ≤ 11 ^ j * (1 + Real.log t) ^ j := by
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by positivity)
      calc (j : ℝ) * (11 * (1 + Real.log t)) ^ (j - 1) *
            ‖lam (5 / 4 - t * I) - (Real.log (t / (2 * Real.pi)) : ℂ)‖ ≤
          j * (11 ^ j * (1 + Real.log t) ^ j) * (3 / t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j)) hvs (norm_nonneg _)
              (by positivity)
        _ = 3 * j * 11 ^ j * (1 + Real.log t) ^ j / t := by ring
    have hlogj : Real.log t ^ j ≤ (1 + Real.log t) ^ j := pow_le_pow_left₀ hl0 (by linarith) j
    calc ‖P j (5 / 4 - t * I) - (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤
        ‖P j (5 / 4 - t * I) - lam (5 / 4 - t * I) ^ j‖ +
          ‖lam (5 / 4 - t * I) ^ j - (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * Real.log t ^ j / t + 3 * j * 11 ^ j * (1 + Real.log t) ^ j / t := add_le_add hu hpow2
      _ ≤ C * (1 + Real.log t) ^ j / t + 3 * j * 11 ^ j * (1 + Real.log t) ^ j / t := by
          gcongr
      _ = (C + 3 * j * 11 ^ j) * (1 + Real.log t) ^ j / t := by ring
      _ ≤ max (C + 3 * j * 11 ^ j) (|B| * T0) * (1 + Real.log t) ^ j / t := by
          gcongr
          exact le_max_left _ _

end OMA.P_arxiv_2509_07792_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.H3 :=
  OMA.P_arxiv_2509_07792_R1_H2_R1_H4_R1_H3.solution_core
