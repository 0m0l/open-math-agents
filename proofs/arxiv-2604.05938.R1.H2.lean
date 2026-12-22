import OMAReductions.R_arxiv_2604_05938_R1
import Mathlib

namespace OMA.P_arxiv_2604_05938_R1_H2

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators

noncomputable section

/-! ### Part 1: Frequency multipliers, dyadic tent partition, and L¹ sine kernel bounds -/

private def freq (β : ℝ) (n : ℤ) : ℝ := |2 * Real.pi * (n : ℝ)| ^ β

private def sinMult (β t : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then t else Real.sin (t * freq β n) / freq β n

private def expMode (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)

private lemma freq_neg (β : ℝ) (n : ℤ) : freq β (-n) = freq β n := by
  simp [freq, abs_neg]

private lemma freq_pos {β : ℝ} {n : ℤ} (hn : n ≠ 0) : 0 < freq β n := by
  refine Real.rpow_pos_of_pos ?_ β
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  exact abs_pos.mpr (mul_ne_zero hpi.ne' hn')

private lemma natAbs_cast_eq_abs (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.natAbs)]
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.natAbs)]

private lemma freq_ge_one {β : ℝ} (hβ : 0 < β) {n : ℤ} (hn : n ≠ 0) : 1 ≤ freq β n := by
  refine Real.one_le_rpow ?_ hβ.le
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℕ) ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    have hcast : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast this
    rwa [natAbs_cast_eq_abs] at hcast
  have hpi : (2 : ℝ) * Real.pi ≥ 1 := by linarith [Real.pi_gt_three]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  nlinarith

private lemma sinMult_neg (β t : ℝ) (n : ℤ) : sinMult β t (-n) = sinMult β t n := by
  by_cases hn : n = 0
  · subst hn; simp [sinMult]
  · simp [sinMult, hn, freq_neg]

private lemma abs_sinMult_le {β : ℝ} {t : ℝ} {n : ℤ} (hn : n ≠ 0) :
    |sinMult β t n| ≤ (freq β n)⁻¹ := by
  rw [sinMult, if_neg hn, abs_div, abs_of_pos (freq_pos hn), div_eq_mul_inv]
  calc |Real.sin (t * freq β n)| * (freq β n)⁻¹
      ≤ 1 * (freq β n)⁻¹ := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (inv_nonneg.mpr (freq_pos hn).le)
    _ = (freq β n)⁻¹ := one_mul _

private lemma abs_sinMult_le_abs_t {β : ℝ} (t : ℝ) (n : ℤ) :
    |sinMult β t n| ≤ |t| := by
  by_cases hn : n = 0
  · subst hn; simp [sinMult]
  · rw [sinMult, if_neg hn, abs_div, abs_of_pos (freq_pos hn)]
    have hsin : |Real.sin (t * freq β n)| ≤ |t * freq β n| := Real.abs_sin_le_abs
    rw [abs_mul, abs_of_pos (freq_pos hn)] at hsin
    exact (div_le_iff₀ (freq_pos hn)).mpr hsin

private lemma expMode_zero (x : ℝ) : expMode 0 x = 1 := by
  simp [expMode]

private lemma expMode_add (m n : ℤ) (x : ℝ) : expMode (m + n) x = expMode m x * expMode n x := by
  simp only [expMode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma expMode_neg (n : ℤ) (x : ℝ) : expMode (-n) x = star (expMode n x) := by
  simp only [expMode, Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma expMode_norm (n : ℤ) (x : ℝ) : ‖expMode n x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma expMode_periodic (n : ℤ) : Function.Periodic (expMode n) 1 := by
  intro x
  simp only [expMode]
  have h : ((2 * Real.pi * (n : ℝ) * (x + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I + (n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma expMode_add_x (n : ℤ) (x y : ℝ) :
    expMode n (x + y) = expMode n x * expMode n y := by
  simp only [expMode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma expMode_sub_x (n : ℤ) (x y : ℝ) :
    expMode n (x - y) = expMode n x * expMode (-n) y := by
  simp only [expMode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma continuous_expMode (n : ℤ) : Continuous (expMode n) := by
  unfold expMode
  fun_prop

private lemma integral_expMode_Icc (a : ℝ) (k : ℤ) :
    ∫ x in a..(a + 1), expMode k x = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [expMode_zero]
  · rw [if_neg hk]
    set c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      have h1 : (2 * Real.pi * (k : ℝ) : ℝ) ≠ 0 := by
        exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h1) Complex.I_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
        HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)) / c) (expMode k x) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      have heq : Complex.exp (c * (x : ℂ)) * (c * 1) / c = expMode k x := by
        rw [mul_one, mul_div_cancel_right₀ _ hc]
        simp only [expMode, c]
        congr 1; push_cast; ring
      rwa [heq] at h2
    have hcont : ContinuousOn (expMode k) (Set.uIcc a (a + 1)) := (continuous_expMode k).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    have hper : Complex.exp (c * ((a + 1 : ℝ) : ℂ)) = Complex.exp (c * (a : ℂ)) := by
      have h : c * ((a + 1 : ℝ) : ℂ) = c * (a : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) := by
        simp [c]; ring
      rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

private lemma integral_expMode_zero_one (k : ℤ) :
    ∫ x in (0 : ℝ)..1, expMode k x = if k = 0 then 1 else 0 := by
  simpa using integral_expMode_Icc 0 k

private lemma integral_expMode_half (k : ℤ) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), expMode k x = if k = 0 then 1 else 0 := by
  have h := integral_expMode_Icc (-(1 / 2)) k
  have h1 : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by ring
  rwa [h1] at h

/-- Finite Parseval identity on `[-1/2, 1/2]` for trigonometric polynomials. -/
private lemma finite_parseval_half (S : Finset ℤ) (c : ℤ → ℂ) :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖∑ n ∈ S, c n * expMode n x‖ ^ 2) =
      ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hnorm : ∀ x : ℝ, (‖∑ n ∈ S, c n * expMode n x‖ ^ 2 : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, (c n * star (c m)) * expMode (n - m) x := by
    intro x
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : starRingEnd ℂ (∑ m ∈ S, c m * expMode m x) =
        ∑ m ∈ S, star (c m) * expMode (-m) x := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, ← Complex.star_def, expMode_neg]
    rw [hconj, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [sub_eq_add_neg, expMode_add]
    ring
  have hC : ((∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖∑ n ∈ S, c n * expMode n x‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ S, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hcongr : (fun x => ((‖∑ n ∈ S, c n * expMode n x‖ ^ 2 : ℝ) : ℂ)) =
        fun x => ∑ n ∈ S, ∑ m ∈ S, (c n * star (c m)) * expMode (n - m) x := by
      ext x; exact_mod_cast hnorm x
    rw [hcongr]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ n ∈ S,
          (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ∑ m ∈ S, c n * star (c m) * expMode (n - m) x) =
            ∑ m ∈ S, (c n * star (c m)) * (if n - m = 0 then (1 : ℂ) else 0) := by
        intro n _
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [intervalIntegral.integral_const_mul, integral_expMode_half]
        · intro m _
          exact (continuous_const.mul (continuous_expMode (n - m))).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner]
      push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.sum_eq_single n]
      · simp [sub_self, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro m _ hmn
        have : n - m ≠ 0 := sub_ne_zero.mpr hmn.symm
        simp [this]
      · intro h; exact absurd hn h
    · intro n _
      exact (continuous_finsetSum S fun m _ =>
        continuous_const.mul (continuous_expMode (n - m))).intervalIntegrable _ _
  exact Complex.ofReal_injective hC

/-- Lower bound `4 * |x| ≤ ‖expMode 1 x - 1‖` on `[-1/2, 1/2]`. -/
private lemma four_mul_abs_le_norm_expMode_sub_one {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖expMode 1 x - 1‖ := by
  have hnorm : ‖expMode 1 x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
    have h1 : expMode 1 x - 1 =
        Complex.exp ((Real.pi * x : ℝ) * Complex.I) *
          (Complex.exp ((Real.pi * x : ℝ) * Complex.I) -
            Complex.exp ((-(Real.pi * x) : ℝ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have ha : ((Real.pi * x : ℝ) : ℂ) * Complex.I + ((Real.pi * x : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (1 : ℤ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hb : ((Real.pi * x : ℝ) : ℂ) * Complex.I + ((-(Real.pi * x) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [ha, hb, Complex.exp_zero]; rfl
    have h2 : Complex.exp ((Real.pi * x : ℝ) * Complex.I) -
        Complex.exp ((-(Real.pi * x) : ℝ) * Complex.I) =
        2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have ha : ((Real.pi * x : ℝ) : ℂ) * Complex.I = (Real.pi * x : ℂ) * Complex.I := by push_cast; rfl
      have hb : ((-(Real.pi * x) : ℝ) : ℂ) * Complex.I = -((Real.pi * x : ℂ) * Complex.I) := by
        push_cast; ring
      have hc : -((Real.pi * x : ℝ) : ℂ) * Complex.I = -((Real.pi * x : ℂ) * Complex.I) := by
        push_cast; ring
      rw [ha, hb, hc]
      have hdiv : (2 : ℂ) * Complex.I *
          ((Complex.exp (-((Real.pi * x : ℂ) * Complex.I)) -
            Complex.exp ((Real.pi * x : ℂ) * Complex.I)) * Complex.I / 2) =
          Complex.I * Complex.I *
            (Complex.exp (-((Real.pi * x : ℂ) * Complex.I)) -
              Complex.exp ((Real.pi * x : ℂ) * Complex.I)) := by ring
      rw [hdiv, Complex.I_mul_I]
      ring
    rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_ofNat]
  rw [hnorm]
  have hpi : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
    have hx_le := abs_le.mp hx
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, hx_le.2])
    · have hnn : 0 ≤ Real.sin (-(Real.pi * x)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hx_le.1])
      have hnp : Real.sin (Real.pi * x) ≤ 0 := by rw [Real.sin_neg] at hnn; linarith
      rw [abs_of_nonpos hnp, abs_of_nonpos hx0, mul_neg, Real.sin_neg]
  rw [hpi]
  have hsin_lb : 2 * |x| ≤ Real.sin (Real.pi * |x|) := by
    have h0 : 0 ≤ Real.pi * |x| := by positivity
    have h1 : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have := Real.mul_le_sin h0 h1
    calc 2 * |x| = 2 / Real.pi * (Real.pi * |x|) := by field_simp [Real.pi_ne_zero]
      _ ≤ Real.sin (Real.pi * |x|) := this
  linarith

/-- Elementary Cauchy-Schwarz for interval integrals of continuous real functions. -/
private lemma intervalIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.uIcc a b)) (hg : ContinuousOn g (Set.uIcc a b)) :
    (∫ x in a..b, f x * g x) ≤
      Real.sqrt (∫ x in a..b, f x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) := by
  set A := ∫ x in a..b, f x ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, g x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ x in a..b, (t * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 := by
      ext x; ring
    rw [hexp, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    · linarith
    · exact ((hf.pow 2).const_mul _).intervalIntegrable
    · exact ((hf.mul hg).const_mul _).intervalIntegrable
    · exact (((hf.pow 2).const_mul _).sub ((hf.mul hg).const_mul _)).intervalIntegrable
    · exact (hg.pow 2).intervalIntegrable
  have hdisc : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · by_contra hgt
      push Not at hgt
      rw [← hA0, zero_mul] at hgt
      have hBne : B ≠ 0 := by intro h; rw [h] at hgt; norm_num at hgt
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, zero_mul, zero_sub] at hq
      have : 2 * B * ((C + 1) / (2 * B)) = C + 1 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hBne)
      linarith
    · have hq := hquad (B / A)
      have : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [this, div_nonneg_iff] at hq
      rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  calc B ≤ |B| := le_abs_self B
    _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- Carlson L¹ bound on `[0, 1]` from L² norms of `g` and `(e^{2πix} - 1) g`. -/
private lemma carlson_L1_bound {g : ℝ → ℂ} (hg : Continuous g) (hper : Function.Periodic g 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (∫ x in (0 : ℝ)..1, ‖g x‖) ≤
      Real.sqrt (2 * δ) * Real.sqrt (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖g x‖ ^ 2) +
      (1 / Real.sqrt (8 * δ)) *
        Real.sqrt (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖(expMode 1 x - 1) * g x‖ ^ 2) := by
  have hshift : ∫ x in (0 : ℝ)..1, ‖g x‖ = ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖g x‖ := by
    have hp : Function.Periodic (fun x => ‖g x‖) 1 := fun x => by simp [hper x]
    have := hp.intervalIntegral_add_eq (-(1 / 2)) 0
    have h1 : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by ring
    have h2 : (0 : ℝ) + 1 = 1 := by ring
    rw [h1, h2] at this
    exact this.symm
  rw [hshift]
  have hcont_norm : Continuous (fun x => ‖g x‖) := hg.norm
  have hcont_sq : Continuous (fun x => ‖g x‖ ^ 2) := hcont_norm.pow 2
  have hcont_diff_sq : Continuous (fun x => ‖(expMode 1 x - 1) * g x‖ ^ 2) :=
    (((continuous_expMode 1).sub continuous_const).mul hg).norm.pow 2
  have hsplit1 : (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖g x‖) =
      (∫ x in (-(1 / 2) : ℝ)..(-δ), ‖g x‖) +
      (∫ x in (-δ)..δ, ‖g x‖) +
      (∫ x in δ..(1 / 2), ‖g x‖) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hcont_norm.intervalIntegrable _ _) (hcont_norm.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_norm.intervalIntegrable _ _) (hcont_norm.intervalIntegrable _ _)]
  rw [hsplit1]
  -- Middle piece `[-δ, δ]` via Cauchy-Schwarz
  have hmid : (∫ x in (-δ)..δ, ‖g x‖) ≤
      Real.sqrt (2 * δ) * Real.sqrt (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖g x‖ ^ 2) := by
    have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt (by linarith : -δ ≤ δ)
      (continuousOn_const (c := (1 : ℝ))) hcont_norm.continuousOn
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
    have hlen : δ - -δ = 2 * δ := by ring
    rw [hlen] at hcs
    have hsub : ∫ x in (-δ)..δ, ‖g x‖ ^ 2 ≤ ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖g x‖ ^ 2 := by
      have ha : (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖g x‖ ^ 2) =
          (∫ x in (-(1 / 2) : ℝ)..(-δ), ‖g x‖ ^ 2) +
          (∫ x in (-δ)..δ, ‖g x‖ ^ 2) +
          (∫ x in δ..(1 / 2), ‖g x‖ ^ 2) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hcont_sq.intervalIntegrable _ _) (hcont_sq.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hcont_sq.intervalIntegrable _ _) (hcont_sq.intervalIntegrable _ _)]
      have hnn1 : 0 ≤ ∫ x in (-(1 / 2) : ℝ)..(-δ), ‖g x‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
      have hnn2 : 0 ≤ ∫ x in δ..(1 / 2), ‖g x‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
      linarith
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) (Real.sqrt_nonneg _))
  -- Helper for tail intervals `[a, b]` inside `[-1/2, 1/2]` away from `0`
  have htail : ∀ {a b : ℝ}, -(1 / 2) ≤ a → a ≤ b → b ≤ 1 / 2 →
      (∀ x ∈ Set.Icc a b, δ ≤ |x|) →
      (∫ x in a..b, ‖g x‖) ≤
        Real.sqrt (∫ x in a..b, (1 / (4 * |x|)) ^ 2) *
          Real.sqrt (∫ x in a..b, ‖(expMode 1 x - 1) * g x‖ ^ 2) := by
    intro a b ha hab hb haway
    have hcont_inv : ContinuousOn (fun x : ℝ => 1 / (4 * |x|)) (Set.uIcc a b) := by
      refine continuousOn_const.div (continuousOn_const.mul continuous_abs.continuousOn) ?_
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have : 0 < |x| := lt_of_lt_of_le hδ0 (haway x hx)
      positivity
    have hpt : ∀ x ∈ Set.Icc a b, ‖g x‖ ≤ (1 / (4 * |x|)) * ‖(expMode 1 x - 1) * g x‖ := by
      intro x hx
      have hx_le : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hpos : 0 < 4 * |x| := by linarith [haway x hx]
      rw [norm_mul, one_div, inv_mul_eq_div, le_div_iff₀' hpos]
      exact mul_le_mul_of_nonneg_right (four_mul_abs_le_norm_expMode_sub_one hx_le) (norm_nonneg _)
    have hcont_g : ContinuousOn (fun x : ℝ => ‖(expMode 1 x - 1) * g x‖) (Set.uIcc a b) :=
      (((continuous_expMode 1).sub (continuous_const (y := (1 : ℂ)))).mul hg).norm.continuousOn
    have hle1 : (∫ x in a..b, ‖g x‖) ≤
        ∫ x in a..b, (1 / (4 * |x|)) * ‖(expMode 1 x - 1) * g x‖ := by
      refine intervalIntegral.integral_mono_on hab (hcont_norm.intervalIntegrable _ _)
        ((hcont_inv.mul hcont_g).intervalIntegrable) hpt
    have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt hab hcont_inv hcont_g
    exact hle1.trans hcs
  -- Evaluate `∫_δ^{1/2} (1/(4|x|))^2 dx ≤ 1/(16 δ)` and same on `[-1/2, -δ]`
  have hint_pos : (∫ x in δ..(1 / 2), (1 / (4 * |x|)) ^ 2) ≤ 1 / (16 * δ) := by
    have hcongr : Set.EqOn (fun x : ℝ => (1 / (4 * |x|)) ^ 2) (fun x : ℝ => (1 / 16) * (x ^ 2)⁻¹)
        (Set.uIcc δ (1 / 2)) := by
      intro x hx
      dsimp only
      rw [Set.uIcc_of_le hδ1] at hx
      rw [abs_of_pos (lt_of_lt_of_le hδ0 hx.1)]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hderiv : ∀ x ∈ Set.uIcc δ (1 / 2),
        HasDerivAt (fun y : ℝ => (-1 : ℝ) * y⁻¹) ((x ^ 2)⁻¹) x := by
      intro x hx
      rw [Set.uIcc_of_le hδ1] at hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le hδ0 hx.1).ne'
      have h1 := (hasDerivAt_inv hx0).const_mul (-1 : ℝ)
      have hmul : (-1 : ℝ) * -(x ^ 2)⁻¹ = (x ^ 2)⁻¹ := by ring
      rwa [hmul] at h1
    have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.uIcc δ (1 / 2)) := by
      refine (continuous_pow 2).continuousOn.inv₀ fun x hx => ?_
      rw [Set.uIcc_of_le hδ1] at hx
      exact pow_ne_zero 2 (lt_of_lt_of_le hδ0 hx.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have : (-1 : ℝ) * (1 / 2 : ℝ)⁻¹ - (-1 : ℝ) * δ⁻¹ = δ⁻¹ - 2 := by ring
    rw [this]
    have h16 : (1 / 16 : ℝ) * (δ⁻¹ - 2) ≤ (1 / 16) * δ⁻¹ := by nlinarith
    linarith [show (1 / 16 : ℝ) * δ⁻¹ = 1 / (16 * δ) by ring]
  have hint_neg : (∫ x in (-(1 / 2) : ℝ)..(-δ), (1 / (4 * |x|)) ^ 2) ≤ 1 / (16 * δ) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun x : ℝ => (1 / (4 * |x|)) ^ 2)
      (a := -(1 / 2)) (b := -δ)
    simp only [abs_neg, neg_neg] at hcomp
    rw [hcomp]
    exact hint_pos
  -- Combine left and right tails using `√A √B + √A √C ≤ √(2A) √(B + C)`
  set I1 := ∫ x in (-(1 / 2) : ℝ)..(-δ), ‖(expMode 1 x - 1) * g x‖ ^ 2
  set I2 := ∫ x in δ..(1 / 2), ‖(expMode 1 x - 1) * g x‖ ^ 2
  set Itot := ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖(expMode 1 x - 1) * g x‖ ^ 2
  have hI1 : 0 ≤ I1 := intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have hI2 : 0 ≤ I2 := intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have hI12 : I1 + I2 ≤ Itot := by
    have hsp : Itot = I1 + (∫ x in (-δ)..δ, ‖(expMode 1 x - 1) * g x‖ ^ 2) + I2 := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont_diff_sq.intervalIntegrable _ _) (hcont_diff_sq.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hcont_diff_sq.intervalIntegrable _ _) (hcont_diff_sq.intervalIntegrable _ _)]
    have hnn : 0 ≤ ∫ x in (-δ)..δ, ‖(expMode 1 x - 1) * g x‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
    linarith
  have hleft : (∫ x in (-(1 / 2) : ℝ)..(-δ), ‖g x‖) ≤ Real.sqrt (1 / (16 * δ)) * Real.sqrt I1 := by
    refine (htail le_rfl (by linarith) (by linarith) fun x hx => ?_).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hint_neg) (Real.sqrt_nonneg _))
    rw [abs_of_nonpos (by linarith [hx.2])]
    linarith [hx.2]
  have hright : (∫ x in δ..(1 / 2), ‖g x‖) ≤ Real.sqrt (1 / (16 * δ)) * Real.sqrt I2 := by
    refine (htail (by linarith) hδ1 le_rfl fun x hx => ?_).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hint_pos) (Real.sqrt_nonneg _))
    rw [abs_of_nonneg (by linarith [hx.1])]
    exact hx.1
  have hsum_sqrt : Real.sqrt I1 + Real.sqrt I2 ≤ Real.sqrt (2 * Itot) := by
    have hsq : (Real.sqrt I1 + Real.sqrt I2) ^ 2 ≤ 2 * Itot := by
      have h1 : (Real.sqrt I1 - Real.sqrt I2) ^ 2 ≥ 0 := sq_nonneg _
      have h2 : (Real.sqrt I1) ^ 2 = I1 := Real.sq_sqrt hI1
      have h3 : (Real.sqrt I2) ^ 2 = I2 := Real.sq_sqrt hI2
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have htails : (∫ x in (-(1 / 2) : ℝ)..(-δ), ‖g x‖) + (∫ x in δ..(1 / 2), ‖g x‖) ≤
      (1 / Real.sqrt (8 * δ)) * Real.sqrt Itot := by
    calc (∫ x in (-(1 / 2) : ℝ)..(-δ), ‖g x‖) + (∫ x in δ..(1 / 2), ‖g x‖)
        ≤ Real.sqrt (1 / (16 * δ)) * (Real.sqrt I1 + Real.sqrt I2) := by linarith
      _ ≤ Real.sqrt (1 / (16 * δ)) * Real.sqrt (2 * Itot) :=
          mul_le_mul_of_nonneg_left hsum_sqrt (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 / (16 * δ) * 2) * Real.sqrt Itot := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc,
            ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / (16 * δ))]
      _ = (1 / Real.sqrt (8 * δ)) * Real.sqrt Itot := by
          have : (1 / (16 * δ) * 2 : ℝ) = (8 * δ)⁻¹ := by field_simp; ring
          rw [this, Real.sqrt_inv, one_div]
  linarith

/-- Piecewise-linear dyadic tent partition of unity on `ℕ`. -/
private def tentNat : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | 1, m => if m = 1 then 1 else 0
  | j + 2, m =>
      if (2 : ℕ) ^ j ≤ m ∧ m ≤ 2 ^ (j + 1) then
        ((m : ℝ) - (2 : ℝ) ^ j) / (2 : ℝ) ^ j
      else if 2 ^ (j + 1) < m ∧ m ≤ 2 ^ (j + 2) then
        ((2 : ℝ) ^ (j + 2) - (m : ℝ)) / (2 : ℝ) ^ (j + 1)
      else 0

private def tent (j : ℕ) (n : ℤ) : ℝ := tentNat j n.natAbs

private lemma tent_neg (j : ℕ) (n : ℤ) : tent j (-n) = tent j n := by
  simp [tent]

private lemma tentNat_nonneg (j m : ℕ) : 0 ≤ tentNat j m := by
  match j with
  | 0 => simp only [tentNat]; split_ifs <;> norm_num
  | 1 => simp only [tentNat]; split_ifs <;> norm_num
  | j + 2 =>
      simp only [tentNat]
      split_ifs with h1 h2
      · have : (2 : ℝ) ^ j ≤ (m : ℝ) := by exact_mod_cast h1.1
        exact div_nonneg (by linarith) (by positivity)
      · have : (m : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by exact_mod_cast h2.2
        exact div_nonneg (by linarith) (by positivity)
      · exact le_rfl

private lemma tentNat_le_one (j m : ℕ) : tentNat j m ≤ 1 := by
  match j with
  | 0 => simp only [tentNat]; split_ifs <;> norm_num
  | 1 => simp only [tentNat]; split_ifs <;> norm_num
  | j + 2 =>
      simp only [tentNat]
      split_ifs with h1 h2
      · have hhi : (m : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast h1.2
        rw [div_le_one (by positivity)]
        have : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
        linarith
      · have hlo : (2 : ℝ) ^ (j + 1) ≤ (m : ℝ) := by exact_mod_cast h2.1.le
        rw [div_le_one (by positivity)]
        have : (2 : ℝ) ^ (j + 2) = 2 * (2 : ℝ) ^ (j + 1) := by ring
        linarith
      · norm_num

private lemma tentNat_eq_zero_of_lt {j m : ℕ} (hm : m ≤ 2 ^ j) : tentNat (j + 2) m = 0 := by
  simp only [tentNat]
  split_ifs with h1 h2
  · have : m = 2 ^ j := le_antisymm hm h1.1
    subst this; simp
  · omega
  · rfl

private lemma tentNat_eq_zero_of_ge {j m : ℕ} (hm : 2 ^ (j + 2) ≤ m) : tentNat (j + 2) m = 0 := by
  simp only [tentNat]
  split_ifs with h1 h2
  · have : 2 ^ (j + 1) < 2 ^ (j + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  · have : m = 2 ^ (j + 2) := le_antisymm h2.2 hm
    subst this; simp
  · rfl

private lemma tentNat_diff_le (j m : ℕ) :
    |tentNat (j + 2) (m + 1) - tentNat (j + 2) m| ≤ 1 / (2 : ℝ) ^ j := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hp1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
  have hp2 : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by ring
  by_cases h1 : m + 1 ≤ 2 ^ j
  · rw [tentNat_eq_zero_of_lt h1, tentNat_eq_zero_of_lt (by omega), sub_self, abs_zero]
    positivity
  · by_cases h2 : m + 1 ≤ 2 ^ (j + 1)
    · have hm1 : 2 ^ j ≤ m := by omega
      have hm2 : m ≤ 2 ^ (j + 1) := by omega
      have hval1 : tentNat (j + 2) (m + 1) = (((m + 1 : ℕ) : ℝ) - (2 : ℝ) ^ j) / (2 : ℝ) ^ j := by
        simp [tentNat, show 2 ^ j ≤ m + 1 by omega, h2]
      have hval2 : tentNat (j + 2) m = ((m : ℝ) - (2 : ℝ) ^ j) / (2 : ℝ) ^ j := by
        simp [tentNat, hm1, hm2]
      rw [hval1, hval2]
      push_cast
      have : ((m : ℝ) + 1 - (2 : ℝ) ^ j) / (2 : ℝ) ^ j - ((m : ℝ) - (2 : ℝ) ^ j) / (2 : ℝ) ^ j =
          1 / (2 : ℝ) ^ j := by ring
      rw [this, abs_of_pos (by positivity)]
    · by_cases h3 : m + 1 ≤ 2 ^ (j + 2)
      · have hval1 : tentNat (j + 2) (m + 1) =
            ((2 : ℝ) ^ (j + 2) - ((m + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (j + 1) := by
          simp [tentNat, show ¬ (m + 1 ≤ 2 ^ (j + 1)) from h2, show 2 ^ (j + 1) < m + 1 by omega, h3]
        by_cases hmid : m = 2 ^ (j + 1)
        · subst hmid
          have hval2 : tentNat (j + 2) (2 ^ (j + 1)) = 1 := by
            have hle : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            simp only [tentNat, hle, le_rfl, and_self, ↓reduceIte]
            push_cast
            rw [hp1]; field_simp; ring
          rw [hval1, hval2]
          push_cast
          rw [hp1, hp2]
          have : (4 * (2 : ℝ) ^ j - (2 * (2 : ℝ) ^ j + 1)) / (2 * (2 : ℝ) ^ j) - 1 =
              -(1 / (2 * (2 : ℝ) ^ j)) := by field_simp; ring
          rw [this, abs_neg, abs_of_pos (by positivity)]
          have : 1 / (2 * (2 : ℝ) ^ j) ≤ 1 / (2 : ℝ) ^ j :=
            one_div_le_one_div_of_le hp (by linarith)
          exact this
        · have hmgt : 2 ^ (j + 1) < m := by omega
          have hmle : m ≤ 2 ^ (j + 2) := by omega
          have hval2 : tentNat (j + 2) m = ((2 : ℝ) ^ (j + 2) - (m : ℝ)) / (2 : ℝ) ^ (j + 1) := by
            simp [tentNat, show ¬ (m ≤ 2 ^ (j + 1)) by omega, hmgt, hmle]
          rw [hval1, hval2]
          push_cast
          rw [hp1]
          have : ((2 : ℝ) ^ (j + 2) - ((m : ℝ) + 1)) / (2 * (2 : ℝ) ^ j) -
              ((2 : ℝ) ^ (j + 2) - (m : ℝ)) / (2 * (2 : ℝ) ^ j) = -(1 / (2 * (2 : ℝ) ^ j)) := by ring
          rw [this, abs_neg, abs_of_pos (by positivity)]
          exact one_div_le_one_div_of_le hp (by linarith)
      · rw [tentNat_eq_zero_of_ge (by omega), tentNat_eq_zero_of_ge (by omega), sub_self, abs_zero]
        positivity

private lemma tent_diff_le (j : ℕ) (n : ℤ) :
    |tent (j + 2) (n + 1) - tent (j + 2) n| ≤ 1 / (2 : ℝ) ^ j := by
  simp only [tent]
  by_cases hn : 0 ≤ n
  · have h1 : (n + 1).natAbs = n.natAbs + 1 := by omega
    rw [h1]; exact tentNat_diff_le j n.natAbs
  · have h1 : n.natAbs = (n + 1).natAbs + 1 := by omega
    rw [h1, abs_sub_comm]; exact tentNat_diff_le j (n + 1).natAbs

private lemma tentNat_eq_zero_of_gt_nat {j m : ℕ} (hj : m + 3 ≤ j) : tentNat j m = 0 := by
  match j with
  | 0 | 1 | 2 => omega
  | k + 2 =>
      apply tentNat_eq_zero_of_lt
      have : m < k + 1 := by omega
      have hpow : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      omega

private lemma sum_tentNat (m : ℕ) :
    ∑ j ∈ Finset.range (m + 3), tentNat j m = 1 := by
  rcases m with _ | _ | m'
  · simp [tentNat, Finset.sum_range_succ]
  · simp [tentNat, Finset.sum_range_succ]
  · set m := m' + 2
    have hm2 : 2 ≤ m := by omega
    set k := Nat.log 2 m
    have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hlo : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hhi : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hk_lt : k + 2 < m + 3 := by
      have : k < m := Nat.log_lt_self 2 (by omega)
      omega
    have hother : ∀ j ∈ Finset.range (m + 3), j ≠ k + 1 → j ≠ k + 2 → tentNat j m = 0 := by
      intro j _ hj1 hj2
      match j with
      | 0 => simp [tentNat, show m ≠ 0 by omega]
      | 1 => simp [tentNat, show m ≠ 1 by omega]
      | r + 2 =>
          rcases lt_or_gt_of_ne (show r ≠ k - 1 by omega) with hlt | hgt
          · apply tentNat_eq_zero_of_ge
            have : r + 2 ≤ k := by omega
            exact (Nat.pow_le_pow_right (by norm_num) this).trans hlo
          · have hr : k + 1 ≤ r := by omega
            apply tentNat_eq_zero_of_lt
            exact hhi.le.trans (Nat.pow_le_pow_right (by norm_num) hr)
    have hmem1 : k + 1 ∈ Finset.range (m + 3) := Finset.mem_range.mpr (by omega)
    have hmem2 : k + 2 ∈ Finset.range (m + 3) := Finset.mem_range.mpr hk_lt
    have hsum : ∑ j ∈ Finset.range (m + 3), tentNat j m = tentNat (k + 1) m + tentNat (k + 2) m := by
      rw [← Finset.sum_subset (s₁ := {k + 1, k + 2}) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)]
      · rw [Finset.sum_pair (by omega)]
      · intro x hx hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hother x hx hnot.1 hnot.2
    rw [hsum]
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk1
    rw [hk'] at hlo hhi ⊢
    have h1 : tentNat (k' + 1 + 1) m = ((2 : ℝ) ^ (k' + 2) - (m : ℝ)) / (2 : ℝ) ^ (k' + 1) := by
      by_cases heq : m = 2 ^ (k' + 1)
      · rw [heq]
        have hle : 2 ^ k' ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp only [tentNat, hle, le_rfl, and_self, ↓reduceIte]
        push_cast
        have h2a : (2 : ℝ) ^ (k' + 1) = 2 * (2 : ℝ) ^ k' := by ring
        have h2b : (2 : ℝ) ^ (k' + 2) = 4 * (2 : ℝ) ^ k' := by ring
        rw [h2a, h2b]; field_simp; ring
      · have hgt : 2 ^ (k' + 1) < m := lt_of_le_of_ne hlo (Ne.symm heq)
        simp [tentNat, show ¬ (m ≤ 2 ^ (k' + 1)) by omega, hgt, hhi.le]
    have h2 : tentNat (k' + 1 + 2) m = ((m : ℝ) - (2 : ℝ) ^ (k' + 1)) / (2 : ℝ) ^ (k' + 1) := by
      simp [tentNat, hlo, hhi.le]
    rw [h1, h2]
    have h2c : (2 : ℝ) ^ (k' + 2) = 2 * (2 : ℝ) ^ (k' + 1) := by ring
    have hp : (0 : ℝ) < (2 : ℝ) ^ (k' + 1) := by positivity
    rw [h2c]
    field_simp
    ring

private lemma hasSum_tent (n : ℤ) : HasSum (fun j => tent j n) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j => tentNat_nonneg j n.natAbs) 1).mpr ?_
  refine tendsto_atTop_of_eventually_const (i₀ := n.natAbs + 3) fun k hk => ?_
  rw [← sum_tentNat n.natAbs]
  refine (Finset.sum_subset (Finset.range_mono hk) fun j _ hnot => ?_).symm
  simp only [Finset.mem_range, not_lt] at hnot
  exact tentNat_eq_zero_of_gt_nat hnot

/-- Mean value bound on consecutive differences of `sinMult β t`. -/
private lemma abs_sinMult_diff_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (t : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    |sinMult β t ((m + 1 : ℕ) : ℤ) - sinMult β t (m : ℤ)| ≤ (|t| + 1) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let g : ℝ → ℝ := fun r => Real.sin (t * (2 * Real.pi * r) ^ β) / (2 * Real.pi * r) ^ β
  have hval : ∀ k : ℕ, 1 ≤ k → sinMult β t (k : ℤ) = g (k : ℝ) := by
    intro k hk
    have hk0 : (k : ℤ) ≠ 0 := by omega
    have hpos : (0 : ℝ) < 2 * Real.pi * (k : ℝ) := by positivity
    rw [sinMult, if_neg hk0]
    simp only [freq, g, Int.cast_natCast, abs_of_pos hpos]
  rw [hval (m + 1) (by omega), hval m hm, Nat.cast_add, Nat.cast_one]
  have hdiff : ∀ r ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt g
        ((Real.cos (t * (2 * Real.pi * r) ^ β) * (t * β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi)) *
            (2 * Real.pi * r) ^ β -
          Real.sin (t * (2 * Real.pi * r) ^ β) * (β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi))) /
          ((2 * Real.pi * r) ^ β) ^ 2) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hm_pos hr.1
    have h2r : 0 < 2 * Real.pi * r := by positivity
    have hlin : HasDerivAt (fun y => 2 * Real.pi * y) (2 * Real.pi) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * Real.pi)
    have hpow : HasDerivAt (fun y => (2 * Real.pi * y) ^ β)
        (β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi)) r := by
      have h1 : HasDerivAt (fun y => (2 * Real.pi * y) ^ β)
          ((β * (2 * Real.pi * r) ^ (β - 1)) * (2 * Real.pi)) r :=
        HasDerivAt.comp r (Real.hasDerivAt_rpow_const (p := β) (Or.inl h2r.ne')) hlin
      exact h1
    have hsin : HasDerivAt (fun y => Real.sin (t * (2 * Real.pi * y) ^ β))
        (Real.cos (t * (2 * Real.pi * r) ^ β) * (t * β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi))) r := by
      have h1 := HasDerivAt.comp r (Real.hasDerivAt_sin (t * (2 * Real.pi * r) ^ β)) (hpow.const_mul t)
      have hmul : Real.cos (t * (2 * Real.pi * r) ^ β) * (t * (β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi))) =
          Real.cos (t * (2 * Real.pi * r) ^ β) * (t * β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi)) := by
        ring
      rwa [hmul] at h1
    exact hsin.div hpow (Real.rpow_pos_of_pos h2r β).ne'
  have hmvt := exists_hasDerivAt_eq_slope g _ (by linarith : (m : ℝ) < (m : ℝ) + 1)
    (fun r hr => (hdiff r hr).continuousAt.continuousWithinAt)
    (fun r hr => hdiff r (Set.Ioo_subset_Icc_self hr))
  obtain ⟨r, hr, hslope⟩ := hmvt
  have hsub : g ((m : ℝ) + 1) - g (m : ℝ) =
      (Real.cos (t * (2 * Real.pi * r) ^ β) * (t * β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi)) *
          (2 * Real.pi * r) ^ β -
        Real.sin (t * (2 * Real.pi * r) ^ β) * (β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi))) /
        ((2 * Real.pi * r) ^ β) ^ 2 := by
    have h1 : ((m : ℝ) + 1) - (m : ℝ) = 1 := by ring
    rw [h1, div_one] at hslope
    exact hslope.symm
  rw [hsub]
  have hr1 : (1 : ℝ) ≤ r := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [hr.1]
  have hr_pos : 0 < r := by linarith
  have h2r : 0 < 2 * Real.pi * r := by positivity
  have h2r_ge : 1 ≤ 2 * Real.pi * r := by nlinarith [Real.pi_gt_three]
  have hp_pos : 0 < (2 * Real.pi * r) ^ β := Real.rpow_pos_of_pos h2r β
  have hp_ge : 1 ≤ (2 * Real.pi * r) ^ β := Real.one_le_rpow h2r_ge hβ0.le
  have hpow_simp : (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi) = (2 * Real.pi * r) ^ β / r := by
    have h1 : (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi * r) = (2 * Real.pi * r) ^ β := by
      rw [← Real.rpow_add_one h2r.ne', sub_add_cancel]
    have h2 : (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi) * r = (2 * Real.pi * r) ^ β := by
      linarith
    exact eq_div_of_mul_eq hr_pos.ne' h2
  have hrew : (Real.cos (t * (2 * Real.pi * r) ^ β) * (t * β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi)) *
        (2 * Real.pi * r) ^ β -
      Real.sin (t * (2 * Real.pi * r) ^ β) * (β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi))) /
      ((2 * Real.pi * r) ^ β) ^ 2 =
      Real.cos (t * (2 * Real.pi * r) ^ β) * t * β / r -
      Real.sin (t * (2 * Real.pi * r) ^ β) * β / ((2 * Real.pi * r) ^ β * r) := by
    have hA : t * β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi) =
        t * β * ((2 * Real.pi * r) ^ β / r) := by rw [← hpow_simp]; ring
    have hB : β * (2 * Real.pi * r) ^ (β - 1) * (2 * Real.pi) =
        β * ((2 * Real.pi * r) ^ β / r) := by rw [← hpow_simp]; ring
    rw [hA, hB]
    field_simp [hp_pos.ne', hr_pos.ne']
  rw [hrew]
  have hterm1 : |Real.cos (t * (2 * Real.pi * r) ^ β) * t * β / r| ≤ |t| / r := by
    rw [abs_div, abs_of_pos hr_pos, abs_mul, abs_mul, abs_of_pos hβ0]
    refine div_le_div_of_nonneg_right ?_ hr_pos.le
    calc |Real.cos (t * (2 * Real.pi * r) ^ β)| * |t| * β
        ≤ 1 * |t| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · linarith
      _ = |t| := by ring
  have hterm2 : |Real.sin (t * (2 * Real.pi * r) ^ β) * β / ((2 * Real.pi * r) ^ β * r)| ≤ 1 / r := by
    rw [abs_div, abs_of_pos (mul_pos hp_pos hr_pos), abs_mul, abs_of_pos hβ0]
    have hnum : |Real.sin (t * (2 * Real.pi * r) ^ β)| * β ≤ 1 := by
      calc |Real.sin (t * (2 * Real.pi * r) ^ β)| * β ≤ 1 * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · linarith
        _ = 1 := one_mul 1
    calc |Real.sin (t * (2 * Real.pi * r) ^ β)| * β / ((2 * Real.pi * r) ^ β * r)
        ≤ 1 / ((2 * Real.pi * r) ^ β * r) := div_le_div_of_nonneg_right hnum (mul_pos hp_pos hr_pos).le
      _ ≤ 1 / (1 * r) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = 1 / r := by rw [one_mul]
  calc |Real.cos (t * (2 * Real.pi * r) ^ β) * t * β / r -
        Real.sin (t * (2 * Real.pi * r) ^ β) * β / ((2 * Real.pi * r) ^ β * r)|
      ≤ |Real.cos (t * (2 * Real.pi * r) ^ β) * t * β / r| +
        |Real.sin (t * (2 * Real.pi * r) ^ β) * β / ((2 * Real.pi * r) ^ β * r)| := abs_sub _ _
    _ ≤ |t| / r + 1 / r := add_le_add hterm1 hterm2
    _ = (|t| + 1) / r := by ring
    _ ≤ (|t| + 1) / (m : ℝ) := div_le_div_of_nonneg_left (by positivity) hm_pos hr.1.le

/-- Dyadic real convolution kernel for the sine propagator at level `j`. -/
private def dyadicKernel (β : ℝ) (j : ℕ) (t x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ),
    ((tent j n * sinMult β t n : ℝ) : ℂ) * expMode n x).re

private lemma dyadicKernel_ofReal (β : ℝ) (j : ℕ) (t x : ℝ) :
    ((dyadicKernel β j t x : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ),
        ((tent j n * sinMult β t n : ℝ) : ℂ) * expMode n x := by
  set S : Finset ℤ := Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ)
  set f : ℤ → ℂ := fun n => ((tent j n * sinMult β t n : ℝ) : ℂ) * expMode n x
  have hconj : starRingEnd ℂ (∑ n ∈ S, f n) = ∑ n ∈ S, f n := by
    rw [map_sum]
    have hbij : ∑ n ∈ S, starRingEnd ℂ (f n) = ∑ n ∈ S, f (-n) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [f, map_mul, Complex.conj_ofReal, ← Complex.star_def, ← expMode_neg, tent_neg, sinMult_neg]
    rw [hbij]
    refine Finset.sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
    · intro n hn; simp only [S, Finset.mem_Icc] at hn ⊢; omega
    · intro a _ b _ hab; exact neg_inj.mp hab
    · intro n hn
      simp only [S, Finset.mem_Icc] at hn
      exact ⟨-n, by simp only [S, Finset.mem_Icc]; omega, neg_neg n⟩
    · intro n _; rfl
  have him : (∑ n ∈ S, f n).im = 0 := by
    have := congr_arg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  apply Complex.ext
  · simp [dyadicKernel, S, f]
  · simp [him]

private lemma dyadicKernel_periodic (β : ℝ) (j : ℕ) (t : ℝ) :
    Function.Periodic (dyadicKernel β j t) 1 := by
  intro x
  simp only [dyadicKernel]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [expMode_periodic n x]

private lemma dyadicKernel_continuous (β : ℝ) (j : ℕ) :
    Continuous (fun p : ℝ × ℝ => dyadicKernel β j p.1 p.2) := by
  unfold dyadicKernel
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun n _ => ?_)
  refine Continuous.mul ?_ ((continuous_expMode n).comp continuous_snd)
  refine Complex.continuous_ofReal.comp (continuous_const.mul ?_)
  by_cases hn : n = 0
  · subst hn; simp [sinMult]; exact continuous_fst
  · simp only [sinMult, if_neg hn]
    exact (Real.continuous_sin.comp (continuous_fst.mul continuous_const)).div_const _

private lemma dyadicKernel_continuous_x (β : ℝ) (j : ℕ) (t : ℝ) :
    Continuous (dyadicKernel β j t) := by
  have h : dyadicKernel β j t = (fun p : ℝ × ℝ => dyadicKernel β j p.1 p.2) ∘ (fun x : ℝ => (t, x)) := rfl
  rw [h]
  exact (dyadicKernel_continuous β j).comp (Continuous.prodMk_right t)

private lemma dyadicKernel_L1_zero (β t : ℝ) :
    (∫ x in (0 : ℝ)..1, |dyadicKernel β 0 t x|) ≤ 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ 0 := by
  have h0 : ∀ x, dyadicKernel β 0 t x = t := by
    intro x
    simp only [dyadicKernel, pow_zero]
    have hIcc : Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} := by decide
    rw [hIcc]
    simp [tent, tentNat, sinMult, expMode_zero]
  simp_rw [h0]
  simp only [pow_zero, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  linarith [abs_nonneg t]

private lemma dyadicKernel_L1_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (t : ℝ) :
    (∫ x in (0 : ℝ)..1, |dyadicKernel β 1 t x|) ≤ 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ 1 := by
  have h1 : ∀ x, |dyadicKernel β 1 t x| ≤ 2 := by
    intro x
    have hnorm : |dyadicKernel β 1 t x| = ‖((dyadicKernel β 1 t x : ℝ) : ℂ)‖ := by simp
    rw [hnorm, dyadicKernel_ofReal]
    refine (norm_sum_le _ _).trans ?_
    have hIcc : Finset.Icc (-(2 ^ 1 : ℤ)) (2 ^ 1 : ℤ) = {-2, -1, 0, 1, 2} := by decide
    rw [hIcc]
    have hterm : ∀ n : ℤ, ‖((tent 1 n * sinMult β t n : ℝ) : ℂ) * expMode n x‖ =
        |tent 1 n * sinMult β t n| := fun n => by
      rw [norm_mul, expMode_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hterm]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have ht0 : tent 1 0 = 0 := by simp [tent, tentNat]
    have ht2 : tent 1 2 = 0 := by simp [tent, tentNat]
    have htm2 : tent 1 (-2) = 0 := by simp [tent, tentNat]
    have ht1 : tent 1 1 = 1 := by simp [tent, tentNat]
    have htm1 : tent 1 (-1) = 1 := by simp [tent, tentNat]
    have hs1 : |sinMult β t 1| ≤ 1 :=
      (abs_sinMult_le one_ne_zero).trans (inv_le_one_of_one_le₀ (freq_ge_one hβ0 one_ne_zero))
    have hsm1 : |sinMult β t (-1)| ≤ 1 := by rw [sinMult_neg]; exact hs1
    rw [ht0, ht2, htm2, ht1, htm1]
    simp only [zero_mul, one_mul, abs_zero, zero_add, add_zero]
    linarith
  have hle : (∫ x in (0 : ℝ)..1, |dyadicKernel β 1 t x|) ≤ ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((dyadicKernel_continuous_x β 1 t).abs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun x _ => h1 x
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle
  have hpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(β / 2)) := by
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (-(β / 2)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [pow_one]
  have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  calc (∫ x in (0 : ℝ)..1, |dyadicKernel β 1 t x|)
      ≤ 2 := hle
    _ ≤ 64 * 1 * (1 / 2) := by norm_num
    _ ≤ 64 * (1 + |t|) * (2 : ℝ) ^ (-(β / 2)) := by gcongr

private lemma dyadicKernel_L2_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (k : ℕ) (t : ℝ) :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖((dyadicKernel β (k + 2) t x : ℝ) : ℂ)‖ ^ 2) ≤
      12 * (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 - 2 * β)) := by
  set j := k + 2
  set c : ℤ → ℂ := fun n => ((tent j n * sinMult β t n : ℝ) : ℂ)
  simp_rw [dyadicKernel_ofReal β j t]
  rw [finite_parseval_half]
  have hterm : ∀ n ∈ Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ),
      ‖c n‖ ^ 2 ≤ (2 : ℝ) ^ (-(2 * β * (k : ℝ))) := by
    intro n _
    by_cases hlow : n.natAbs ≤ 2 ^ k
    · have : tent j n = 0 := tentNat_eq_zero_of_lt hlow
      simp [c, this]
      positivity
    · have hn_gt : 2 ^ k < n.natAbs := by omega
      have hn0 : n ≠ 0 := by
        intro h; rw [h] at hn_gt; exact Nat.not_lt_zero _ hn_gt
      have hnorm_c : ‖c n‖ ≤ (freq β n)⁻¹ := by
        simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        calc |tent j n| * |sinMult β t n|
            ≤ 1 * (freq β n)⁻¹ := by
              gcongr
              · unfold tent
                rw [abs_of_nonneg (tentNat_nonneg j n.natAbs)]
                exact tentNat_le_one j n.natAbs
              · exact abs_sinMult_le hn0
          _ = (freq β n)⁻¹ := one_mul _
      have hfreq_lb : (2 : ℝ) ^ (β * (k : ℝ)) ≤ freq β n := by
        have hbase : (2 : ℝ) ^ k ≤ |2 * Real.pi * (n : ℝ)| := by
          have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn_gt.le
          rw [Nat.cast_pow, Nat.cast_ofNat, natAbs_cast_eq_abs] at h1
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          nlinarith [Real.pi_gt_three, show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
        calc (2 : ℝ) ^ (β * (k : ℝ)) = ((2 : ℝ) ^ (k : ℝ)) ^ β := by
              rw [← Real.rpow_mul (by norm_num), mul_comm]
          _ = ((2 : ℝ) ^ k) ^ β := by rw [Real.rpow_natCast]
          _ ≤ |2 * Real.pi * (n : ℝ)| ^ β := Real.rpow_le_rpow (by positivity) hbase hβ0.le
      have hinv : (freq β n)⁻¹ ≤ (2 : ℝ) ^ (-(β * (k : ℝ))) := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity) hfreq_lb
      calc ‖c n‖ ^ 2 ≤ ((2 : ℝ) ^ (-(β * (k : ℝ)))) ^ 2 := by
            gcongr; exact hnorm_c.trans hinv
        _ = (2 : ℝ) ^ (-(2 * β * (k : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
  have hcard : ((Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ)).card : ℝ) ≤ 3 * (2 : ℝ) ^ j := by
    have hc : (Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ)).card = 2 * 2 ^ j + 1 := by
      rw [Int.card_Icc]
      have hcast : ((2 ^ j : ℕ) : ℤ) = (2 ^ j : ℤ) := by push_cast; rfl
      rw [← hcast]; omega
    rw [hc]
    push_cast
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    linarith
  calc ∑ n ∈ Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ), ‖c n‖ ^ 2
      ≤ ∑ _ ∈ Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ), (2 : ℝ) ^ (-(2 * β * (k : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ)).card : ℝ) * (2 : ℝ) ^ (-(2 * β * (k : ℝ))) := by
        simp
    _ ≤ (3 * (2 : ℝ) ^ j) * (2 : ℝ) ^ (-(2 * β * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 12 * (2 : ℝ) ^ ((j : ℝ) * (1 - 2 * β)) := by
        have hjk : (k : ℝ) = (j : ℝ) - 2 := by
          have : (j : ℝ) = (k : ℝ) + 2 := by simp [j]
          linarith
        rw [hjk, ← Real.rpow_natCast (2 : ℝ) j, mul_assoc, ← Real.rpow_add (by norm_num)]
        have hexp : (j : ℝ) + -(2 * β * ((j : ℝ) - 2)) = (j : ℝ) * (1 - 2 * β) + 4 * β := by ring
        rw [hexp, Real.rpow_add (by norm_num)]
        have h4b : (2 : ℝ) ^ (4 * β) ≤ 4 := by
          calc (2 : ℝ) ^ (4 * β) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := by norm_num
        have hp2 : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * (1 - 2 * β)) := by positivity
        nlinarith

private lemma dyadicKernel_coeff_diff_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (k : ℕ) (t : ℝ) (n : ℤ) :
    ‖(((tent (k + 2) (n - 1) * sinMult β t (n - 1) : ℝ) : ℂ) -
      ((tent (k + 2) n * sinMult β t n : ℝ) : ℂ))‖ ≤ (2 + |t|) / (2 : ℝ) ^ k := by
  set j := k + 2
  have hnorm_sub : ‖(((tent j (n - 1) * sinMult β t (n - 1) : ℝ) : ℂ) -
      ((tent j n * sinMult β t n : ℝ) : ℂ))‖ =
      |tent j (n - 1) * sinMult β t (n - 1) - tent j n * sinMult β t n| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_sub]
  by_cases hboth : (n - 1).natAbs ≤ 2 ^ k ∧ n.natAbs ≤ 2 ^ k
  · rw [show tent j (n - 1) = 0 from tentNat_eq_zero_of_lt hboth.1,
      show tent j n = 0 from tentNat_eq_zero_of_lt hboth.2]
    simp; positivity
  · have hsplit : tent j (n - 1) * sinMult β t (n - 1) - tent j n * sinMult β t n =
        (tent j (n - 1) - tent j n) * sinMult β t n +
        tent j (n - 1) * (sinMult β t (n - 1) - sinMult β t n) := by ring
    rw [hsplit]
    have hp1 : |(tent j (n - 1) - tent j n) * sinMult β t n| ≤ 1 / (2 : ℝ) ^ k := by
      rw [abs_mul]
      have htd : |tent j (n - 1) - tent j n| ≤ 1 / (2 : ℝ) ^ k := by
        have := tent_diff_le k (n - 1)
        simpa [j, abs_sub_comm] using this
      by_cases hn0 : n = 0
      · subst hn0
        have h3 : (-(1 : ℤ)).natAbs ≤ 2 ^ k := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
        exact absurd ⟨h3, Nat.zero_le _⟩ hboth
      · have hsm : |sinMult β t n| ≤ 1 :=
          (abs_sinMult_le hn0).trans (inv_le_one_of_one_le₀ (freq_ge_one hβ0 hn0))
        calc |tent j (n - 1) - tent j n| * |sinMult β t n|
            ≤ (1 / (2 : ℝ) ^ k) * 1 := mul_le_mul htd hsm (abs_nonneg _) (by positivity)
          _ = 1 / (2 : ℝ) ^ k := mul_one _
    have hp2 : |tent j (n - 1) * (sinMult β t (n - 1) - sinMult β t n)| ≤ (|t| + 1) / (2 : ℝ) ^ k := by
      by_cases hlow : (n - 1).natAbs ≤ 2 ^ k
      · rw [show tent j (n - 1) = 0 from tentNat_eq_zero_of_lt hlow]; simp; positivity
      · have hm1 : 2 ^ k < (n - 1).natAbs := by omega
        have hm_ge : 2 ^ k ≤ min (n - 1).natAbs n.natAbs := by omega
        have hm_pos : 1 ≤ min (n - 1).natAbs n.natAbs := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
        have hsmd : |sinMult β t (n - 1) - sinMult β t n| ≤ (|t| + 1) / (2 : ℝ) ^ k := by
          have hcast_le : (2 : ℝ) ^ k ≤ ((min (n - 1).natAbs n.natAbs : ℕ) : ℝ) := by
            exact_mod_cast hm_ge
          have hdiff_m : |sinMult β t (n - 1) - sinMult β t n| ≤
              (|t| + 1) / ((min (n - 1).natAbs n.natAbs : ℕ) : ℝ) := by
            by_cases hpos : 0 < n
            · have hmin : min (n - 1).natAbs n.natAbs = (n - 1).natAbs := by omega
              rw [hmin]
              have heq1 : ((n - 1).natAbs : ℤ) = n - 1 := by omega
              have heq2 : (((n - 1).natAbs + 1 : ℕ) : ℤ) = n := by omega
              have hbound := abs_sinMult_diff_le hβ0 hβ1 t (m := (n - 1).natAbs) (by omega)
              rw [heq2, heq1, abs_sub_comm] at hbound
              exact hbound
            · have hmin : min (n - 1).natAbs n.natAbs = n.natAbs := by omega
              rw [hmin]
              have heq1 : -((n.natAbs : ℤ)) = n := by omega
              have heq2 : -(((n.natAbs + 1 : ℕ) : ℤ)) = n - 1 := by omega
              have hbound := abs_sinMult_diff_le hβ0 hβ1 t (m := n.natAbs) (by omega)
              rw [← sinMult_neg β t ((n.natAbs + 1 : ℕ) : ℤ), ← sinMult_neg β t (n.natAbs : ℤ),
                heq2, heq1] at hbound
              exact hbound
          exact hdiff_m.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hcast_le)
        rw [abs_mul]
        have htn : |tent j (n - 1)| = tent j (n - 1) := by
          unfold tent; exact abs_of_nonneg (tentNat_nonneg j (n - 1).natAbs)
        rw [htn]
        calc tent j (n - 1) * |sinMult β t (n - 1) - sinMult β t n|
            ≤ 1 * ((|t| + 1) / (2 : ℝ) ^ k) :=
              mul_le_mul (tentNat_le_one j _) hsmd (abs_nonneg _) zero_le_one
          _ = (|t| + 1) / (2 : ℝ) ^ k := one_mul _
    calc |(tent j (n - 1) - tent j n) * sinMult β t n +
          tent j (n - 1) * (sinMult β t (n - 1) - sinMult β t n)|
        ≤ |(tent j (n - 1) - tent j n) * sinMult β t n| +
          |tent j (n - 1) * (sinMult β t (n - 1) - sinMult β t n)| := abs_add_le _ _
      _ ≤ 1 / (2 : ℝ) ^ k + (|t| + 1) / (2 : ℝ) ^ k := add_le_add hp1 hp2
      _ = (2 + |t|) / (2 : ℝ) ^ k := by ring

private lemma dyadicKernel_diff_L2_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (k : ℕ) (t : ℝ) :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2),
      ‖(expMode 1 x - 1) * ((dyadicKernel β (k + 2) t x : ℝ) : ℂ)‖ ^ 2) ≤
      256 * (1 + |t|) ^ 2 * (2 : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) := by
  set j := k + 2
  set c : ℤ → ℂ := fun n => ((tent j n * sinMult β t n : ℝ) : ℂ)
  have hcast_j : ((2 ^ j : ℕ) : ℤ) = (2 ^ j : ℤ) := by push_cast; rfl
  have hc_zero : ∀ n : ℤ, 2 ^ j ≤ n.natAbs → c n = 0 := fun n hn => by
    have ht : tent j n = 0 := tentNat_eq_zero_of_ge (j := k) (by simpa [j] using hn)
    simp [c, ht]
  have hdiff_expr : ∀ x : ℝ, (expMode 1 x - 1) * ((dyadicKernel β j t x : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc (-(2 ^ j : ℤ) - 1) (2 ^ j + 1), (c (n - 1) - c n) * expMode n x := by
    intro x
    rw [dyadicKernel_ofReal β j t x, sub_mul, one_mul, Finset.mul_sum]
    have h1 : ∑ n ∈ Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ), expMode 1 x * (c n * expMode n x) =
        ∑ n ∈ Finset.Icc (-(2 ^ j : ℤ) - 1) (2 ^ j + 1), c (n - 1) * expMode n x := by
      have hshift : ∑ n ∈ Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ), expMode 1 x * (c n * expMode n x) =
          ∑ n ∈ Finset.Icc (-(2 ^ j : ℤ) + 1) (2 ^ j + 1), c (n - 1) * expMode n x := by
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro a _ b _ hab; exact add_right_cancel hab
        · intro n hn
          simp only [Finset.mem_Icc] at hn
          exact ⟨n - 1, by simp only [Finset.mem_Icc]; omega, by ring⟩
        · intro n _
          rw [show n + 1 - 1 = n by ring, add_comm n 1, expMode_add]
          ring
      rw [hshift]
      refine Finset.sum_subset (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega) ?_
      intro n hn hnot
      simp only [Finset.mem_Icc] at hn hnot
      have hge : 2 ^ j ≤ (n - 1).natAbs := by
        rw [← hcast_j] at hn hnot; omega
      simp [hc_zero (n - 1) hge]
    have h2 : ∑ n ∈ Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ), c n * expMode n x =
        ∑ n ∈ Finset.Icc (-(2 ^ j : ℤ) - 1) (2 ^ j + 1), c n * expMode n x := by
      refine Finset.sum_subset (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega) ?_
      intro n hn hnot
      simp only [Finset.mem_Icc] at hn hnot
      have hge : 2 ^ j ≤ n.natAbs := by
        rw [← hcast_j] at hn hnot; omega
      simp [hc_zero n hge]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  simp_rw [hdiff_expr]
  rw [finite_parseval_half]
  have hcard : ((Finset.Icc (-(2 ^ j : ℤ) - 1) (2 ^ j + 1)).card : ℝ) ≤ 4 * (2 : ℝ) ^ j := by
    have hc : (Finset.Icc (-(2 ^ j : ℤ) - 1) (2 ^ j + 1)).card = 2 * 2 ^ j + 3 := by
      rw [Int.card_Icc, ← hcast_j]; omega
    rw [hc]
    push_cast
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
      have : 4 ≤ 2 ^ j := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    linarith
  have hsq : ∀ n ∈ Finset.Icc (-(2 ^ j : ℤ) - 1) (2 ^ j + 1),
      ‖c (n - 1) - c n‖ ^ 2 ≤ ((2 + |t|) / (2 : ℝ) ^ k) ^ 2 := fun n _ => by
    gcongr; exact dyadicKernel_coeff_diff_bound hβ0 hβ1 k t n
  calc ∑ n ∈ Finset.Icc (-(2 ^ j : ℤ) - 1) (2 ^ j + 1), ‖c (n - 1) - c n‖ ^ 2
      ≤ ∑ _ ∈ Finset.Icc (-(2 ^ j : ℤ) - 1) (2 ^ j + 1), ((2 + |t|) / (2 : ℝ) ^ k) ^ 2 :=
        Finset.sum_le_sum hsq
    _ = ((Finset.Icc (-(2 ^ j : ℤ) - 1) (2 ^ j + 1)).card : ℝ) * ((2 + |t|) / (2 : ℝ) ^ k) ^ 2 := by
        simp
    _ ≤ (4 * (2 : ℝ) ^ j) * ((2 + |t|) / (2 : ℝ) ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ ≤ 256 * (1 + |t|) ^ 2 * (2 : ℝ) ^ (-(j : ℝ)) := by
        have h2k : (2 : ℝ) ^ j = 4 * (2 : ℝ) ^ k := by simp [j]; ring
        have hpow_neg : (2 : ℝ) ^ (-(j : ℝ)) = ((2 : ℝ) ^ j)⁻¹ := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        have h2t_sq : (2 + |t|) ^ 2 ≤ 4 * (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
        rw [hpow_neg]
        have hposj : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        calc (4 * (2 : ℝ) ^ j) * ((2 + |t|) / (2 : ℝ) ^ k) ^ 2
            = 4 * (2 : ℝ) ^ j * (2 + |t|) ^ 2 / ((2 : ℝ) ^ k) ^ 2 := by ring
          _ = 4 * (2 : ℝ) ^ j * (2 + |t|) ^ 2 / (((2 : ℝ) ^ j / 4) ^ 2) := by
              rw [h2k]; ring_nf
          _ = 64 * (2 + |t|) ^ 2 * ((2 : ℝ) ^ j)⁻¹ := by
              field_simp [hposj.ne']; ring
          _ ≤ 64 * (4 * (1 + |t|) ^ 2) * ((2 : ℝ) ^ j)⁻¹ := by gcongr
          _ = 256 * (1 + |t|) ^ 2 * ((2 : ℝ) ^ j)⁻¹ := by ring

/-- Main dyadic L¹ bound for `dyadicKernel β j t`: geometric decay `2^(-β j / 2)`. -/
private lemma dyadicKernel_L1_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (j : ℕ) (t : ℝ) :
    (∫ x in (0 : ℝ)..1, |dyadicKernel β j t x|) ≤ 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j := by
  match j with
  | 0 => exact dyadicKernel_L1_zero β t
  | 1 => exact dyadicKernel_L1_one hβ0 hβ1 t
  | k + 2 =>
      set j := k + 2
      set g : ℝ → ℂ := fun x => ((dyadicKernel β j t x : ℝ) : ℂ)
      have hg_cont : Continuous g :=
        Complex.continuous_ofReal.comp (dyadicKernel_continuous_x β j t)
      have hg_per : Function.Periodic g 1 := fun x => by simp [g, dyadicKernel_periodic β j t x]
      set δ : ℝ := (2 : ℝ) ^ (-((j : ℝ) * (1 - β)))
      have hδ0 : 0 < δ := by positivity
      have hδ1 : δ ≤ 1 / 2 := by
        have hexp : -((j : ℝ) * (1 - β)) ≤ -1 := by
          have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
          nlinarith
        calc δ = (2 : ℝ) ^ (-((j : ℝ) * (1 - β))) := rfl
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 1 / 2 := by norm_num
      have hcarl := carlson_L1_bound hg_cont hg_per hδ0 hδ1
      have hnorm_eq : ∀ x, |dyadicKernel β j t x| = ‖g x‖ := fun x => by simp [g]
      simp_rw [hnorm_eq]
      have hL2 := dyadicKernel_L2_bound hβ0 hβ1 k t
      have hL2_diff := dyadicKernel_diff_L2_bound hβ0 hβ1 k t
      have hgeom : (2 : ℝ) ^ (-(β / 2) * (j : ℝ)) = ((2 : ℝ) ^ (-(β / 2))) ^ j := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(β / 2))) j, ← Real.rpow_mul (by norm_num)]
      have hterm1 : Real.sqrt (2 * δ) * Real.sqrt (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖g x‖ ^ 2) ≤
          6 * ((2 : ℝ) ^ (-(β / 2))) ^ j := by
        have hprod : 2 * δ * (12 * (2 : ℝ) ^ ((j : ℝ) * (1 - 2 * β))) =
            24 * ((2 : ℝ) ^ (-(β / 2) * (j : ℝ))) ^ 2 := by
          simp only [δ]
          have hsq : ((2 : ℝ) ^ (-(β / 2) * (j : ℝ))) ^ 2 = (2 : ℝ) ^ (-(β * (j : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
          rw [hsq]
          calc 2 * (2 : ℝ) ^ (-((j : ℝ) * (1 - β))) * (12 * (2 : ℝ) ^ ((j : ℝ) * (1 - 2 * β)))
              = 24 * ((2 : ℝ) ^ (-((j : ℝ) * (1 - β))) * (2 : ℝ) ^ ((j : ℝ) * (1 - 2 * β))) := by ring
            _ = 24 * (2 : ℝ) ^ (-((j : ℝ) * (1 - β)) + (j : ℝ) * (1 - 2 * β)) := by
                rw [← Real.rpow_add (by norm_num)]
            _ = 24 * (2 : ℝ) ^ (-(β * (j : ℝ))) := by congr 2; ring
        calc Real.sqrt (2 * δ) * Real.sqrt (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖g x‖ ^ 2)
            ≤ Real.sqrt (2 * δ) * Real.sqrt (12 * (2 : ℝ) ^ ((j : ℝ) * (1 - 2 * β))) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL2) (Real.sqrt_nonneg _)
          _ = Real.sqrt (2 * δ * (12 * (2 : ℝ) ^ ((j : ℝ) * (1 - 2 * β)))) :=
              (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt (24 * ((2 : ℝ) ^ (-(β / 2) * (j : ℝ))) ^ 2) := by rw [hprod]
          _ = Real.sqrt 24 * (2 : ℝ) ^ (-(β / 2) * (j : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
          _ ≤ 6 * (2 : ℝ) ^ (-(β / 2) * (j : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          _ = 6 * ((2 : ℝ) ^ (-(β / 2))) ^ j := by rw [hgeom]
      have hterm2 : (1 / Real.sqrt (8 * δ)) *
          Real.sqrt (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖(expMode 1 x - 1) * g x‖ ^ 2) ≤
          6 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j := by
        have hquot : (256 * (1 + |t|) ^ 2 * (2 : ℝ) ^ (-(j : ℝ))) / (8 * δ) =
            32 * ((1 + |t|) * (2 : ℝ) ^ (-(β / 2) * (j : ℝ))) ^ 2 := by
          simp only [δ]
          have hsq : ((2 : ℝ) ^ (-(β / 2) * (j : ℝ))) ^ 2 = (2 : ℝ) ^ (-(β * (j : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
          have hdiv : (2 : ℝ) ^ (-(j : ℝ)) / (2 : ℝ) ^ (-((j : ℝ) * (1 - β))) =
              (2 : ℝ) ^ (-(β * (j : ℝ))) := by
            rw [← Real.rpow_sub (by norm_num)]
            congr 1; ring
          rw [mul_pow, hsq, ← hdiv]
          ring
        calc (1 / Real.sqrt (8 * δ)) *
              Real.sqrt (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖(expMode 1 x - 1) * g x‖ ^ 2)
            ≤ (1 / Real.sqrt (8 * δ)) *
              Real.sqrt (256 * (1 + |t|) ^ 2 * (2 : ℝ) ^ (-(j : ℝ))) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL2_diff) (by positivity)
          _ = Real.sqrt ((256 * (1 + |t|) ^ 2 * (2 : ℝ) ^ (-(j : ℝ))) / (8 * δ)) := by
              rw [one_div, inv_mul_eq_div, ← Real.sqrt_div (by positivity)]
          _ = Real.sqrt (32 * ((1 + |t|) * (2 : ℝ) ^ (-(β / 2) * (j : ℝ))) ^ 2) := by rw [hquot]
          _ = Real.sqrt 32 * ((1 + |t|) * (2 : ℝ) ^ (-(β / 2) * (j : ℝ))) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
          _ ≤ 6 * ((1 + |t|) * (2 : ℝ) ^ (-(β / 2) * (j : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          _ = 6 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j := by rw [hgeom]; ring
      have ht_ge : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
      calc (∫ x in (0 : ℝ)..1, ‖g x‖)
          ≤ Real.sqrt (2 * δ) * Real.sqrt (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖g x‖ ^ 2) +
            (1 / Real.sqrt (8 * δ)) *
              Real.sqrt (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖(expMode 1 x - 1) * g x‖ ^ 2) := hcarl
        _ ≤ 6 * ((2 : ℝ) ^ (-(β / 2))) ^ j + 6 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j :=
            add_le_add hterm1 hterm2
        _ ≤ 6 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j + 6 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j := by
            gcongr; nlinarith
        _ = 12 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j := by ring
        _ ≤ 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j := by gcongr; norm_num


/-! ### Part 2: Sine propagator operator, continuity, Hölder/Fourier/derivative properties -/

private def kernelConst (β : ℝ) : ℝ := 64 / (1 - (2 : ℝ) ^ (-(β / 2)))

private lemma rpow_neg_half_lt_one {β : ℝ} (hβ0 : 0 < β) : (2 : ℝ) ^ (-(β / 2)) < 1 := by
  calc (2 : ℝ) ^ (-(β / 2)) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    _ = 1 := Real.rpow_zero 2

private lemma kernelConst_pos {β : ℝ} (hβ0 : 0 < β) : 0 < kernelConst β := by
  unfold kernelConst
  exact div_pos (by norm_num) (sub_pos.mpr (rpow_neg_half_lt_one hβ0))

private lemma summable_dyadic_geom {β : ℝ} (hβ0 : 0 < β) (t M : ℝ) :
    Summable (fun j : ℕ => 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M) := by
  have h1 : Summable (fun j : ℕ => ((2 : ℝ) ^ (-(β / 2))) ^ j) :=
    summable_geometric_of_lt_one (by positivity) (rpow_neg_half_lt_one hβ0)
  have heq : (fun j : ℕ => 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M) =
      fun j => (64 * (1 + |t|) * M) * ((2 : ℝ) ^ (-(β / 2))) ^ j := by ext j; ring
  rw [heq]
  exact h1.mul_left _

private lemma tsum_dyadic_geom {β : ℝ} (hβ0 : 0 < β) (t M : ℝ) :
    (∑' j : ℕ, 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M) =
      kernelConst β * (1 + |t|) * M := by
  have heq : (fun j : ℕ => 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M) =
      fun j => (64 * (1 + |t|) * M) * ((2 : ℝ) ^ (-(β / 2))) ^ j := by ext j; ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (rpow_neg_half_lt_one hβ0)]
  unfold kernelConst
  ring

private def dyadicConv (β : ℝ) (j : ℕ) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, dyadicKernel β j t y * f (x - y)

private def sineProp (β : ℝ) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, dyadicConv β j t f x

private lemma periodic_bounded {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have hfrac : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hfx : f x = f (Int.fract x) := by
    have hx : x = Int.fract x + (⌊x⌋ : ℤ) • (1 : ℝ) := by
      rw [Int.fract, zsmul_eq_mul, mul_one]; ring
    have h1 := hper.zsmul ⌊x⌋ (Int.fract x)
    rwa [← hx] at h1
  rw [hfx]
  exact (show |f (Int.fract x)| ≤ M by simpa [Real.norm_eq_abs] using hM (Int.fract x) hfrac).trans
    (le_max_left _ _)

private lemma dyadicConv_abs_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (j : ℕ) (t : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ x, |f x| ≤ M) (x : ℝ) :
    |dyadicConv β j t f x| ≤ 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M := by
  unfold dyadicConv
  have hcontK : Continuous (fun y => dyadicKernel β j t y) := dyadicKernel_continuous_x β j t
  have hcontF : Continuous (fun y => f (x - y)) := hf.comp (continuous_const.sub continuous_id)
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun y => dyadicKernel β j t y * f (x - y)) (by norm_num)
  have hmono : (∫ y in (0 : ℝ)..1, |dyadicKernel β j t y * f (x - y)|) ≤
      ∫ y in (0 : ℝ)..1, |dyadicKernel β j t y| * M := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((hcontK.mul hcontF).abs.intervalIntegrable _ _)
      ((hcontK.abs.mul continuous_const).intervalIntegrable _ _) fun y _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfM (x - y)) (abs_nonneg _)
  rw [intervalIntegral.integral_mul_const] at hmono
  calc |∫ y in (0 : ℝ)..1, dyadicKernel β j t y * f (x - y)|
      ≤ ∫ y in (0 : ℝ)..1, |dyadicKernel β j t y * f (x - y)| := habs
    _ ≤ (∫ y in (0 : ℝ)..1, |dyadicKernel β j t y|) * M := hmono
    _ ≤ 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M :=
        mul_le_mul_of_nonneg_right (dyadicKernel_L1_bound hβ0 hβ1 j t) hM

private lemma dyadicConv_sub_abs_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (j : ℕ) (t : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {γ M : ℝ} (hM : 0 ≤ M)
    (hfH : ∀ x y, |f x - f y| ≤ M * |x - y| ^ γ) (x y : ℝ) :
    |dyadicConv β j t f x - dyadicConv β j t f y| ≤
      64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * (M * |x - y| ^ γ) := by
  have hcontK : Continuous (fun w => dyadicKernel β j t w) := dyadicKernel_continuous_x β j t
  have hdiff : dyadicConv β j t f x - dyadicConv β j t f y =
      ∫ w in (0 : ℝ)..1, dyadicKernel β j t w * (f (x - w) - f (y - w)) := by
    unfold dyadicConv
    have hi1 : IntervalIntegrable (fun w => dyadicKernel β j t w * f (x - w)) volume 0 1 :=
      (hcontK.mul (hf.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun w => dyadicKernel β j t w * f (y - w)) volume 0 1 :=
      (hcontK.mul (hf.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun w _ => by ring
  rw [hdiff]
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun w => dyadicKernel β j t w * (f (x - w) - f (y - w))) (by norm_num)
  have hmono : (∫ w in (0 : ℝ)..1, |dyadicKernel β j t w * (f (x - w) - f (y - w))|) ≤
      ∫ w in (0 : ℝ)..1, |dyadicKernel β j t w| * (M * |x - y| ^ γ) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((hcontK.mul ((hf.comp (continuous_const.sub continuous_id)).sub
        (hf.comp (continuous_const.sub continuous_id)))).abs.intervalIntegrable _ _)
      ((hcontK.abs.mul continuous_const).intervalIntegrable _ _) fun w _ => ?_
    rw [abs_mul]
    have hxy : (x - w) - (y - w) = x - y := by ring
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa [hxy] using hfH (x - w) (y - w)
  rw [intervalIntegral.integral_mul_const] at hmono
  have hnn : 0 ≤ M * |x - y| ^ γ := mul_nonneg hM (Real.rpow_nonneg (abs_nonneg _) _)
  calc |∫ w in (0 : ℝ)..1, dyadicKernel β j t w * (f (x - w) - f (y - w))|
      ≤ (∫ w in (0 : ℝ)..1, |dyadicKernel β j t w|) * (M * |x - y| ^ γ) := habs.trans hmono
    _ ≤ 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * (M * |x - y| ^ γ) :=
        mul_le_mul_of_nonneg_right (dyadicKernel_L1_bound hβ0 hβ1 j t) hnn

private lemma dyadicConv_periodic (β : ℝ) (j : ℕ) (t : ℝ) {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) : Function.Periodic (dyadicConv β j t f) 1 := by
  intro x
  unfold dyadicConv
  refine intervalIntegral.integral_congr fun y _ => ?_
  have : x + 1 - y = (x - y) + 1 := by ring
  rw [this, hper (x - y)]

private lemma dyadicConv_sub (β : ℝ) (j : ℕ) (t : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    dyadicConv β j t (fun y => f y - g y) x = dyadicConv β j t f x - dyadicConv β j t g x := by
  have hcontK : Continuous (fun w => dyadicKernel β j t w) := dyadicKernel_continuous_x β j t
  unfold dyadicConv
  have hrw : (fun y => dyadicKernel β j t y * (f (x - y) - g (x - y))) =
      fun y => dyadicKernel β j t y * f (x - y) - dyadicKernel β j t y * g (x - y) := by
    ext y; ring
  have hi1 : IntervalIntegrable (fun y => dyadicKernel β j t y * f (x - y)) volume 0 1 :=
    (hcontK.mul (hf.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y => dyadicKernel β j t y * g (x - y)) volume 0 1 :=
    (hcontK.mul (hg.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  rw [hrw, intervalIntegral.integral_sub hi1 hi2]

private lemma summable_dyadicConv {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (t : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) (x : ℝ) :
    Summable (fun j : ℕ => dyadicConv β j t f x) := by
  refine Summable.of_norm_bounded (summable_dyadic_geom hβ0 t M) fun j => ?_
  rw [Real.norm_eq_abs]
  exact dyadicConv_abs_le hβ0 hβ1 j t hf hM hfM x

private lemma sineProp_abs_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (t : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) (x : ℝ) :
    |sineProp β t f x| ≤ kernelConst β * (1 + |t|) * M := by
  unfold sineProp
  have h1 : |∑' j : ℕ, dyadicConv β j t f x| ≤ ∑' j : ℕ, |dyadicConv β j t f x| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (summable_dyadicConv hβ0 hβ1 t hf hM hfM x).norm
  have h2 : (∑' j : ℕ, |dyadicConv β j t f x|) ≤
      ∑' j : ℕ, 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M := by
    refine Summable.tsum_le_tsum (fun j => dyadicConv_abs_le hβ0 hβ1 j t hf hM hfM x)
      (summable_dyadicConv hβ0 hβ1 t hf hM hfM x).abs (summable_dyadic_geom hβ0 t M)
  rw [tsum_dyadic_geom hβ0 t M] at h2
  exact h1.trans h2

private lemma sineProp_sub_abs_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (t : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hfM : ∀ x, |f x| ≤ M₀)
    {γ M : ℝ} (hM : 0 ≤ M) (hfH : ∀ x y, |f x - f y| ≤ M * |x - y| ^ γ) (x y : ℝ) :
    |sineProp β t f x - sineProp β t f y| ≤ kernelConst β * (1 + |t|) * M * |x - y| ^ γ := by
  unfold sineProp
  rw [← (summable_dyadicConv hβ0 hβ1 t hf hM₀ hfM x).tsum_sub
    (summable_dyadicConv hβ0 hβ1 t hf hM₀ hfM y)]
  have hsum_diff : Summable (fun j : ℕ => dyadicConv β j t f x - dyadicConv β j t f y) :=
    (summable_dyadicConv hβ0 hβ1 t hf hM₀ hfM x).sub (summable_dyadicConv hβ0 hβ1 t hf hM₀ hfM y)
  have h1 : |∑' j : ℕ, (dyadicConv β j t f x - dyadicConv β j t f y)| ≤
      ∑' j : ℕ, |dyadicConv β j t f x - dyadicConv β j t f y| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_diff.norm
  have h2 : (∑' j : ℕ, |dyadicConv β j t f x - dyadicConv β j t f y|) ≤
      ∑' j : ℕ, 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * (M * |x - y| ^ γ) := by
    refine Summable.tsum_le_tsum (fun j => dyadicConv_sub_abs_le hβ0 hβ1 j t hf hM hfH x y)
      hsum_diff.abs (summable_dyadic_geom hβ0 t (M * |x - y| ^ γ))
  rw [tsum_dyadic_geom hβ0 t (M * |x - y| ^ γ)] at h2
  calc |∑' j : ℕ, (dyadicConv β j t f x - dyadicConv β j t f y)|
      ≤ kernelConst β * (1 + |t|) * (M * |x - y| ^ γ) := h1.trans h2
    _ = kernelConst β * (1 + |t|) * M * |x - y| ^ γ := by ring

private lemma sineProp_periodic (β t : ℝ) {f : ℝ → ℝ} (hper : Function.Periodic f 1) :
    Function.Periodic (sineProp β t f) 1 := by
  intro x
  unfold sineProp
  congr 1; ext j
  exact dyadicConv_periodic β j t hper x

private lemma sineProp_sub {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (t : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfper : Function.Periodic f 1) (hgper : Function.Periodic g 1) (x : ℝ) :
    sineProp β t (fun y => f y - g y) x = sineProp β t f x - sineProp β t g x := by
  obtain ⟨Mf, hMf0, hMf⟩ := periodic_bounded hf hfper
  obtain ⟨Mg, hMg0, hMg⟩ := periodic_bounded hg hgper
  unfold sineProp
  simp_rw [dyadicConv_sub β _ t hf hg x]
  exact (summable_dyadicConv hβ0 hβ1 t hf hMf0 hMf x).tsum_sub
    (summable_dyadicConv hβ0 hβ1 t hg hMg0 hMg x)

private lemma sineProp_continuousOn {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFcont : ContinuousOn (Function.uncurry F) (Set.Icc (-R) R ×ˢ Set.univ))
    (hFbound : ∀ τ ∈ Set.Icc (-R) R, ∀ x, |F τ x| ≤ M) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ => sineProp β (q.1.1 - q.1.2) (F q.1.2) q.2)
      ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ Set.univ) := by
  set S : Set ((ℝ × ℝ) × ℝ) := (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ Set.univ
  have hterm_cont : ∀ j : ℕ, ContinuousOn
      (fun q : (ℝ × ℝ) × ℝ => dyadicConv β j (q.1.1 - q.1.2) (F q.1.2) q.2) S := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    let g : S → ℝ → ℝ := fun q y =>
      dyadicKernel β j (q.1.1.1 - q.1.1.2) y * F q.1.1.2 (q.1.2 - y)
    have hg : Continuous (Function.uncurry g) := by
      have hK_map : Continuous (fun p : S × ℝ => (p.1.1.1.1 - p.1.1.1.2, p.2)) :=
        (((continuous_subtype_val.comp continuous_fst).fst.fst.sub
          ((continuous_subtype_val.comp continuous_fst).fst.snd)).prodMk continuous_snd)
      have hK : Continuous (Function.uncurry (dyadicKernel β j) ∘
          fun p : S × ℝ => (p.1.1.1.1 - p.1.1.1.2, p.2)) :=
        (dyadicKernel_continuous β j).comp hK_map
      have hF' : Continuous (Function.uncurry F ∘ fun p : S × ℝ => (p.1.1.1.2, p.1.1.2 - p.2)) := by
        have hmap : Continuous (fun p : S × ℝ => (p.1.1.1.2, p.1.1.2 - p.2)) :=
          ((continuous_subtype_val.comp continuous_fst).fst.snd).prodMk
            (((continuous_subtype_val.comp continuous_fst).snd).sub continuous_snd)
        have hmem : ∀ p : S × ℝ, (p.1.1.1.2, p.1.1.2 - p.2) ∈ Set.Icc (-R) R ×ˢ Set.univ := fun p =>
          ⟨p.1.2.1.2, trivial⟩
        exact hFcont.comp_continuous hmap hmem
      exact hK.mul hF'
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1).congr fun _ => rfl
  have hbound : ∀ (j : ℕ) (q : (ℝ × ℝ) × ℝ), q ∈ S →
      ‖dyadicConv β j (q.1.1 - q.1.2) (F q.1.2) q.2‖ ≤
        64 * (1 + 2 * R) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M := by
    intro j q hq
    rw [Real.norm_eq_abs]
    have hFq : Continuous (F q.1.2) := by
      have hmap : Continuous (fun x : ℝ => (q.1.2, x)) := continuous_const.prodMk continuous_id
      exact hFcont.comp_continuous hmap fun x => ⟨hq.1.2, trivial⟩
    have hdt : |q.1.1 - q.1.2| ≤ 2 * R := by
      have h1 := hq.1.1; have h2 := hq.1.2
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    calc |dyadicConv β j (q.1.1 - q.1.2) (F q.1.2) q.2|
        ≤ 64 * (1 + |q.1.1 - q.1.2|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M :=
          dyadicConv_abs_le hβ0 hβ1 j _ hFq hM (hFbound q.1.2 hq.1.2) q.2
      _ ≤ 64 * (1 + 2 * R) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M := by gcongr
  have hsum : Summable (fun j : ℕ => 64 * (1 + 2 * R) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M) := by
    have h1 := summable_dyadic_geom hβ0 (2 * R) M
    rwa [abs_of_nonneg (by linarith)] at h1
  exact continuousOn_tsum hterm_cont hsum hbound

/-- Spatial Fourier coefficient of a dyadic convolution. -/
private lemma spatialFourier_dyadicConv (β : ℝ) (j : ℕ) (t : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Function.Periodic f 1) (n : ℤ) :
    OMA.S_arxiv_2604_05938.spatialFourier (dyadicConv β j t f) n =
      ((tent j n * sinMult β t n : ℝ) : ℂ) * OMA.S_arxiv_2604_05938.spatialFourier f n := by
  have hcontK : Continuous (fun y => dyadicKernel β j t y) := dyadicKernel_continuous_x β j t
  have hsf_eq : ∀ g : ℝ → ℝ, OMA.S_arxiv_2604_05938.spatialFourier g n =
      ∫ x in (0 : ℝ)..1, (g x : ℂ) * expMode (-n) x := by
    intro g
    unfold OMA.S_arxiv_2604_05938.spatialFourier expMode
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 2; push_cast; ring
  rw [hsf_eq, hsf_eq]
  have hrw : ∀ x : ℝ, ((dyadicConv β j t f x : ℝ) : ℂ) * expMode (-n) x =
      ∫ y in (0 : ℝ)..1, ((dyadicKernel β j t y : ℝ) : ℂ) * expMode (-n) y *
        ((f (x - y) : ℂ) * expMode (-n) (x - y)) := by
    intro x
    unfold dyadicConv
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have he : expMode (-n) x = expMode (-n) y * expMode (-n) (x - y) := by
      rw [← expMode_add_x]; congr 1; ring
    rw [Complex.ofReal_mul, he]; ring
  simp_rw [hrw]
  have hint : IntegrableOn
      (Function.uncurry fun x y : ℝ =>
        ((dyadicKernel β j t y : ℝ) : ℂ) * expMode (-n) y *
          ((f (x - y) : ℂ) * expMode (-n) (x - y)))
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
    have hcont : Continuous (Function.uncurry fun x y : ℝ =>
        ((dyadicKernel β j t y : ℝ) : ℂ) * expMode (-n) y *
          ((f (x - y) : ℂ) * expMode (-n) (x - y))) := by
      refine ((Complex.continuous_ofReal.comp (hcontK.comp continuous_snd)).mul
        ((continuous_expMode (-n)).comp continuous_snd)).mul ?_
      exact (Complex.continuous_ofReal.comp (hf.comp (continuous_fst.sub continuous_snd))).mul
        ((continuous_expMode (-n)).comp (continuous_fst.sub continuous_snd))
    refine hcont.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) |>.mono_set ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
  have hinner : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..1, ((dyadicKernel β j t y : ℝ) : ℂ) * expMode (-n) y *
        ((f (x - y) : ℂ) * expMode (-n) (x - y))) =
      ((dyadicKernel β j t y : ℝ) : ℂ) * expMode (-n) y *
        (∫ x in (0 : ℝ)..1, (f x : ℂ) * expMode (-n) x) := by
    intro y
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hper' : Function.Periodic (fun z => (f z : ℂ) * expMode (-n) z) 1 := fun z => by
      dsimp only; rw [hper z, expMode_periodic (-n) z]
    have hsub := intervalIntegral.integral_comp_sub_right (fun z => (f z : ℂ) * expMode (-n) z) y
      (a := (0 : ℝ)) (b := 1)
    rw [hsub]
    have hsh := hper'.intervalIntegral_add_eq (-y) 0
    have ha : (0 : ℝ) - y = -y := by ring
    have hb : (1 : ℝ) - y = -y + 1 := by ring
    have hc : (0 : ℝ) + 1 = 1 := by ring
    rw [ha, hb]; rwa [hc] at hsh
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const]
  congr 1
  simp_rw [dyadicKernel_ofReal β j t, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have heach : ∀ m ∈ Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ),
        (∫ y in (0 : ℝ)..1, ((tent j m * sinMult β t m : ℝ) : ℂ) * expMode m y * expMode (-n) y) =
          if m = n then ((tent j m * sinMult β t m : ℝ) : ℂ) else 0 := by
      intro m _
      have hrw2 : (fun y => ((tent j m * sinMult β t m : ℝ) : ℂ) * expMode m y * expMode (-n) y) =
          fun y => ((tent j m * sinMult β t m : ℝ) : ℂ) * expMode (m - n) y := by
        ext y; rw [mul_assoc, sub_eq_add_neg, expMode_add]
      rw [hrw2, intervalIntegral.integral_const_mul, integral_expMode_zero_one]
      by_cases hmn : m = n
      · subst hmn; simp
      · have : m - n ≠ 0 := sub_ne_zero.mpr hmn
        simp [hmn, this]
    rw [Finset.sum_congr rfl heach]
    by_cases hn_mem : n ∈ Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j : ℤ)
    · rw [Finset.sum_ite_eq' _ n]; simp [hn_mem]
    · rw [Finset.sum_ite_eq' _ n, if_neg hn_mem]
      have hgt : 2 ^ j < n.natAbs := by
        have hcast : ((2 ^ j : ℕ) : ℤ) = (2 ^ j : ℤ) := by push_cast; rfl
        simp only [Finset.mem_Icc] at hn_mem; omega
      have htz : tent j n = 0 := by
        match j with
        | 0 => simp [tent, tentNat]; omega
        | 1 => simp [tent, tentNat]; omega
        | k + 2 => exact tentNat_eq_zero_of_ge hgt.le
      simp [htz]
  · intro m _
    exact (((continuous_const.mul (continuous_expMode m)).mul
      (continuous_expMode (-n))).intervalIntegrable _ _)

/-- Spatial Fourier coefficient of `sineProp β t f`. -/
private lemma spatialFourier_sineProp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (t : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f 1) (n : ℤ) :
    OMA.S_arxiv_2604_05938.spatialFourier (sineProp β t f) n =
      ((sinMult β t n : ℝ) : ℂ) * OMA.S_arxiv_2604_05938.spatialFourier f n := by
  obtain ⟨M, hM0, hM⟩ := periodic_bounded hf hper
  have hsf_eq : ∀ g : ℝ → ℝ, OMA.S_arxiv_2604_05938.spatialFourier g n =
      ∫ x in (0 : ℝ)..1, (g x : ℂ) * expMode (-n) x := by
    intro g
    unfold OMA.S_arxiv_2604_05938.spatialFourier expMode
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 2; push_cast; ring
  rw [hsf_eq (sineProp β t f)]
  have htsum_pt : ∀ x : ℝ, ((sineProp β t f x : ℝ) : ℂ) * expMode (-n) x =
      ∑' j : ℕ, ((dyadicConv β j t f x : ℝ) : ℂ) * expMode (-n) x := by
    intro x
    unfold sineProp
    rw [Complex.ofReal_tsum, tsum_mul_right]
  simp_rw [htsum_pt, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hF_int : ∀ j : ℕ, Integrable (fun x => ((dyadicConv β j t f x : ℝ) : ℂ) * expMode (-n) x)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro j
    have hcont_dc : Continuous (dyadicConv β j t f) := by
      let g : ℝ → ℝ → ℝ := fun x y => dyadicKernel β j t y * f (x - y)
      have hg : Continuous (Function.uncurry g) :=
        ((dyadicKernel_continuous_x β j t).comp continuous_snd).mul
          (hf.comp (continuous_fst.sub continuous_snd))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1
    exact ((Complex.continuous_ofReal.comp hcont_dc).mul (continuous_expMode (-n))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hF_sum : Summable (fun j : ℕ =>
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖((dyadicConv β j t f x : ℝ) : ℂ) * expMode (-n) x‖) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _)
      (fun j => ?_) (summable_dyadic_geom hβ0 t M)
    have hle : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ‖((dyadicConv β j t f x : ℝ) : ℂ) * expMode (-n) x‖ ≤
          64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M := fun x _ => by
      rw [norm_mul, expMode_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact dyadicConv_abs_le hβ0 hβ1 j t hf hM0 hM x
    calc ∫ x in Set.Ioc (0 : ℝ) 1, ‖((dyadicConv β j t f x : ℝ) : ℂ) * expMode (-n) x‖
        ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M) := by
          refine setIntegral_mono_on (hF_int j).norm (integrableOn_const (by simp)) measurableSet_Ioc hle
      _ = 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M := by simp
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ j : ℕ,
      (∫ x in Set.Ioc (0 : ℝ) 1, ((dyadicConv β j t f x : ℝ) : ℂ) * expMode (-n) x) =
        ((tent j n : ℝ) : ℂ) * (((sinMult β t n : ℝ) : ℂ) * OMA.S_arxiv_2604_05938.spatialFourier f n) := by
    intro j
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← hsf_eq (dyadicConv β j t f),
      spatialFourier_dyadicConv β j t hf hper n, Complex.ofReal_mul, mul_assoc]
  simp_rw [hterm]
  rw [tsum_mul_right, ← Complex.ofReal_tsum, (hasSum_tent n).tsum_eq, Complex.ofReal_one, one_mul]

/-- Spatial differentiation commutes with `sineProp β t`. -/
private lemma hasDerivAt_sineProp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (t : ℝ) {f f' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hper : Function.Periodic f 1) (hper' : Function.Periodic f' 1) (x : ℝ) :
    HasDerivAt (sineProp β t f) (sineProp β t f' x) x := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hderiv y).continuousAt
  obtain ⟨M, hM0, hM⟩ := periodic_bounded hf hper
  obtain ⟨M', hM'0, hM'⟩ := periodic_bounded hf' hper'
  have hderiv_j : ∀ (j : ℕ) (z : ℝ), HasDerivAt (dyadicConv β j t f) (dyadicConv β j t f' z) z := by
    intro j z
    have hcontK : Continuous (fun y => dyadicKernel β j t y) := dyadicKernel_continuous_x β j t
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := (0 : ℝ)) (b := 1)
      (F := fun w y => dyadicKernel β j t y * f (w - y))
      (F' := fun w y => dyadicKernel β j t y * f' (w - y))
      (bound := fun y => |dyadicKernel β j t y| * M')
      (s := Set.univ) (x₀ := z) Filter.univ_mem
      (Filter.Eventually.of_forall fun w =>
        (hcontK.mul (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      ((hcontK.mul (hf.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
      ((hcontK.mul (hf'.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y _ w _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM' (w - y)) (abs_nonneg _))
      ((hcontK.abs.mul continuous_const).intervalIntegrable _ _)
      (Filter.Eventually.of_forall fun y _ w _ => by
        have hsub : HasDerivAt (fun u => u - y) 1 w := by
          simpa using (hasDerivAt_id w).sub_const y
        have hcomp : HasDerivAt (fun u => f (u - y)) (f' (w - y)) w := by
          simpa only [Function.comp_def, mul_one] using (hderiv (w - y)).comp w hsub
        exact hcomp.const_mul (dyadicKernel β j t y))
    exact h.2
  have hbound : ∀ (j : ℕ) (z : ℝ),
      ‖dyadicConv β j t f' z‖ ≤ 64 * (1 + |t|) * ((2 : ℝ) ^ (-(β / 2))) ^ j * M' := fun j z => by
    rw [Real.norm_eq_abs]
    exact dyadicConv_abs_le hβ0 hβ1 j t hf' hM'0 hM' z
  exact hasDerivAt_tsum (summable_dyadic_geom hβ0 t M') hderiv_j hbound
    (summable_dyadicConv hβ0 hβ1 t hf hM0 hM 0) x

/-! ### Part 3: Hölder algebra, Duhamel operator, Picard contraction, and spatial C^m bootstrap -/

private def IsHolderBound (γ M : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, |f x| ≤ M) ∧ (∀ x y, |f x - f y| ≤ M * |x - y| ^ γ)

private lemma IsHolderBound.mono {γ M₁ M₂ : ℝ} {f : ℝ → ℝ} (hM : M₁ ≤ M₂)
    (hf : IsHolderBound γ M₁ f) : IsHolderBound γ M₂ f :=
  ⟨fun x => (hf.1 x).trans hM, fun x y =>
    (hf.2 x y).trans (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (abs_nonneg _) _))⟩

private lemma IsHolderBound.zero {γ M : ℝ} (hM : 0 ≤ M) : IsHolderBound γ M (fun _ => 0) :=
  ⟨fun _ => by simpa using hM, fun _ _ => by
    simp only [sub_self, abs_zero]
    exact mul_nonneg hM (Real.rpow_nonneg (abs_nonneg _) _)⟩

private lemma IsHolderBound.add {γ A B : ℝ} {f g : ℝ → ℝ}
    (hf : IsHolderBound γ A f) (hg : IsHolderBound γ B g) :
    IsHolderBound γ (A + B) (fun x => f x + g x) := by
  refine ⟨fun x => (abs_add_le _ _).trans (add_le_add (hf.1 x) (hg.1 x)), fun x y => ?_⟩
  have h1 : (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) := by ring
  rw [h1, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.2 x y) (hg.2 x y))

private lemma IsHolderBound.sub {γ A B : ℝ} {f g : ℝ → ℝ}
    (hf : IsHolderBound γ A f) (hg : IsHolderBound γ B g) :
    IsHolderBound γ (A + B) (fun x => f x - g x) := by
  refine ⟨fun x => (abs_sub _ _).trans (add_le_add (hf.1 x) (hg.1 x)), fun x y => ?_⟩
  have h1 : (f x - g x) - (f y - g y) = (f x - f y) - (g x - g y) := by ring
  rw [h1, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.2 x y) (hg.2 x y))

private lemma IsHolderBound.mul {γ A B : ℝ} {f g : ℝ → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : IsHolderBound γ A f) (hg : IsHolderBound γ B g) :
    IsHolderBound γ (2 * A * B) (fun x => f x * g x) := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [abs_mul]
    have h1 := mul_le_mul (hf.1 x) (hg.1 x) (abs_nonneg _) hA
    nlinarith [mul_nonneg hA hB]
  · have h1 : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
    rw [h1]
    have hp1 : |f x * (g x - g y)| ≤ A * (B * |x - y| ^ γ) := by
      rw [abs_mul]
      exact mul_le_mul (hf.1 x) (hg.2 x y) (abs_nonneg _) hA
    have hp2 : |(f x - f y) * g y| ≤ (A * |x - y| ^ γ) * B := by
      rw [abs_mul]
      exact mul_le_mul (hf.2 x y) (hg.1 y) (abs_nonneg _) (mul_nonneg hA (Real.rpow_nonneg (abs_nonneg _) _))
    calc |f x * (g x - g y) + (f x - f y) * g y|
        ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
      _ ≤ A * (B * |x - y| ^ γ) + (A * |x - y| ^ γ) * B := add_le_add hp1 hp2
      _ = 2 * A * B * |x - y| ^ γ := by ring

private lemma IsHolderBound.cube {γ A : ℝ} {f : ℝ → ℝ} (hA : 0 ≤ A)
    (hf : IsHolderBound γ A f) : IsHolderBound γ (4 * A ^ 3) (fun x => f x ^ 3) := by
  have hsq : IsHolderBound γ (2 * A * A) (fun x => f x * f x) := hf.mul hA hA hf
  have hcb := hf.mul hA (by positivity) hsq
  have heq : (fun x => f x ^ 3) = fun x => f x * (f x * f x) := by ext x; ring
  rw [heq]
  have hc : 2 * A * (2 * A * A) = 4 * A ^ 3 := by ring
  rwa [hc] at hcb

private lemma IsHolderBound.cube_sub {γ R D : ℝ} {a b : ℝ → ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (ha : IsHolderBound γ R a) (hb : IsHolderBound γ R b)
    (hab : IsHolderBound γ D (fun x => a x - b x)) :
    IsHolderBound γ (12 * R ^ 2 * D) (fun x => a x ^ 3 - b x ^ 3) := by
  have h1 : IsHolderBound γ (2 * R * R) (fun x => a x * a x) := ha.mul hR hR ha
  have h2 : IsHolderBound γ (2 * R * R) (fun x => a x * b x) := ha.mul hR hR hb
  have h3 : IsHolderBound γ (2 * R * R) (fun x => b x * b x) := hb.mul hR hR hb
  have hq : IsHolderBound γ (6 * R ^ 2) (fun x => a x * a x + a x * b x + b x * b x) := by
    have hs := (h1.add h2).add h3
    have hc : 2 * R * R + 2 * R * R + 2 * R * R = 6 * R ^ 2 := by ring
    rwa [hc] at hs
  have hp := hab.mul hD (by positivity) hq
  have heq : (fun x => a x ^ 3 - b x ^ 3) = fun x => (a x - b x) * (a x * a x + a x * b x + b x * b x) := by
    ext x; ring
  rw [heq]
  have hc : 2 * D * (6 * R ^ 2) = 12 * R ^ 2 * D := by ring
  rwa [hc] at hp

private def duhamelOp (β : ℝ) (F : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(∫ τ in (0 : ℝ)..t, sineProp β (t - τ) (F τ) x)

private lemma duhamelOp_continuousOn {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFcont : ContinuousOn (Function.uncurry F) (Set.Icc (-R) R ×ˢ Set.univ))
    (hFbound : ∀ τ ∈ Set.Icc (-R) R, ∀ x, |F τ x| ≤ M) :
    ContinuousOn (Function.uncurry (duhamelOp β F)) (Set.Icc (-R) R ×ˢ Set.univ) := by
  have hS := sineProp_continuousOn hβ0 hβ1 hR hM hFcont hFbound
  rw [continuousOn_iff_continuous_domRestrict]
  set D : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.univ
  let clamp : ℝ → ℝ := fun τ => max (-R) (min R τ)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ Set.Icc (-R) R := fun τ => by
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ τ ∈ Set.Icc (-R) R, clamp τ = τ := fun τ hτ => by
    simp only [clamp, min_eq_right hτ.2, max_eq_right hτ.1]
  let sF : (ℝ × ℝ) × ℝ → ℝ := fun q => sineProp β (q.1.1 - q.1.2) (F q.1.2) q.2
  have hS' : ContinuousOn sF ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ Set.univ) := hS
  let φ : D × ℝ → (ℝ × ℝ) × ℝ := fun q => ((q.1.1.1, clamp q.2), q.1.1.2)
  let G : D → ℝ → ℝ := fun p τ => sF (φ (p, τ))
  have hG_cont : Continuous (Function.uncurry G) := by
    have hmap : Continuous φ :=
      (((continuous_subtype_val.comp continuous_fst).fst).prodMk (hclamp_cont.comp continuous_snd)).prodMk
        ((continuous_subtype_val.comp continuous_fst).snd)
    have hmem : ∀ q : D × ℝ, φ q ∈
        (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ Set.univ := fun q =>
      ⟨⟨q.1.2.1, hclamp_mem q.2⟩, trivial⟩
    exact hS'.comp_continuous hmap hmem
  have hint_cont : Continuous (fun p : D => -(∫ τ in (0 : ℝ)..p.1.1, G p τ)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG_cont
      (continuous_subtype_val.fst)).neg
  have heq : (D.domRestrict (Function.uncurry (duhamelOp β F))) =
      fun p : D => -(∫ τ in (0 : ℝ)..p.1.1, G p τ) := by
    ext p
    simp only [Set.domRestrict, Function.uncurry, duhamelOp, G, sF, φ]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have hτ_mem : τ ∈ Set.Icc (-R) R := by
      rcases le_total 0 p.1.1 with hp | hp
      · rw [Set.uIcc_of_le hp] at hτ
        exact ⟨by linarith [hτ.1], hτ.2.trans p.2.1.2⟩
      · rw [Set.uIcc_of_ge hp] at hτ
        exact ⟨p.2.1.1.trans hτ.1, by linarith [hτ.2]⟩
    rw [hclamp_eq τ hτ_mem]
  rw [heq]
  exact hint_cont

private lemma duhamelOp_periodic (β : ℝ) {R : ℝ} (hR : 0 ≤ R) {F : ℝ → ℝ → ℝ}
    (hFper : ∀ τ ∈ Set.Icc (-R) R, Function.Periodic (F τ) 1) {t : ℝ} (ht : t ∈ Set.Icc (-R) R) :
    Function.Periodic (duhamelOp β F t) 1 := by
  intro x
  simp only [duhamelOp]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  have hτ_mem : τ ∈ Set.Icc (-R) R := by
    rcases le_total 0 t with h | h
    · rw [Set.uIcc_of_le h] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩
    · rw [Set.uIcc_of_ge h] at hτ; exact ⟨ht.1.trans hτ.1, by linarith [hτ.2]⟩
  exact sineProp_periodic β (t - τ) (hFper τ hτ_mem) x

private lemma duhamelOp_abs_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFcont : ContinuousOn (Function.uncurry F) (Set.Icc (-R) R ×ˢ Set.univ))
    (hFbound : ∀ τ ∈ Set.Icc (-R) R, ∀ x, |F τ x| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-R) R) (x : ℝ) :
    |duhamelOp β F t x| ≤ R * (kernelConst β * (1 + 2 * R)) * M := by
  simp only [duhamelOp, abs_neg]
  have hbound : ∀ τ ∈ Set.uIoc (0 : ℝ) t, ‖sineProp β (t - τ) (F τ) x‖ ≤
      kernelConst β * (1 + 2 * R) * M := by
    intro τ hτ
    have hτ_mem : τ ∈ Set.Icc (-R) R := by
      have hτ' := Set.uIoc_subset_uIcc hτ
      rcases le_total 0 t with h | h
      · rw [Set.uIcc_of_le h] at hτ'; exact ⟨by linarith [hτ'.1], hτ'.2.trans ht.2⟩
      · rw [Set.uIcc_of_ge h] at hτ'; exact ⟨ht.1.trans hτ'.1, by linarith [hτ'.2]⟩
    have hFτ : Continuous (F τ) :=
      hFcont.comp_continuous ((continuous_const (y := τ)).prodMk continuous_id) fun _ => ⟨hτ_mem, trivial⟩
    have hdt : |t - τ| ≤ 2 * R := abs_le.mpr ⟨by linarith [ht.1, hτ_mem.2], by linarith [ht.2, hτ_mem.1]⟩
    rw [Real.norm_eq_abs]
    calc |sineProp β (t - τ) (F τ) x|
        ≤ kernelConst β * (1 + |t - τ|) * M := sineProp_abs_le hβ0 hβ1 (t - τ) hFτ hM (hFbound τ hτ_mem) x
      _ ≤ kernelConst β * (1 + 2 * R) * M := by
          have hk := (kernelConst_pos hβ0).le
          gcongr
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero] at hnorm
  have habst : |t| ≤ R := abs_le.mpr ht
  calc |∫ τ in (0 : ℝ)..t, sineProp β (t - τ) (F τ) x|
      ≤ kernelConst β * (1 + 2 * R) * M * |t| := hnorm
    _ ≤ kernelConst β * (1 + 2 * R) * M * R := by
        have hk := (kernelConst_pos hβ0).le
        gcongr
    _ = R * (kernelConst β * (1 + 2 * R)) * M := by ring

private lemma duhamelOp_holder {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {R γ M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFcont : ContinuousOn (Function.uncurry F) (Set.Icc (-R) R ×ˢ Set.univ))
    (hFH : ∀ τ ∈ Set.Icc (-R) R, IsHolderBound γ M (F τ))
    {t : ℝ} (ht : t ∈ Set.Icc (-R) R) :
    IsHolderBound γ (R * (kernelConst β * (1 + 2 * R)) * M) (duhamelOp β F t) := by
  refine ⟨fun x => duhamelOp_abs_le hβ0 hβ1 hR hM hFcont (fun τ hτ => (hFH τ hτ).1) ht x, fun x y => ?_⟩
  have hS := sineProp_continuousOn hβ0 hβ1 hR hM hFcont (fun τ hτ => (hFH τ hτ).1)
  let sF : (ℝ × ℝ) × ℝ → ℝ := fun q => sineProp β (q.1.1 - q.1.2) (F q.1.2) q.2
  have hS' : ContinuousOn sF ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ Set.univ) := hS
  have hcont_at : ∀ z : ℝ, ContinuousOn (fun τ => sineProp β (t - τ) (F τ) z) (Set.uIcc 0 t) := by
    intro z
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (-R) R := by
      intro τ hτ
      rcases le_total 0 t with h | h
      · rw [Set.uIcc_of_le h] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩
      · rw [Set.uIcc_of_ge h] at hτ; exact ⟨ht.1.trans hτ.1, by linarith [hτ.2]⟩
    have hmap : Continuous (fun τ : ℝ => ((t, τ), z)) :=
      (continuous_const.prodMk continuous_id).prodMk continuous_const
    exact (hS'.comp hmap.continuousOn fun τ hτ => ⟨⟨ht, hsub hτ⟩, trivial⟩).congr fun _ _ => rfl
  have hdiff : duhamelOp β F t x - duhamelOp β F t y =
      -(∫ τ in (0 : ℝ)..t, (sineProp β (t - τ) (F τ) x - sineProp β (t - τ) (F τ) y)) := by
    unfold duhamelOp
    rw [intervalIntegral.integral_sub (hcont_at x).intervalIntegrable (hcont_at y).intervalIntegrable]
    ring
  rw [hdiff, abs_neg]
  have hbound : ∀ τ ∈ Set.uIoc (0 : ℝ) t,
      ‖sineProp β (t - τ) (F τ) x - sineProp β (t - τ) (F τ) y‖ ≤
        kernelConst β * (1 + 2 * R) * M * |x - y| ^ γ := by
    intro τ hτ
    have hτ_mem : τ ∈ Set.Icc (-R) R := by
      have hτ' := Set.uIoc_subset_uIcc hτ
      rcases le_total 0 t with h | h
      · rw [Set.uIcc_of_le h] at hτ'; exact ⟨by linarith [hτ'.1], hτ'.2.trans ht.2⟩
      · rw [Set.uIcc_of_ge h] at hτ'; exact ⟨ht.1.trans hτ'.1, by linarith [hτ'.2]⟩
    have hFτ : Continuous (F τ) :=
      hFcont.comp_continuous ((continuous_const (y := τ)).prodMk continuous_id) fun _ => ⟨hτ_mem, trivial⟩
    have hdt : |t - τ| ≤ 2 * R := abs_le.mpr ⟨by linarith [ht.1, hτ_mem.2], by linarith [ht.2, hτ_mem.1]⟩
    rw [Real.norm_eq_abs]
    calc |sineProp β (t - τ) (F τ) x - sineProp β (t - τ) (F τ) y|
        ≤ kernelConst β * (1 + |t - τ|) * M * |x - y| ^ γ :=
          sineProp_sub_abs_le hβ0 hβ1 (t - τ) hFτ hM (hFH τ hτ_mem).1 hM (hFH τ hτ_mem).2 x y
      _ ≤ kernelConst β * (1 + 2 * R) * M * |x - y| ^ γ := by
          have hk := (kernelConst_pos hβ0).le
          have hrp : 0 ≤ |x - y| ^ γ := Real.rpow_nonneg (abs_nonneg _) _
          gcongr
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero] at hnorm
  have habst : |t| ≤ R := abs_le.mpr ht
  have hk := (kernelConst_pos hβ0).le
  have hrp : 0 ≤ |x - y| ^ γ := Real.rpow_nonneg (abs_nonneg _) _
  calc |∫ τ in (0 : ℝ)..t, (sineProp β (t - τ) (F τ) x - sineProp β (t - τ) (F τ) y)|
      ≤ kernelConst β * (1 + 2 * R) * M * |x - y| ^ γ * |t| := hnorm
    _ ≤ kernelConst β * (1 + 2 * R) * M * |x - y| ^ γ * R := by gcongr
    _ = R * (kernelConst β * (1 + 2 * R)) * M * |x - y| ^ γ := by ring

private lemma duhamelOp_sub {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {R M₁ M₂ : ℝ}
    (hR : 0 ≤ R) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) {F G : ℝ → ℝ → ℝ}
    (hFcont : ContinuousOn (Function.uncurry F) (Set.Icc (-R) R ×ˢ Set.univ))
    (hGcont : ContinuousOn (Function.uncurry G) (Set.Icc (-R) R ×ˢ Set.univ))
    (hFper : ∀ τ ∈ Set.Icc (-R) R, Function.Periodic (F τ) 1)
    (hGper : ∀ τ ∈ Set.Icc (-R) R, Function.Periodic (G τ) 1)
    (hFb : ∀ τ ∈ Set.Icc (-R) R, ∀ x, |F τ x| ≤ M₁)
    (hGb : ∀ τ ∈ Set.Icc (-R) R, ∀ x, |G τ x| ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc (-R) R) (x : ℝ) :
    duhamelOp β (fun τ y => F τ y - G τ y) t x = duhamelOp β F t x - duhamelOp β G t x := by
  have hSF := sineProp_continuousOn hβ0 hβ1 hR hM₁ hFcont hFb
  have hSG := sineProp_continuousOn hβ0 hβ1 hR hM₂ hGcont hGb
  let sF : (ℝ × ℝ) × ℝ → ℝ := fun q => sineProp β (q.1.1 - q.1.2) (F q.1.2) q.2
  let sG : (ℝ × ℝ) × ℝ → ℝ := fun q => sineProp β (q.1.1 - q.1.2) (G q.1.2) q.2
  have hSF' : ContinuousOn sF ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ Set.univ) := hSF
  have hSG' : ContinuousOn sG ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ Set.univ) := hSG
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (-R) R := by
    intro τ hτ
    rcases le_total 0 t with h | h
    · rw [Set.uIcc_of_le h] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩
    · rw [Set.uIcc_of_ge h] at hτ; exact ⟨ht.1.trans hτ.1, by linarith [hτ.2]⟩
  have hmap_x : Continuous (fun τ : ℝ => ((t, τ), x)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hciF : IntervalIntegrable (fun τ => sineProp β (t - τ) (F τ) x) volume 0 t :=
    (hSF'.comp hmap_x.continuousOn fun τ hτ => ⟨⟨ht, hsub hτ⟩, trivial⟩).intervalIntegrable
  have hciG : IntervalIntegrable (fun τ => sineProp β (t - τ) (G τ) x) volume 0 t :=
    (hSG'.comp hmap_x.continuousOn fun τ hτ => ⟨⟨ht, hsub hτ⟩, trivial⟩).intervalIntegrable
  have hcongr : Set.EqOn (fun τ => sineProp β (t - τ) (fun y => F τ y - G τ y) x)
      (fun τ => sineProp β (t - τ) (F τ) x - sineProp β (t - τ) (G τ) x) (Set.uIcc 0 t) := by
    intro τ hτ
    have hτm := hsub hτ
    have hFτ : Continuous (F τ) :=
      hFcont.comp_continuous ((continuous_const (y := τ)).prodMk continuous_id) fun _ => ⟨hτm, trivial⟩
    have hGτ : Continuous (G τ) :=
      hGcont.comp_continuous ((continuous_const (y := τ)).prodMk continuous_id) fun _ => ⟨hτm, trivial⟩
    exact sineProp_sub hβ0 hβ1 (t - τ) hFτ hGτ (hFper τ hτm) (hGper τ hτm) x
  unfold duhamelOp
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hciF hciG]
  ring

private lemma spatialFourier_duhamelOp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFcont : ContinuousOn (Function.uncurry F) (Set.Icc (-R) R ×ˢ Set.univ))
    (hFper : ∀ τ ∈ Set.Icc (-R) R, Function.Periodic (F τ) 1)
    (hFb : ∀ τ ∈ Set.Icc (-R) R, ∀ x, |F τ x| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-R) R) (n : ℤ) :
    OMA.S_arxiv_2604_05938.spatialFourier (duhamelOp β F t) n =
      -(∫ τ in (0 : ℝ)..t, ((sinMult β (t - τ) n : ℝ) : ℂ) *
        OMA.S_arxiv_2604_05938.spatialFourier (F τ) n) := by
  have hS := sineProp_continuousOn hβ0 hβ1 hR hM hFcont hFb
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (-R) R := by
    intro τ hτ
    rcases le_total 0 t with h | h
    · rw [Set.uIcc_of_le h] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩
    · rw [Set.uIcc_of_ge h] at hτ; exact ⟨ht.1.trans hτ.1, by linarith [hτ.2]⟩
  have hsf_eq : ∀ g : ℝ → ℝ, OMA.S_arxiv_2604_05938.spatialFourier g n =
      ∫ x in (0 : ℝ)..1, (g x : ℂ) * expMode (-n) x := by
    intro g; unfold OMA.S_arxiv_2604_05938.spatialFourier expMode
    refine intervalIntegral.integral_congr fun x _ => ?_; congr 2; push_cast; ring
  rw [hsf_eq (duhamelOp β F t)]
  have hrw : ∀ x : ℝ, ((duhamelOp β F t x : ℝ) : ℂ) * expMode (-n) x =
      -(∫ τ in (0 : ℝ)..t, ((sineProp β (t - τ) (F τ) x : ℝ) : ℂ) * expMode (-n) x) := by
    intro x
    unfold duhamelOp
    rw [Complex.ofReal_neg, neg_mul, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const]
  simp_rw [hrw, intervalIntegral.integral_neg]
  congr 1
  have hint : IntegrableOn
      (Function.uncurry fun x τ : ℝ => ((sineProp β (t - τ) (F τ) x : ℝ) : ℂ) * expMode (-n) x)
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) t) := by
    have hcont : ContinuousOn
        (Function.uncurry fun x τ : ℝ => ((sineProp β (t - τ) (F τ) x : ℝ) : ℂ) * expMode (-n) x)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) t) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => sineProp β (t - p.2) (F p.2) p.1)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) t) := by
        let sF : (ℝ × ℝ) × ℝ → ℝ := fun q => sineProp β (q.1.1 - q.1.2) (F q.1.2) q.2
        have hS' : ContinuousOn sF ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ Set.univ) := hS
        have hmap : Continuous (fun p : ℝ × ℝ => ((t, p.2), p.1)) :=
          (continuous_const.prodMk continuous_snd).prodMk continuous_fst
        exact (hS'.comp hmap.continuousOn fun p hp => ⟨⟨ht, hsub hp.2⟩, trivial⟩).congr fun _ _ => rfl
      exact (Complex.continuous_ofReal.comp_continuousOn h1).mul
        ((continuous_expMode (-n)).comp continuous_fst).continuousOn
    refine (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_uIcc)).mono_set ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.uIoc_subset_uIcc
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  have hτm := hsub hτ
  have hFτ : Continuous (F τ) :=
    hFcont.comp_continuous ((continuous_const (y := τ)).prodMk continuous_id) fun _ => ⟨hτm, trivial⟩
  rw [← hsf_eq (sineProp β (t - τ) (F τ)), spatialFourier_sineProp hβ0 hβ1 (t - τ) hFτ (hFper τ hτm) n]

private lemma hasDerivAt_duhamelOp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {R M M' : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hM' : 0 ≤ M') {F F' : ℝ → ℝ → ℝ}
    (hFcont : ContinuousOn (Function.uncurry F) (Set.Icc (-R) R ×ˢ Set.univ))
    (hF'cont : ContinuousOn (Function.uncurry F') (Set.Icc (-R) R ×ˢ Set.univ))
    (hFper : ∀ τ ∈ Set.Icc (-R) R, Function.Periodic (F τ) 1)
    (hF'per : ∀ τ ∈ Set.Icc (-R) R, Function.Periodic (F' τ) 1)
    (hFb : ∀ τ ∈ Set.Icc (-R) R, ∀ x, |F τ x| ≤ M)
    (hF'b : ∀ τ ∈ Set.Icc (-R) R, ∀ x, |F' τ x| ≤ M')
    (hderiv : ∀ τ ∈ Set.Icc (-R) R, ∀ x, HasDerivAt (F τ) (F' τ x) x)
    {t : ℝ} (ht : t ∈ Set.Icc (-R) R) (x : ℝ) :
    HasDerivAt (duhamelOp β F t) (duhamelOp β F' t x) x := by
  have hSF := sineProp_continuousOn hβ0 hβ1 hR hM hFcont hFb
  have hSF' := sineProp_continuousOn hβ0 hβ1 hR hM' hF'cont hF'b
  let sF : (ℝ × ℝ) × ℝ → ℝ := fun q => sineProp β (q.1.1 - q.1.2) (F q.1.2) q.2
  let sF' : (ℝ × ℝ) × ℝ → ℝ := fun q => sineProp β (q.1.1 - q.1.2) (F' q.1.2) q.2
  have hSF_c : ContinuousOn sF ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ Set.univ) := hSF
  have hSF'_c : ContinuousOn sF' ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ Set.univ) := hSF'
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (-R) R := by
    intro τ hτ
    rcases le_total 0 t with h | h
    · rw [Set.uIcc_of_le h] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht.2⟩
    · rw [Set.uIcc_of_ge h] at hτ; exact ⟨ht.1.trans hτ.1, by linarith [hτ.2]⟩
  have hcont_F : ∀ w : ℝ, ContinuousOn (fun τ => sineProp β (t - τ) (F τ) w) (Set.uIcc 0 t) := fun w =>
    (hSF_c.comp (((continuous_const.prodMk continuous_id).prodMk continuous_const :
      Continuous fun τ : ℝ => ((t, τ), w)).continuousOn) fun τ hτ => ⟨⟨ht, hsub hτ⟩, trivial⟩).congr fun _ _ => rfl
  have hcont_F' : ContinuousOn (fun τ => sineProp β (t - τ) (F' τ) x) (Set.uIcc 0 t) :=
    (hSF'_c.comp (((continuous_const.prodMk continuous_id).prodMk continuous_const :
      Continuous fun τ : ℝ => ((t, τ), x)).continuousOn) fun τ hτ => ⟨⟨ht, hsub hτ⟩, trivial⟩).congr fun _ _ => rfl
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := (0 : ℝ)) (b := t)
    (F := fun w τ => sineProp β (t - τ) (F τ) w)
    (F' := fun w τ => sineProp β (t - τ) (F' τ) w)
    (bound := fun _ => kernelConst β * (1 + 2 * R) * M')
    (s := Set.univ) (x₀ := x) Filter.univ_mem
    (Filter.Eventually.of_forall fun w => ((hcont_F w).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hcont_F x).intervalIntegrable)
    ((hcont_F'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun τ hτ w _ => by
      have hτm := hsub (Set.uIoc_subset_uIcc hτ)
      have hF'τ : Continuous (F' τ) :=
        hF'cont.comp_continuous ((continuous_const (y := τ)).prodMk continuous_id) fun _ => ⟨hτm, trivial⟩
      have hdt : |t - τ| ≤ 2 * R := abs_le.mpr ⟨by linarith [ht.1, hτm.2], by linarith [ht.2, hτm.1]⟩
      rw [Real.norm_eq_abs]
      calc |sineProp β (t - τ) (F' τ) w|
          ≤ kernelConst β * (1 + |t - τ|) * M' := sineProp_abs_le hβ0 hβ1 (t - τ) hF'τ hM' (hF'b τ hτm) w
        _ ≤ kernelConst β * (1 + 2 * R) * M' := by
            have hk := (kernelConst_pos hβ0).le
            gcongr)
    (continuous_const.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun τ hτ w _ => by
      have hτm := hsub (Set.uIoc_subset_uIcc hτ)
      have hF'τ : Continuous (F' τ) :=
        hF'cont.comp_continuous ((continuous_const (y := τ)).prodMk continuous_id) fun _ => ⟨hτm, trivial⟩
      exact hasDerivAt_sineProp hβ0 hβ1 (t - τ) (hderiv τ hτm) hF'τ (hFper τ hτm) (hF'per τ hτm) w)
  have hneg := h.2.neg
  exact hneg


/-! ### Part 3B: Picard contraction in C^γ and spatial C^m bootstrap -/

private def picardV (β : ℝ) (z₀ : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun _ _ => 0
  | k + 1 => duhamelOp β (fun τ x => (z₀ τ x + picardV β z₀ k τ x) ^ 3)

private def solV (β : ℝ) (z₀ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∑' k : ℕ, (picardV β z₀ (k + 1) t x - picardV β z₀ k t x)

private lemma picardV_sum_eq (β : ℝ) (z₀ : ℝ → ℝ → ℝ) (k : ℕ) (t x : ℝ) :
    (∑ j ∈ Finset.range k, (picardV β z₀ (j + 1) t x - picardV β z₀ j t x)) =
      picardV β z₀ k t x := by
  induction k with
  | zero => simp [picardV]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private lemma contrTime_spec {β Mz : ℝ} (hβ0 : 0 < β) (hMz : 1 ≤ Mz) :
    let L₀ := kernelConst β * 3
    let T₀ := min 1 (1 / (24 * L₀ * (Mz + 1) ^ 3))
    0 < T₀ ∧ T₀ ≤ 1 ∧
      T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3) ≤ 1 ∧
      T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2) ≤ 1 / 2 := by
  dsimp only
  have hK : 0 < kernelConst β := kernelConst_pos hβ0
  have hL : 0 < kernelConst β * 3 := by positivity
  have hM1 : 1 ≤ Mz + 1 := by linarith
  have hTpos : 0 < min 1 (1 / (24 * (kernelConst β * 3) * (Mz + 1) ^ 3)) :=
    lt_min zero_lt_one (by positivity)
  have hT1 : min 1 (1 / (24 * (kernelConst β * 3) * (Mz + 1) ^ 3)) ≤ 1 := min_le_left _ _
  have hT2 : min 1 (1 / (24 * (kernelConst β * 3) * (Mz + 1) ^ 3)) ≤
      1 / (24 * (kernelConst β * 3) * (Mz + 1) ^ 3) := min_le_right _ _
  set T₀ := min 1 (1 / (24 * (kernelConst β * 3) * (Mz + 1) ^ 3))
  have h12T : 1 + 2 * T₀ ≤ 3 := by linarith
  have hb1 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3) ≤ 1 := by
    calc T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3)
        ≤ (1 / (24 * (kernelConst β * 3) * (Mz + 1) ^ 3)) * (kernelConst β * 3) * (4 * (Mz + 1) ^ 3) := by
          gcongr
      _ = 1 / 6 := by field_simp [hL.ne', (show (0 : ℝ) < (Mz + 1) ^ 3 by positivity).ne']; ring
      _ ≤ 1 := by norm_num
  have hb2 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2) ≤ 1 / 2 := by
    have hpow : (Mz + 1) ^ 2 ≤ (Mz + 1) ^ 3 := by nlinarith
    calc T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2)
        ≤ (1 / (24 * (kernelConst β * 3) * (Mz + 1) ^ 3)) * (kernelConst β * 3) * (12 * (Mz + 1) ^ 3) := by
          gcongr
      _ = 1 / 2 := by field_simp [hL.ne', (show (0 : ℝ) < (Mz + 1) ^ 3 by positivity).ne']; ring
  exact ⟨hTpos, hT1, hb1, hb2⟩

private lemma picardV_invariants {β γ Mz T₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hMz : 1 ≤ Mz) (hT0 : 0 < T₀) (hT1 : T₀ ≤ 1)
    (hb1 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3) ≤ 1)
    {z₀ : ℝ → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z₀) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (hz_per : ∀ t ∈ Set.Icc (-1) 1, Function.Periodic (z₀ t) 1)
    (hz_H : ∀ t ∈ Set.Icc (-1) 1, IsHolderBound γ Mz (z₀ t)) (k : ℕ) :
    ContinuousOn (Function.uncurry (picardV β z₀ k)) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (-T₀) T₀, Function.Periodic (picardV β z₀ k t) 1) ∧
    (∀ t ∈ Set.Icc (-T₀) T₀, IsHolderBound γ 1 (picardV β z₀ k t)) := by
  have hsub : Set.Icc (-T₀) T₀ ⊆ Set.Icc (-1) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  induction k with
  | zero =>
      refine ⟨continuousOn_const, fun _ _ x => rfl, fun _ _ => IsHolderBound.zero zero_le_one⟩
  | succ k ih =>
      obtain ⟨hcont, hper, hH⟩ := ih
      have hz_sub : ContinuousOn (Function.uncurry z₀) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
        hz_cont.mono (Set.prod_mono hsub Set.Subset.rfl)
      have hFcont : ContinuousOn (Function.uncurry fun τ x => (z₀ τ x + picardV β z₀ k τ x) ^ 3)
          (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := (hz_sub.add hcont).pow 3
      have hFH : ∀ τ ∈ Set.Icc (-T₀) T₀,
          IsHolderBound γ (4 * (Mz + 1) ^ 3) (fun x => (z₀ τ x + picardV β z₀ k τ x) ^ 3) :=
        fun τ hτ => ((hz_H τ (hsub hτ)).add (hH τ hτ)).cube (by linarith)
      have hFper : ∀ τ ∈ Set.Icc (-T₀) T₀,
          Function.Periodic (fun x => (z₀ τ x + picardV β z₀ k τ x) ^ 3) 1 := fun τ hτ x => by
        dsimp only; rw [hz_per τ (hsub hτ) x, hper τ hτ x]
      refine ⟨duhamelOp_continuousOn hβ0 hβ1 hT0.le (by positivity) hFcont (fun τ hτ => (hFH τ hτ).1),
        fun t ht => duhamelOp_periodic β hT0.le hFper ht,
        fun t ht => (duhamelOp_holder hβ0 hβ1 hT0.le (by positivity) hFcont hFH ht).mono hb1⟩

private lemma picardV_step_holder {β γ Mz T₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hMz : 1 ≤ Mz) (hT0 : 0 < T₀) (hT1 : T₀ ≤ 1)
    (hb1 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3) ≤ 1)
    (hb2 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2) ≤ 1 / 2)
    {z₀ : ℝ → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z₀) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (hz_per : ∀ t ∈ Set.Icc (-1) 1, Function.Periodic (z₀ t) 1)
    (hz_H : ∀ t ∈ Set.Icc (-1) 1, IsHolderBound γ Mz (z₀ t)) (k : ℕ) :
    ∀ t ∈ Set.Icc (-T₀) T₀,
      IsHolderBound γ ((1 / 2 : ℝ) ^ k) (fun x => picardV β z₀ (k + 1) t x - picardV β z₀ k t x) := by
  have hsub : Set.Icc (-T₀) T₀ ⊆ Set.Icc (-1) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz_sub : ContinuousOn (Function.uncurry z₀) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
    hz_cont.mono (Set.prod_mono hsub Set.Subset.rfl)
  induction k with
  | zero =>
      intro t ht
      have h1 := (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H 1).2.2 t ht
      simpa [picardV] using h1
  | succ k ih =>
      intro t ht
      obtain ⟨hc1, hp1, hH1⟩ := picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H (k + 1)
      obtain ⟨hc0, hp0, hH0⟩ := picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k
      let F1 : ℝ → ℝ → ℝ := fun τ x => (z₀ τ x + picardV β z₀ (k + 1) τ x) ^ 3
      let F0 : ℝ → ℝ → ℝ := fun τ x => (z₀ τ x + picardV β z₀ k τ x) ^ 3
      have hF1c : ContinuousOn (Function.uncurry F1) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := (hz_sub.add hc1).pow 3
      have hF0c : ContinuousOn (Function.uncurry F0) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := (hz_sub.add hc0).pow 3
      have hF1p : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (F1 τ) 1 := fun τ hτ x => by
        dsimp [F1]; rw [hz_per τ (hsub hτ) x, hp1 τ hτ x]
      have hF0p : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (F0 τ) 1 := fun τ hτ x => by
        dsimp [F0]; rw [hz_per τ (hsub hτ) x, hp0 τ hτ x]
      have hF1H : ∀ τ ∈ Set.Icc (-T₀) T₀, IsHolderBound γ (4 * (Mz + 1) ^ 3) (F1 τ) :=
        fun τ hτ => ((hz_H τ (hsub hτ)).add (hH1 τ hτ)).cube (by linarith)
      have hF0H : ∀ τ ∈ Set.Icc (-T₀) T₀, IsHolderBound γ (4 * (Mz + 1) ^ 3) (F0 τ) :=
        fun τ hτ => ((hz_H τ (hsub hτ)).add (hH0 τ hτ)).cube (by linarith)
      have hdiff_H : ∀ τ ∈ Set.Icc (-T₀) T₀,
          IsHolderBound γ (12 * (Mz + 1) ^ 2 * (1 / 2 : ℝ) ^ k) (fun x => F1 τ x - F0 τ x) := by
        intro τ hτ
        have ha := (hz_H τ (hsub hτ)).add (hH1 τ hτ)
        have hb := (hz_H τ (hsub hτ)).add (hH0 τ hτ)
        have hab : IsHolderBound γ ((1 / 2 : ℝ) ^ k)
            (fun x => (z₀ τ x + picardV β z₀ (k + 1) τ x) - (z₀ τ x + picardV β z₀ k τ x)) := by
          have heq : (fun x => (z₀ τ x + picardV β z₀ (k + 1) τ x) - (z₀ τ x + picardV β z₀ k τ x)) =
              fun x => picardV β z₀ (k + 1) τ x - picardV β z₀ k τ x := by ext x; ring
          rw [heq]; exact ih τ hτ
        exact IsHolderBound.cube_sub (by linarith) (by positivity) ha hb hab
      have hfun_eq : (fun x => picardV β z₀ (k + 2) t x - picardV β z₀ (k + 1) t x) =
          duhamelOp β (fun τ x => F1 τ x - F0 τ x) t := by
        ext x
        exact (duhamelOp_sub hβ0 hβ1 hT0.le (by positivity) (by positivity) hF1c hF0c hF1p hF0p
          (fun τ hτ => (hF1H τ hτ).1) (fun τ hτ => (hF0H τ hτ).1) ht x).symm
      rw [hfun_eq]
      have hFdiff_c : ContinuousOn (Function.uncurry fun τ x => F1 τ x - F0 τ x)
          (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := hF1c.sub hF0c
      have hdh := duhamelOp_holder hβ0 hβ1 hT0.le (by positivity) hFdiff_c hdiff_H ht
      refine hdh.mono ?_
      have hrw : T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2 * (1 / 2 : ℝ) ^ k) =
          (T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2)) * (1 / 2 : ℝ) ^ k := by ring
      rw [hrw, pow_succ' (1 / 2 : ℝ) k]
      exact mul_le_mul_of_nonneg_right hb2 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)

private lemma solV_properties {β γ Mz T₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hMz : 1 ≤ Mz) (hT0 : 0 < T₀) (hT1 : T₀ ≤ 1)
    (hb1 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3) ≤ 1)
    (hb2 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2) ≤ 1 / 2)
    {z₀ : ℝ → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z₀) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (hz_per : ∀ t ∈ Set.Icc (-1) 1, Function.Periodic (z₀ t) 1)
    (hz_H : ∀ t ∈ Set.Icc (-1) 1, IsHolderBound γ Mz (z₀ t)) :
    ContinuousOn (Function.uncurry (solV β z₀)) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (-T₀) T₀, Function.Periodic (solV β z₀ t) 1) ∧
    (∀ t ∈ Set.Icc (-T₀) T₀, IsHolderBound γ 1 (solV β z₀ t)) ∧
    (∀ t ∈ Set.Icc (-T₀) T₀, ∀ x, Tendsto (fun k => picardV β z₀ k t x) atTop (𝓝 (solV β z₀ t x))) ∧
    (∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
      solV β z₀ t x = duhamelOp β (fun τ y => (z₀ τ y + solV β z₀ τ y) ^ 3) t x) := by
  have hsub : Set.Icc (-T₀) T₀ ⊆ Set.Icc (-1) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hstep := picardV_step_holder hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz_cont hz_per hz_H
  have hterm_cont : ∀ k : ℕ, ContinuousOn
      (fun p : ℝ × ℝ => picardV β z₀ (k + 1) p.1 p.2 - picardV β z₀ k p.1 p.2)
      (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := fun k =>
    (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H (k + 1)).1.sub
      (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).1
  have hsol_cont : ContinuousOn (Function.uncurry (solV β z₀)) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
    continuousOn_tsum hterm_cont hgeom fun k p hp => by
      rw [Real.norm_eq_abs]; exact (hstep k p.1 hp.1).1 p.2
  have hsol_tend : ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
      Tendsto (fun k => picardV β z₀ k t x) atTop (𝓝 (solV β z₀ t x)) := by
    intro t ht x
    have hsum : Summable (fun k : ℕ => picardV β z₀ (k + 1) t x - picardV β z₀ k t x) :=
      Summable.of_norm_bounded hgeom fun k => by rw [Real.norm_eq_abs]; exact (hstep k t ht).1 x
    have htend := hsum.hasSum.tendsto_sum_nat
    unfold solV
    simpa only [picardV_sum_eq] using htend
  have hsol_per : ∀ t ∈ Set.Icc (-T₀) T₀, Function.Periodic (solV β z₀ t) 1 := by
    intro t ht x
    unfold solV
    congr 1; ext k
    have hp1 := (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H (k + 1)).2.1 t ht x
    have hp0 := (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).2.1 t ht x
    rw [hp1, hp0]
  have hsol_H : ∀ t ∈ Set.Icc (-T₀) T₀, IsHolderBound γ 1 (solV β z₀ t) := by
    intro t ht
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · exact le_of_tendsto (hsol_tend t ht x).abs (Filter.Eventually.of_forall fun k =>
        (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).2.2 t ht |>.1 x)
    · exact le_of_tendsto ((hsol_tend t ht x).sub (hsol_tend t ht y)).abs (Filter.Eventually.of_forall fun k =>
        (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).2.2 t ht |>.2 x y)
  have hsol_eq : ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
      solV β z₀ t x = duhamelOp β (fun τ y => (z₀ τ y + solV β z₀ τ y) ^ 3) t x := by
    intro t ht x
    have hz_sub : ContinuousOn (Function.uncurry z₀) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
      hz_cont.mono (Set.prod_mono hsub Set.Subset.rfl)
    have hFsol_c : ContinuousOn (Function.uncurry fun τ y => (z₀ τ y + solV β z₀ τ y) ^ 3)
        (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := (hz_sub.add hsol_cont).pow 3
    have hFsol_p : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (fun y => (z₀ τ y + solV β z₀ τ y) ^ 3) 1 :=
      fun τ hτ y => by dsimp only; rw [hz_per τ (hsub hτ) y, hsol_per τ hτ y]
    have hFsol_H : ∀ τ ∈ Set.Icc (-T₀) T₀,
        IsHolderBound γ (4 * (Mz + 1) ^ 3) (fun y => (z₀ τ y + solV β z₀ τ y) ^ 3) :=
      fun τ hτ => ((hz_H τ (hsub hτ)).add (hsol_H τ hτ)).cube (by linarith)
    have htail : ∀ (k : ℕ) (τ : ℝ), τ ∈ Set.Icc (-T₀) T₀ → ∀ y,
        |picardV β z₀ k τ y - solV β z₀ τ y| ≤ 2 * (1 / 2 : ℝ) ^ k := by
      intro k τ hτ y
      have hdist : ∀ m : ℕ, |picardV β z₀ k τ y - picardV β z₀ (k + m) τ y| ≤ 2 * (1 / 2 : ℝ) ^ k := by
        intro m
        have htele : picardV β z₀ (k + m) τ y - picardV β z₀ k τ y =
            ∑ j ∈ Finset.range m, (picardV β z₀ (k + j + 1) τ y - picardV β z₀ (k + j) τ y) := by
          induction m with
          | zero => simp
          | succ m ihm =>
              rw [Finset.sum_range_succ, ← ihm, show k + (m + 1) = k + m + 1 by omega]
              ring
        rw [abs_sub_comm, htele]
        calc |∑ j ∈ Finset.range m, (picardV β z₀ (k + j + 1) τ y - picardV β z₀ (k + j) τ y)|
            ≤ ∑ j ∈ Finset.range m, |picardV β z₀ (k + j + 1) τ y - picardV β z₀ (k + j) τ y| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + j) :=
              Finset.sum_le_sum fun j _ => (hstep (k + j) τ hτ).1 y
          _ = (1 / 2 : ℝ) ^ k * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => pow_add _ _ _
          _ ≤ (1 / 2 : ℝ) ^ k * 2 := by
              gcongr
              have hgp := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) m
              rw [hgp]
              have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
              have hsimp : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ m) := by ring
              linarith
          _ = 2 * (1 / 2 : ℝ) ^ k := by ring
      have htend_m : Tendsto (fun m => |picardV β z₀ k τ y - picardV β z₀ (k + m) τ y|) atTop
          (𝓝 |picardV β z₀ k τ y - solV β z₀ τ y|) := by
        have hcomp : Tendsto (fun m => picardV β z₀ (k + m) τ y) atTop (𝓝 (solV β z₀ τ y)) := by
          have h1 := (hsol_tend τ hτ y).comp (tendsto_add_atTop_nat k)
          exact h1.congr fun m => by simp only [Function.comp_apply, add_comm]
        exact (tendsto_const_nhds.sub hcomp).abs
      exact le_of_tendsto htend_m (Filter.Eventually.of_forall hdist)
    have hduhamel_tend : Tendsto (fun k => picardV β z₀ (k + 1) t x) atTop
        (𝓝 (duhamelOp β (fun τ y => (z₀ τ y + solV β z₀ τ y) ^ 3) t x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h0) ε hε
      refine ⟨K, fun k hk => ?_⟩
      obtain ⟨hck, hpk, hHk⟩ := picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k
      let Fk : ℝ → ℝ → ℝ := fun τ y => (z₀ τ y + picardV β z₀ k τ y) ^ 3
      let Fs : ℝ → ℝ → ℝ := fun τ y => (z₀ τ y + solV β z₀ τ y) ^ 3
      have hFkc : ContinuousOn (Function.uncurry Fk) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := (hz_sub.add hck).pow 3
      have hFkp : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (Fk τ) 1 := fun τ hτ y => by
        dsimp [Fk]; rw [hz_per τ (hsub hτ) y, hpk τ hτ y]
      have hFkH : ∀ τ ∈ Set.Icc (-T₀) T₀, IsHolderBound γ (4 * (Mz + 1) ^ 3) (Fk τ) :=
        fun τ hτ => ((hz_H τ (hsub hτ)).add (hHk τ hτ)).cube (by linarith)
      have hdiff_b : ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y,
          |Fk τ y - Fs τ y| ≤ 12 * (Mz + 1) ^ 2 * (2 * (1 / 2 : ℝ) ^ k) := by
        intro τ hτ y
        have ha : |z₀ τ y + picardV β z₀ k τ y| ≤ Mz + 1 :=
          (abs_add_le _ _).trans (add_le_add ((hz_H τ (hsub hτ)).1 y) ((hHk τ hτ).1 y))
        have hb : |z₀ τ y + solV β z₀ τ y| ≤ Mz + 1 :=
          (abs_add_le _ _).trans (add_le_add ((hz_H τ (hsub hτ)).1 y) ((hsol_H τ hτ).1 y))
        have hfac : Fk τ y - Fs τ y = (picardV β z₀ k τ y - solV β z₀ τ y) *
            ((z₀ τ y + picardV β z₀ k τ y) ^ 2 +
              (z₀ τ y + picardV β z₀ k τ y) * (z₀ τ y + solV β z₀ τ y) +
              (z₀ τ y + solV β z₀ τ y) ^ 2) := by dsimp [Fk, Fs]; ring
        rw [hfac, abs_mul]
        have hq : |(z₀ τ y + picardV β z₀ k τ y) ^ 2 +
            (z₀ τ y + picardV β z₀ k τ y) * (z₀ τ y + solV β z₀ τ y) +
            (z₀ τ y + solV β z₀ τ y) ^ 2| ≤ 12 * (Mz + 1) ^ 2 := by
          have h1 : |(z₀ τ y + picardV β z₀ k τ y) ^ 2| ≤ (Mz + 1) ^ 2 := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
          have h2 : |(z₀ τ y + picardV β z₀ k τ y) * (z₀ τ y + solV β z₀ τ y)| ≤ (Mz + 1) ^ 2 := by
            rw [abs_mul]; nlinarith [abs_nonneg (z₀ τ y + picardV β z₀ k τ y), abs_nonneg (z₀ τ y + solV β z₀ τ y)]
          have h3 : |(z₀ τ y + solV β z₀ τ y) ^ 2| ≤ (Mz + 1) ^ 2 := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
          calc |(z₀ τ y + picardV β z₀ k τ y) ^ 2 +
                (z₀ τ y + picardV β z₀ k τ y) * (z₀ τ y + solV β z₀ τ y) +
                (z₀ τ y + solV β z₀ τ y) ^ 2|
              ≤ |(z₀ τ y + picardV β z₀ k τ y) ^ 2| +
                |(z₀ τ y + picardV β z₀ k τ y) * (z₀ τ y + solV β z₀ τ y)| +
                |(z₀ τ y + solV β z₀ τ y) ^ 2| := by
                  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ 3 * (Mz + 1) ^ 2 := by linarith
            _ ≤ 12 * (Mz + 1) ^ 2 := by nlinarith
        calc |picardV β z₀ k τ y - solV β z₀ τ y| *
              |(z₀ τ y + picardV β z₀ k τ y) ^ 2 +
                (z₀ τ y + picardV β z₀ k τ y) * (z₀ τ y + solV β z₀ τ y) +
                (z₀ τ y + solV β z₀ τ y) ^ 2|
            ≤ (2 * (1 / 2 : ℝ) ^ k) * (12 * (Mz + 1) ^ 2) :=
              mul_le_mul (htail k τ hτ y) hq (abs_nonneg _) (by positivity)
          _ = 12 * (Mz + 1) ^ 2 * (2 * (1 / 2 : ℝ) ^ k) := by ring
      rw [Real.dist_eq]
      have hsub_op := duhamelOp_sub hβ0 hβ1 hT0.le (by positivity) (by positivity) hFkc hFsol_c hFkp hFsol_p
        (fun τ hτ => (hFkH τ hτ).1) (fun τ hτ => (hFsol_H τ hτ).1) ht x
      change |duhamelOp β Fk t x - duhamelOp β Fs t x| < ε
      rw [← hsub_op]
      have hFdiff_c : ContinuousOn (Function.uncurry fun τ y => Fk τ y - Fs τ y)
          (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := hFkc.sub hFsol_c
      have hle := duhamelOp_abs_le hβ0 hβ1 hT0.le (by positivity) hFdiff_c hdiff_b ht x
      have hlt : (1 / 2 : ℝ) ^ k < ε := by
        have := hK k hk
        simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) ^ k by positivity)] using this
      calc |duhamelOp β (fun τ y => Fk τ y - Fs τ y) t x|
          ≤ T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2 * (2 * (1 / 2 : ℝ) ^ k)) := hle
        _ = (T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2)) * (2 * (1 / 2 : ℝ) ^ k) := by ring
        _ ≤ (1 / 2) * (2 * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_right hb2 (by positivity)
        _ = (1 / 2 : ℝ) ^ k := by ring
        _ < ε := hlt
    exact tendsto_nhds_unique ((hsol_tend t ht x).comp (tendsto_add_atTop_nat 1)) hduhamel_tend
  exact ⟨hsol_cont, hsol_per, hsol_H, hsol_tend, hsol_eq⟩

/-- C^γ Cauchy stability: `‖solV z₁ - solV z₂‖_{C^γ} ≤ ‖z₁ - z₂‖_{C^γ}`. -/
private lemma solV_diff_holder {β γ Mz T₀ δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hMz : 1 ≤ Mz) (hT0 : 0 < T₀) (hT1 : T₀ ≤ 1) (hδ : 0 ≤ δ)
    (hb1 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3) ≤ 1)
    (hb2 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2) ≤ 1 / 2)
    {z₁ z₂ : ℝ → ℝ → ℝ}
    (hz1_c : ContinuousOn (Function.uncurry z₁) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (hz2_c : ContinuousOn (Function.uncurry z₂) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (hz1_p : ∀ t ∈ Set.Icc (-1) 1, Function.Periodic (z₁ t) 1)
    (hz2_p : ∀ t ∈ Set.Icc (-1) 1, Function.Periodic (z₂ t) 1)
    (hz1_H : ∀ t ∈ Set.Icc (-1) 1, IsHolderBound γ Mz (z₁ t))
    (hz2_H : ∀ t ∈ Set.Icc (-1) 1, IsHolderBound γ Mz (z₂ t))
    (hz_diff : ∀ t ∈ Set.Icc (-T₀) T₀, IsHolderBound γ δ (fun x => z₁ t x - z₂ t x)) :
    ∀ t ∈ Set.Icc (-T₀) T₀, IsHolderBound γ δ (fun x => solV β z₁ t x - solV β z₂ t x) := by
  have hsub : Set.Icc (-T₀) T₀ ⊆ Set.Icc (-1) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz1_sub := hz1_c.mono (Set.prod_mono hsub Set.Subset.rfl)
  have hz2_sub := hz2_c.mono (Set.prod_mono hsub Set.Subset.rfl)
  have hpic : ∀ k : ℕ, ∀ t ∈ Set.Icc (-T₀) T₀,
      IsHolderBound γ δ (fun x => picardV β z₁ k t x - picardV β z₂ k t x) := by
    intro k
    induction k with
    | zero =>
        intro _ _; simpa [picardV] using IsHolderBound.zero hδ
    | succ k ih =>
        intro t ht
        obtain ⟨hc1, hp1, hH1⟩ := picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz1_c hz1_p hz1_H k
        obtain ⟨hc2, hp2, hH2⟩ := picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz2_c hz2_p hz2_H k
        let F1 : ℝ → ℝ → ℝ := fun τ x => (z₁ τ x + picardV β z₁ k τ x) ^ 3
        let F2 : ℝ → ℝ → ℝ := fun τ x => (z₂ τ x + picardV β z₂ k τ x) ^ 3
        have hF1c : ContinuousOn (Function.uncurry F1) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := (hz1_sub.add hc1).pow 3
        have hF2c : ContinuousOn (Function.uncurry F2) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := (hz2_sub.add hc2).pow 3
        have hF1p : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (F1 τ) 1 := fun τ hτ x => by
          dsimp [F1]; rw [hz1_p τ (hsub hτ) x, hp1 τ hτ x]
        have hF2p : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (F2 τ) 1 := fun τ hτ x => by
          dsimp [F2]; rw [hz2_p τ (hsub hτ) x, hp2 τ hτ x]
        have hF1H : ∀ τ ∈ Set.Icc (-T₀) T₀, IsHolderBound γ (4 * (Mz + 1) ^ 3) (F1 τ) :=
          fun τ hτ => ((hz1_H τ (hsub hτ)).add (hH1 τ hτ)).cube (by linarith)
        have hF2H : ∀ τ ∈ Set.Icc (-T₀) T₀, IsHolderBound γ (4 * (Mz + 1) ^ 3) (F2 τ) :=
          fun τ hτ => ((hz2_H τ (hsub hτ)).add (hH2 τ hτ)).cube (by linarith)
        have hdiff_H : ∀ τ ∈ Set.Icc (-T₀) T₀,
            IsHolderBound γ (12 * (Mz + 1) ^ 2 * (2 * δ)) (fun x => F1 τ x - F2 τ x) := by
          intro τ hτ
          have ha := (hz1_H τ (hsub hτ)).add (hH1 τ hτ)
          have hb := (hz2_H τ (hsub hτ)).add (hH2 τ hτ)
          have hab : IsHolderBound γ (2 * δ)
              (fun x => (z₁ τ x + picardV β z₁ k τ x) - (z₂ τ x + picardV β z₂ k τ x)) := by
            have heq : (fun x => (z₁ τ x + picardV β z₁ k τ x) - (z₂ τ x + picardV β z₂ k τ x)) =
                fun x => (z₁ τ x - z₂ τ x) + (picardV β z₁ k τ x - picardV β z₂ k τ x) := by ext x; ring
            rw [heq]
            have := (hz_diff τ hτ).add (ih τ hτ)
            rwa [show δ + δ = 2 * δ by ring] at this
          exact IsHolderBound.cube_sub (by linarith) (by positivity) ha hb hab
        have hfun_eq : (fun x => picardV β z₁ (k + 1) t x - picardV β z₂ (k + 1) t x) =
            duhamelOp β (fun τ x => F1 τ x - F2 τ x) t := by
          ext x
          exact (duhamelOp_sub hβ0 hβ1 hT0.le (by positivity) (by positivity) hF1c hF2c hF1p hF2p
            (fun τ hτ => (hF1H τ hτ).1) (fun τ hτ => (hF2H τ hτ).1) ht x).symm
        rw [hfun_eq]
        have hFdiff_c : ContinuousOn (Function.uncurry fun τ x => F1 τ x - F2 τ x)
            (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := hF1c.sub hF2c
        refine (duhamelOp_holder hβ0 hβ1 hT0.le (by positivity) hFdiff_c hdiff_H ht).mono ?_
        calc T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2 * (2 * δ))
            = (T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2)) * (2 * δ) := by ring
          _ ≤ (1 / 2) * (2 * δ) := mul_le_mul_of_nonneg_right hb2 (by positivity)
          _ = δ := by ring
  have ht1 := (solV_properties hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz1_c hz1_p hz1_H).2.2.2.1
  have ht2 := (solV_properties hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz2_c hz2_p hz2_H).2.2.2.1
  intro t ht
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · exact le_of_tendsto ((ht1 t ht x).sub (ht2 t ht x)).abs
      (Filter.Eventually.of_forall fun k => (hpic k t ht).1 x)
  · exact le_of_tendsto (((ht1 t ht x).sub (ht2 t ht x)).sub ((ht1 t ht y).sub (ht2 t ht y))).abs
      (Filter.Eventually.of_forall fun k => (hpic k t ht).2 x y)


/-! ### Part 3C: Spatial C^m bootstrap for fixed smooth periodic z₀ -/

private def lowerCubicDeriv (m : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
    if i = m ∨ j = m ∨ m - i - j = m then 0
    else ((m.choose i : ℝ) * ((m - i).choose j : ℝ)) *
      iteratedDeriv i u x * iteratedDeriv j u x * iteratedDeriv (m - i - j) u x

private lemma iteratedDeriv_cube_split {m : ℕ} (hm : 1 ≤ m) {u : ℝ → ℝ}
    (hu : ContDiff ℝ m u) (x : ℝ) :
    iteratedDeriv m (fun y => u y ^ 3) x =
      3 * u x ^ 2 * iteratedDeriv m u x + lowerCubicDeriv m u x := by
  have hcb : (fun y => u y ^ 3) = u * (fun y => u y * u y) := by ext y; simp [pow_three]
  rw [hcb, iteratedDeriv_mul (hu.contDiffAt) ((hu.mul hu).contDiffAt)]
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * iteratedDeriv i u x * iteratedDeriv (m - i) (fun y => u y * u y) x =
      ∑ j ∈ Finset.range (m - i + 1),
        ((m.choose i : ℝ) * ((m - i).choose j : ℝ)) *
          iteratedDeriv i u x * iteratedDeriv j u x * iteratedDeriv (m - i - j) u x := by
    intro i hi
    have hle : ((m - i : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast Nat.sub_le m i
    have heq2 : (fun y => u y * u y) = u * u := rfl
    rw [heq2, iteratedDeriv_mul (hu.contDiffAt.of_le hle) (hu.contDiffAt.of_le hle), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hinner]
  let T : ℕ → ℕ → ℝ := fun i j =>
    ((m.choose i : ℝ) * ((m - i).choose j : ℝ)) *
      iteratedDeriv i u x * iteratedDeriv j u x * iteratedDeriv (m - i - j) u x
  have hsplit : ∀ i ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.range (m - i + 1), T i j) =
      (∑ j ∈ Finset.range (m - i + 1), if i = m ∨ j = m ∨ m - i - j = m then T i j else 0) +
      (∑ j ∈ Finset.range (m - i + 1), if i = m ∨ j = m ∨ m - i - j = m then 0 else T i j) := by
    intro i _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  -- Evaluate the principal sum over i = m or j = m or m - i - j = m
  have hi_other : ∀ i ∈ Finset.range (m + 1), i ≠ 0 → i ≠ m →
      (∑ j ∈ Finset.range (m - i + 1), if i = m ∨ j = m ∨ m - i - j = m then T i j else 0) = 0 := by
    intro i hi hi0 him
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    have hfalse : ¬ (i = m ∨ j = m ∨ m - i - j = m) := by omega
    rw [if_neg hfalse]
  rw [← Finset.sum_subset (s₁ := {0, m}) (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
    (fun i hi hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hi_other i hi hnot.1 hnot.2)]
  rw [Finset.sum_pair (by omega)]
  have hm_sum : (∑ j ∈ Finset.range (m - m + 1), if m = m ∨ j = m ∨ m - m - j = m then T m j else 0) =
      u x ^ 2 * iteratedDeriv m u x := by
    rw [Nat.sub_self, zero_add, Finset.sum_range_one]
    simp only [true_or, ↓reduceIte, T, Nat.choose_self, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one, one_mul, iteratedDeriv_zero]
    ring
  have h0_sum : (∑ j ∈ Finset.range (m - 0 + 1), if 0 = m ∨ j = m ∨ m - 0 - j = m then T 0 j else 0) =
      2 * (u x ^ 2 * iteratedDeriv m u x) := by
    rw [Nat.sub_zero]
    rw [← Finset.sum_subset (s₁ := {0, m}) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
      (fun j hj hnot => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp only [Finset.mem_range] at hj
        have hfalse : ¬ (0 = m ∨ j = m ∨ m - j = m) := by omega
        rw [if_neg hfalse])]
    rw [Finset.sum_pair (by omega)]
    have h00 : (if 0 = m ∨ 0 = m ∨ m - 0 = m then T 0 0 else 0) = u x ^ 2 * iteratedDeriv m u x := by
      simp only [Nat.sub_zero, or_true, ↓reduceIte, T, Nat.choose_zero_right, Nat.cast_one,
        mul_one, one_mul, iteratedDeriv_zero]
      ring
    have h0m : (if 0 = m ∨ m = m ∨ m - m = m then T 0 m else 0) = u x ^ 2 * iteratedDeriv m u x := by
      simp only [true_or, or_true, ↓reduceIte, T, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self,
        Nat.sub_self, Nat.cast_one, one_mul, iteratedDeriv_zero]
      ring
    rw [h00, h0m]; ring
  rw [h0_sum, hm_sum]; ring

private lemma hasDerivAt_iteratedDeriv_of_contDiff {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1) f) (x : ℝ) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv' m x).hasDerivAt

private lemma contDiff_of_forall_hasDerivAt {m : ℕ} {f : ℝ → ℝ}
    (h0 : ContDiff ℝ m f)
    (hd : ∀ x, HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x)
    (hc : Continuous (iteratedDeriv (m + 1) f)) :
    ContDiff ℝ (m + 1) f := by
  induction m generalizing f with
  | zero =>
      simp only [Nat.cast_zero, zero_add]
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x => (hd x).differentiableAt, ?_⟩
      have heq : deriv f = iteratedDeriv 1 f := by
        ext x; rw [iteratedDeriv_one]
      rwa [heq]
  | succ m ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      have h0' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) f := by simpa [Nat.cast_succ] using h0
      refine ⟨(contDiff_succ_iff_deriv.mp h0').1, by simp, ?_⟩
      have hdm : ContDiff ℝ m (deriv f) := (contDiff_succ_iff_deriv.mp h0').2.2
      have hrew : ∀ k : ℕ, iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f := fun k =>
        (iteratedDeriv_succ' (n := k) (f := f)).symm
      apply ih hdm
      · intro x; rw [hrew m, hrew (m + 1)]; exact hd x
      · rw [hrew (m + 1)]; exact hc

private lemma iteratedDeriv_periodic {f : ℝ → ℝ} (hper : Function.Periodic f 1) (m : ℕ) :
    Function.Periodic (iteratedDeriv m f) 1 := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hper
  | succ m ih =>
      intro x
      rw [iteratedDeriv_succ]
      have heq : (fun y => iteratedDeriv m f (y + 1)) = iteratedDeriv m f := funext ih
      have hd := deriv_comp_add_const (iteratedDeriv m f) 1 x
      rw [heq] at hd
      exact hd.symm

set_option maxHeartbeats 800000 in
/-- Recursive spatial C^m invariance for `picardV` and `solV`. -/
private lemma picardV_spatial_bootstrap {β γ Mz T₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hMz : 1 ≤ Mz) (hT0 : 0 < T₀) (hT1 : T₀ ≤ 1)
    (hb1 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3) ≤ 1)
    (hb2 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2) ≤ 1 / 2)
    {z₀ : ℝ → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z₀) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (hz_per : ∀ t ∈ Set.Icc (-1) 1, Function.Periodic (z₀ t) 1)
    (hz_H : ∀ t ∈ Set.Icc (-1) 1, IsHolderBound γ Mz (z₀ t))
    (hz_smooth : ∀ m : ℕ,
      (∀ t ∈ Set.Icc (-1) 1, ContDiff ℝ m (z₀ t)) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (z₀ p.1) p.2) (Set.Icc (-1) 1 ×ˢ Set.univ) ∧
      ∃ Bz : ℝ, 0 ≤ Bz ∧ ∀ t ∈ Set.Icc (-1) 1, ∀ x, |iteratedDeriv m (z₀ t) x| ≤ Bz) :
    ∀ m : ℕ,
      (∀ k, ∀ t ∈ Set.Icc (-T₀) T₀, ContDiff ℝ m (picardV β z₀ k t)) ∧
      (∀ k, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (picardV β z₀ k p.1) p.2)
        (Set.Icc (-T₀) T₀ ×ˢ Set.univ)) ∧
      (∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
        (∀ k, ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x, |iteratedDeriv m (picardV β z₀ k t) x| ≤ B) ∧
        (∀ k, ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
          |iteratedDeriv m (picardV β z₀ (k + 1) t) x - iteratedDeriv m (picardV β z₀ k t) x| ≤
            C * (3 / 4 : ℝ) ^ k)) ∧
      (∀ t ∈ Set.Icc (-T₀) T₀, ContDiff ℝ m (solV β z₀ t)) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (solV β z₀ p.1) p.2)
        (Set.Icc (-T₀) T₀ ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
        Tendsto (fun k => iteratedDeriv m (picardV β z₀ k t) x) atTop
          (𝓝 (iteratedDeriv m (solV β z₀ t) x))) := by
  have hsub : Set.Icc (-T₀) T₀ ⊆ Set.Icc (-1) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsol_base := solV_properties hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz_cont hz_per hz_H
  -- Strong induction on m
  intro m
  induction m using Nat.strong_induction_on with
  | h m IH =>
      rcases m with _ | m'
      · -- Base case m = 0
        refine ⟨fun k t ht => contDiff_zero.mpr (by
            have hc := (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).1
            exact show Continuous (Function.uncurry (picardV β z₀ k) ∘ fun x : ℝ => (t, x)) from
              hc.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, trivial⟩),
          fun k => ((picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).1).congr fun p _ => by
            simp [iteratedDeriv_zero, Function.uncurry],
          ⟨1, 1, zero_le_one, zero_le_one,
            fun k t ht x => by
              simpa [iteratedDeriv_zero] using
                (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).2.2 t ht |>.1 x,
            fun k t ht x => by
              simp only [iteratedDeriv_zero, one_mul]
              have hs := (picardV_step_holder hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz_cont hz_per hz_H k t ht).1 x
              exact hs.trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) k)⟩,
          fun t ht => contDiff_zero.mpr (show Continuous (Function.uncurry (solV β z₀) ∘ fun x : ℝ => (t, x)) from
            hsol_base.1.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, trivial⟩),
          hsol_base.1.congr fun p _ => by simp [iteratedDeriv_zero, Function.uncurry],
          fun t ht x => by simpa [iteratedDeriv_zero] using hsol_base.2.2.2.1 t ht x⟩
      · -- Inductive step m = m' + 1 ≥ 1
        set m := m' + 1
        have hm1 : 1 ≤ m := Nat.succ_pos m'
        have hprev := IH m' (Nat.lt_succ_self m')
        -- First establish that `iteratedDeriv m (picardV (k+1) t) = duhamelOp (iteratedDeriv m (u_k^3)) t`
        -- and `ContDiff ℝ m (picardV k t)` by induction on `k`, simultaneously getting continuity,
        -- uniform bound `B`, and geometric Cauchy bound `C * (3/4)^k`.
        -- Collect uniform bounds and Cauchy constants for all r < m:
        have hlower_bound : ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧
            (∀ k, ContinuousOn (fun p : ℝ × ℝ =>
              lowerCubicDeriv m (fun y => z₀ p.1 y + picardV β z₀ k p.1 y) p.2)
              (Set.Icc (-T₀) T₀ ×ˢ Set.univ)) ∧
            (∀ k, ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
              |lowerCubicDeriv m (fun y => z₀ t y + picardV β z₀ k t y) x| ≤ A) ∧
            (∀ k, ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
              |lowerCubicDeriv m (fun y => z₀ t y + picardV β z₀ (k + 1) t y) x -
               lowerCubicDeriv m (fun y => z₀ t y + picardV β z₀ k t y) x| ≤ L * (3 / 4 : ℝ) ^ k) := by
          -- Bound each derivative order r < m uniformly in k and with Cauchy rate (3/4)^k
          have hchoose : ∀ r : ℕ, r < m →
              ∃ Br Cr : ℝ, 0 ≤ Br ∧ 0 ≤ Cr ∧
                (∀ k, ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
                  |iteratedDeriv r (fun y => z₀ t y + picardV β z₀ k t y) x| ≤ Br) ∧
                (∀ k, ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
                  |iteratedDeriv r (fun y => z₀ t y + picardV β z₀ (k + 1) t y) x -
                   iteratedDeriv r (fun y => z₀ t y + picardV β z₀ k t y) x| ≤ Cr * (3 / 4 : ℝ) ^ k) := by
            intro r hr
            obtain ⟨hrc, _, ⟨Bv, Cv, hBv, hCv, hvb, hvd⟩, _, _, _⟩ := IH r hr
            obtain ⟨hzr, _, ⟨Bz, hBz, hzb⟩⟩ := hz_smooth r
            refine ⟨Bz + Bv, Cv, by positivity, hCv, fun k t ht x => ?_, fun k t ht x => ?_⟩
            · have hadd : iteratedDeriv r (fun y => z₀ t y + picardV β z₀ k t y) x =
                  iteratedDeriv r (z₀ t) x + iteratedDeriv r (picardV β z₀ k t) x :=
                iteratedDeriv_add (hzr t (hsub ht)).contDiffAt (hrc k t ht).contDiffAt
              rw [hadd]
              exact (abs_add_le _ _).trans (add_le_add (hzb t (hsub ht) x) (hvb k t ht x))
            · have h1 : iteratedDeriv r (fun y => z₀ t y + picardV β z₀ (k + 1) t y) x =
                  iteratedDeriv r (z₀ t) x + iteratedDeriv r (picardV β z₀ (k + 1) t) x :=
                iteratedDeriv_add (hzr t (hsub ht)).contDiffAt (hrc (k + 1) t ht).contDiffAt
              have h0 : iteratedDeriv r (fun y => z₀ t y + picardV β z₀ k t y) x =
                  iteratedDeriv r (z₀ t) x + iteratedDeriv r (picardV β z₀ k t) x :=
                iteratedDeriv_add (hzr t (hsub ht)).contDiffAt (hrc k t ht).contDiffAt
              rw [h1, h0]
              have : (iteratedDeriv r (z₀ t) x + iteratedDeriv r (picardV β z₀ (k + 1) t) x) -
                  (iteratedDeriv r (z₀ t) x + iteratedDeriv r (picardV β z₀ k t) x) =
                  iteratedDeriv r (picardV β z₀ (k + 1) t) x - iteratedDeriv r (picardV β z₀ k t) x := by ring
              rw [this]; exact hvd k t ht x
          choose Br Cr hBr hCr hrb hrd using hchoose
          let Mmax : ℝ := ∑ r ∈ Finset.range m, (if hr : r < m then Br r hr else 0)
          let Cmax : ℝ := ∑ r ∈ Finset.range m, (if hr : r < m then Cr r hr else 0)
          have hMmax : 0 ≤ Mmax := Finset.sum_nonneg fun r _ => by split_ifs with hr; exact hBr r hr; exact le_rfl
          have hCmax : 0 ≤ Cmax := Finset.sum_nonneg fun r _ => by split_ifs with hr; exact hCr r hr; exact le_rfl
          have hrb_le : ∀ r (hr : r < m) k t, t ∈ Set.Icc (-T₀) T₀ → ∀ x,
              |iteratedDeriv r (fun y => z₀ t y + picardV β z₀ k t y) x| ≤ Mmax := by
            intro r hr k t ht x
            refine (hrb r hr k t ht x).trans ?_
            have hmem : r ∈ Finset.range m := Finset.mem_range.mpr hr
            have := Finset.single_le_sum (f := fun s => if hs : s < m then Br s hs else 0)
              (fun s _ => by split_ifs with hs; exact hBr s hs; exact le_rfl) hmem
            simpa [Mmax, hr] using this
          have hrd_le : ∀ r (hr : r < m) k t, t ∈ Set.Icc (-T₀) T₀ → ∀ x,
              |iteratedDeriv r (fun y => z₀ t y + picardV β z₀ (k + 1) t y) x -
               iteratedDeriv r (fun y => z₀ t y + picardV β z₀ k t y) x| ≤ Cmax * (3 / 4 : ℝ) ^ k := by
            intro r hr k t ht x
            refine (hrd r hr k t ht x).trans ?_
            have hmem : r ∈ Finset.range m := Finset.mem_range.mpr hr
            have hle := Finset.single_le_sum (f := fun s => if hs : s < m then Cr s hs else 0)
              (fun s _ => by split_ifs with hs; exact hCr s hs; exact le_rfl) hmem
            simp only [hr, ↓reduceDIte] at hle
            exact mul_le_mul_of_nonneg_right hle (by positivity)
          let Wsum : ℝ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
            ((m.choose i : ℝ) * ((m - i).choose j : ℝ))
          have hWsum : 0 ≤ Wsum := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
          refine ⟨Wsum * Mmax ^ 3, Wsum * (3 * Mmax ^ 2 * Cmax), by positivity, by positivity, ?_, ?_, ?_⟩
          · -- Continuity of `lowerCubicDeriv`
            intro k
            unfold lowerCubicDeriv
            refine continuousOn_finsetSum _ fun i hi => continuousOn_finsetSum _ fun j hj => ?_
            split_ifs with hskip
            · exact continuousOn_const
            · simp only [Finset.mem_range] at hi hj
              have hi' : i < m := by omega
              have hj' : j < m := by omega
              have hl' : m - i - j < m := by omega
              have hcont_r : ∀ r (hr : r < m), ContinuousOn
                  (fun p : ℝ × ℝ => iteratedDeriv r (fun y => z₀ p.1 y + picardV β z₀ k p.1 y) p.2)
                  (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := by
                intro r hr
                have h1 := (hz_smooth r).2.1.mono (Set.prod_mono hsub Set.Subset.rfl)
                have h2 := (IH r hr).2.1 k
                have heq : Set.EqOn
                    (fun p : ℝ × ℝ => iteratedDeriv r (fun y => z₀ p.1 y + picardV β z₀ k p.1 y) p.2)
                    (fun p : ℝ × ℝ => iteratedDeriv r (z₀ p.1) p.2 + iteratedDeriv r (picardV β z₀ k p.1) p.2)
                    (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := fun p hp =>
                  iteratedDeriv_add ((hz_smooth r).1 p.1 (hsub hp.1)).contDiffAt
                    ((IH r hr).1 k p.1 hp.1).contDiffAt
                exact (h1.add h2).congr heq
              exact (((continuousOn_const.mul (hcont_r i hi')).mul (hcont_r j hj')).mul
                (hcont_r (m - i - j) hl'))
          · -- Uniform bound on `lowerCubicDeriv`
            intro k t ht x
            unfold lowerCubicDeriv
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ i ∈ Finset.range (m + 1), |∑ j ∈ Finset.range (m - i + 1), _|
                ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
                    ((m.choose i : ℝ) * ((m - i).choose j : ℝ)) * Mmax ^ 3 := by
                  refine Finset.sum_le_sum fun i hi => (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun j hj => ?_)
                  split_ifs with hskip
                  · rw [abs_zero]; positivity
                  · simp only [Finset.mem_range] at hi hj
                    have hi' : i < m := by omega
                    have hj' : j < m := by omega
                    have hl' : m - i - j < m := by omega
                    have hci : 0 ≤ (m.choose i : ℝ) * ((m - i).choose j : ℝ) := by positivity
                    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hci]
                    have b1 := hrb_le i hi' k t ht x
                    have b2 := hrb_le j hj' k t ht x
                    have b3 := hrb_le (m - i - j) hl' k t ht x
                    have h3 : |iteratedDeriv i (fun y => z₀ t y + picardV β z₀ k t y) x| *
                        |iteratedDeriv j (fun y => z₀ t y + picardV β z₀ k t y) x| *
                        |iteratedDeriv (m - i - j) (fun y => z₀ t y + picardV β z₀ k t y) x| ≤ Mmax ^ 3 := by
                      have h12 : |iteratedDeriv i (fun y => z₀ t y + picardV β z₀ k t y) x| *
                          |iteratedDeriv j (fun y => z₀ t y + picardV β z₀ k t y) x| ≤ Mmax * Mmax :=
                        mul_le_mul b1 b2 (abs_nonneg _) hMmax
                      calc _ ≤ (Mmax * Mmax) * Mmax := mul_le_mul h12 b3 (abs_nonneg _) (by positivity)
                        _ = Mmax ^ 3 := by ring
                    have hmul := mul_le_mul_of_nonneg_left h3 hci
                    linarith
              _ = Wsum * Mmax ^ 3 := by
                  simp_rw [← Finset.sum_mul]; rfl
          · -- Cauchy bound on `lowerCubicDeriv`
            intro k t ht x
            unfold lowerCubicDeriv
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ i ∈ Finset.range (m + 1), |_|
                ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
                    ((m.choose i : ℝ) * ((m - i).choose j : ℝ)) * (3 * Mmax ^ 2 * Cmax * (3 / 4 : ℝ) ^ k) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  rw [← Finset.sum_sub_distrib]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
                  split_ifs with hskip
                  · rw [sub_self, abs_zero]; positivity
                  · simp only [Finset.mem_range] at hi hj
                    have hi' : i < m := by omega
                    have hj' : j < m := by omega
                    have hl' : m - i - j < m := by omega
                    set w : ℝ := (m.choose i : ℝ) * ((m - i).choose j : ℝ)
                    have hw : 0 ≤ w := by positivity
                    set a1 := iteratedDeriv i (fun y => z₀ t y + picardV β z₀ (k + 1) t y) x
                    set b1 := iteratedDeriv j (fun y => z₀ t y + picardV β z₀ (k + 1) t y) x
                    set c1 := iteratedDeriv (m - i - j) (fun y => z₀ t y + picardV β z₀ (k + 1) t y) x
                    set a0 := iteratedDeriv i (fun y => z₀ t y + picardV β z₀ k t y) x
                    set b0 := iteratedDeriv j (fun y => z₀ t y + picardV β z₀ k t y) x
                    set c0 := iteratedDeriv (m - i - j) (fun y => z₀ t y + picardV β z₀ k t y) x
                    have htel : w * a1 * b1 * c1 - w * a0 * b0 * c0 =
                        w * ((a1 - a0) * b1 * c1 + a0 * (b1 - b0) * c1 + a0 * b0 * (c1 - c0)) := by ring
                    rw [htel, abs_mul, abs_of_nonneg hw]
                    refine mul_le_mul_of_nonneg_left ?_ hw
                    have ha1 := hrb_le i hi' (k + 1) t ht x
                    have hb1' := hrb_le j hj' (k + 1) t ht x
                    have hc1' := hrb_le (m - i - j) hl' (k + 1) t ht x
                    have ha0 := hrb_le i hi' k t ht x
                    have hb0' := hrb_le j hj' k t ht x
                    have hda := hrd_le i hi' k t ht x
                    have hdb := hrd_le j hj' k t ht x
                    have hdc := hrd_le (m - i - j) hl' k t ht x
                    have ht1 : |(a1 - a0) * b1 * c1| ≤ Cmax * (3 / 4 : ℝ) ^ k * Mmax ^ 2 := by
                      rw [abs_mul, abs_mul]
                      have hbc : |b1| * |c1| ≤ Mmax ^ 2 := by
                        rw [sq]; exact mul_le_mul hb1' hc1' (abs_nonneg _) hMmax
                      have := mul_le_mul hda hbc (by positivity) (by positivity)
                      linarith
                    have ht2 : |a0 * (b1 - b0) * c1| ≤ Cmax * (3 / 4 : ℝ) ^ k * Mmax ^ 2 := by
                      rw [abs_mul, abs_mul]
                      have hac : |a0| * |c1| ≤ Mmax ^ 2 := by
                        rw [sq]; exact mul_le_mul ha0 hc1' (abs_nonneg _) hMmax
                      have := mul_le_mul hdb hac (by positivity) (by positivity)
                      linarith
                    have ht3 : |a0 * b0 * (c1 - c0)| ≤ Cmax * (3 / 4 : ℝ) ^ k * Mmax ^ 2 := by
                      rw [abs_mul, abs_mul]
                      have hab : |a0| * |b0| ≤ Mmax ^ 2 := by
                        rw [sq]; exact mul_le_mul ha0 hb0' (abs_nonneg _) hMmax
                      have := mul_le_mul hab hdc (abs_nonneg _) (by positivity)
                      linarith
                    calc |(a1 - a0) * b1 * c1 + a0 * (b1 - b0) * c1 + a0 * b0 * (c1 - c0)|
                        ≤ |(a1 - a0) * b1 * c1| + |a0 * (b1 - b0) * c1| + |a0 * b0 * (c1 - c0)| :=
                          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
                      _ ≤ 3 * Mmax ^ 2 * Cmax * (3 / 4 : ℝ) ^ k := by linarith
              _ = Wsum * (3 * Mmax ^ 2 * Cmax) * (3 / 4 : ℝ) ^ k := by
                  simp_rw [← Finset.sum_mul]; ring
        obtain ⟨A, L, hA0, hL0, hl_cont, hl_bound, hl_cauchy⟩ := hlower_bound
        obtain ⟨hz_m_cd, hz_m_cont, ⟨Bzm, hBzm0, hzm_b⟩⟩ := hz_smooth m
        -- Define uniform bound B and Cauchy constant C for order m
        set K₀ := T₀ * (kernelConst β * (1 + 2 * T₀))
        have hK0_nn : 0 ≤ K₀ := by have := (kernelConst_pos hβ0).le; positivity
        have hK_contr : K₀ * (3 * (Mz + 1) ^ 2) ≤ 1 / 4 := by
          have : 3 * (Mz + 1) ^ 2 = (1 / 4) * (12 * (Mz + 1) ^ 2) := by ring
          linarith [hb2]
        set B : ℝ := 2 * K₀ * (3 * (Mz + 1) ^ 2 * Bzm + A)
        have hB0 : 0 ≤ B := by positivity
        -- Helper: for any k, if `picardV k` is `ContDiff ℝ m` with continuous & bounded `m`-th deriv,
        -- then `picardV (k + 1)` is `ContDiff ℝ m` with `iteratedDeriv m (picardV (k+1) t) = duhamelOp (iteratedDeriv m (u_k^3)) t`.
        have hstep_deriv : ∀ (k : ℕ),
            (∀ t ∈ Set.Icc (-T₀) T₀, ContDiff ℝ m (picardV β z₀ k t)) →
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (picardV β z₀ k p.1) p.2)
              (Set.Icc (-T₀) T₀ ×ˢ Set.univ) →
            (∀ t ∈ Set.Icc (-T₀) T₀, ∀ x, |iteratedDeriv m (picardV β z₀ k t) x| ≤ B) →
            (∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
              HasDerivAt (iteratedDeriv m' (picardV β z₀ (k + 1) t))
                (duhamelOp β (fun τ y => iteratedDeriv m (fun w => (z₀ τ w + picardV β z₀ k τ w) ^ 3) y) t x) x) ∧
            (∀ t ∈ Set.Icc (-T₀) T₀, ContDiff ℝ m (picardV β z₀ (k + 1) t)) ∧
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (picardV β z₀ (k + 1) p.1) p.2)
              (Set.Icc (-T₀) T₀ ×ˢ Set.univ) ∧
            (∀ t ∈ Set.Icc (-T₀) T₀, ∀ x, |iteratedDeriv m (picardV β z₀ (k + 1) t) x| ≤ B) := by
          intro k hk_cd hk_cont hk_b
          let u_k : ℝ → ℝ → ℝ := fun τ y => z₀ τ y + picardV β z₀ k τ y
          let G : ℝ → ℝ → ℝ := fun τ y => iteratedDeriv m' (fun w => u_k τ w ^ 3) y
          let G' : ℝ → ℝ → ℝ := fun τ y => iteratedDeriv m (fun w => u_k τ w ^ 3) y
          have hu_cd : ∀ τ ∈ Set.Icc (-T₀) T₀, ContDiff ℝ m (u_k τ) := fun τ hτ =>
            (hz_m_cd τ (hsub hτ)).add (hk_cd τ hτ)
          have hu_per : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (u_k τ) 1 := fun τ hτ x => by
            dsimp [u_k]
            rw [hz_per τ (hsub hτ) x,
              (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).2.1 τ hτ x]
          have hG'_eq : ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y,
              G' τ y = 3 * u_k τ y ^ 2 * (iteratedDeriv m (z₀ τ) y + iteratedDeriv m (picardV β z₀ k τ) y) +
                lowerCubicDeriv m (u_k τ) y := by
            intro τ hτ y
            dsimp [G']
            rw [iteratedDeriv_cube_split hm1 (hu_cd τ hτ) y]
            have hadd_u : iteratedDeriv m (u_k τ) y = iteratedDeriv m (z₀ τ) y + iteratedDeriv m (picardV β z₀ k τ) y :=
              iteratedDeriv_fun_add (hz_m_cd τ (hsub hτ)).contDiffAt (hk_cd τ hτ).contDiffAt
            rw [hadd_u]
          have hu_cont : ContinuousOn (Function.uncurry u_k) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
            (hz_cont.mono (Set.prod_mono hsub Set.Subset.rfl)).add
              (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).1
          have hG'_cont : ContinuousOn (Function.uncurry G') (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := by
            have hz_c := hz_m_cont.mono (Set.prod_mono hsub Set.Subset.rfl)
            have h1 := (((continuousOn_const (c := (3 : ℝ))).mul (hu_cont.pow 2)).mul (hz_c.add hk_cont)).add (hl_cont k)
            exact h1.congr fun p hp => hG'_eq p.1 hp.1 p.2
          have hG'_bound : ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y,
              |G' τ y| ≤ 3 * (Mz + 1) ^ 2 * (Bzm + B) + A := by
            intro τ hτ y
            rw [hG'_eq τ hτ y]
            have hub : |u_k τ y| ≤ Mz + 1 :=
              (abs_add_le _ _).trans (add_le_add ((hz_H τ (hsub hτ)).1 y)
                ((picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).2.2 τ hτ |>.1 y))
            have husq : |u_k τ y ^ 2| ≤ (Mz + 1) ^ 2 := by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hub 2
            have hdm : |iteratedDeriv m (z₀ τ) y + iteratedDeriv m (picardV β z₀ k τ) y| ≤ Bzm + B :=
              (abs_add_le _ _).trans (add_le_add (hzm_b τ (hsub hτ) y) (hk_b τ hτ y))
            have h1 : |3 * u_k τ y ^ 2 * (iteratedDeriv m (z₀ τ) y + iteratedDeriv m (picardV β z₀ k τ) y)| ≤
                3 * (Mz + 1) ^ 2 * (Bzm + B) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              have h3 := mul_le_mul_of_nonneg_left husq (by norm_num : (0 : ℝ) ≤ 3)
              exact mul_le_mul h3 hdm (abs_nonneg _) (by positivity)
            exact (abs_add_le _ _).trans (add_le_add h1 (hl_bound k τ hτ y))
          have hG'_per : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (G' τ) 1 := fun τ hτ =>
            iteratedDeriv_periodic (fun y => by rw [hu_per τ hτ y]) m
          have hG_per : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (G τ) 1 := fun τ hτ =>
            iteratedDeriv_periodic (fun y => by rw [hu_per τ hτ y]) m'
          -- Show `iteratedDeriv m' (picardV (k + 1) t) = duhamelOp β G t` and `G` is continuous & bounded
          have hG_cont_bound : ContinuousOn (Function.uncurry G) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) ∧
              (∃ MG : ℝ, 0 ≤ MG ∧ ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y, |G τ y| ≤ MG) ∧
              (∀ t ∈ Set.Icc (-T₀) T₀, iteratedDeriv m' (picardV β z₀ (k + 1) t) = duhamelOp β G t) := by
            -- Prove `∀ r ≤ m', ContinuousOn ... ∧ bounded ∧ iteratedDeriv r (picardV (k+1) t) = duhamelOp (iteratedDeriv r (u_k^3)) t`
            have hrec : ∀ r : ℕ, r ≤ m' →
                ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv r (fun w => u_k p.1 w ^ 3) p.2)
                  (Set.Icc (-T₀) T₀ ×ˢ Set.univ) ∧
                (∃ Mr : ℝ, 0 ≤ Mr ∧ ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y,
                  |iteratedDeriv r (fun w => u_k τ w ^ 3) y| ≤ Mr) ∧
                (∀ t ∈ Set.Icc (-T₀) T₀,
                  iteratedDeriv r (picardV β z₀ (k + 1) t) =
                    duhamelOp β (fun τ y => iteratedDeriv r (fun w => u_k τ w ^ 3) y) t) := by
              intro r hr
              induction r with
              | zero =>
                  refine ⟨(hu_cont.pow 3).congr fun p _ => by simp [iteratedDeriv_zero, Function.uncurry],
                    ⟨(Mz + 1) ^ 3, by positivity, fun τ hτ y => by
                      simp only [iteratedDeriv_zero, abs_pow]
                      have hub : |u_k τ y| ≤ Mz + 1 :=
                        (abs_add_le _ _).trans (add_le_add ((hz_H τ (hsub hτ)).1 y)
                          ((picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).2.2 τ hτ |>.1 y))
                      exact pow_le_pow_left₀ (abs_nonneg _) hub 3⟩,
                    fun t _ => by ext x; simp [iteratedDeriv_zero, picardV, u_k]⟩
              | succ r ihr =>
                  obtain ⟨hrc_prev, ⟨Mr_prev, hMr_prev0, hMr_prev⟩, heq_prev⟩ := ihr (Nat.le_of_succ_le hr)
                  have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
                  have hle_m : ((r + 1 : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast (show r + 1 ≤ m by omega)
                  have hr_lt : r + 1 < m := by omega
                  -- Continuity and bound for order r + 1 via iteratedDeriv_cube_split
                  have hsplit_r : ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y,
                      iteratedDeriv (r + 1) (fun w => u_k τ w ^ 3) y =
                        3 * u_k τ y ^ 2 * (iteratedDeriv (r + 1) (z₀ τ) y + iteratedDeriv (r + 1) (picardV β z₀ k τ) y) +
                        lowerCubicDeriv (r + 1) (u_k τ) y := by
                    intro τ hτ y
                    rw [iteratedDeriv_cube_split hr1 ((hu_cd τ hτ).of_le hle_m) y]
                    have hadd_r : iteratedDeriv (r + 1) (u_k τ) y =
                        iteratedDeriv (r + 1) (z₀ τ) y + iteratedDeriv (r + 1) (picardV β z₀ k τ) y :=
                      iteratedDeriv_fun_add ((hz_smooth (r + 1)).1 τ (hsub hτ)).contDiffAt
                        ((IH (r + 1) hr_lt).1 k τ hτ).contDiffAt
                    rw [hadd_r]
                  have hcont_lower_r : ContinuousOn
                      (fun p : ℝ × ℝ => lowerCubicDeriv (r + 1) (u_k p.1) p.2)
                      (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := by
                    unfold lowerCubicDeriv
                    refine continuousOn_finsetSum _ fun i hi => continuousOn_finsetSum _ fun j hj => ?_
                    split_ifs with hskip
                    · exact continuousOn_const
                    · simp only [Finset.mem_range] at hi hj
                      have hcs : ∀ s (hs : s < m), ContinuousOn
                          (fun p : ℝ × ℝ => iteratedDeriv s (u_k p.1) p.2)
                          (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := by
                        intro s hs
                        have h1 := (hz_smooth s).2.1.mono (Set.prod_mono hsub Set.Subset.rfl)
                        have h2 := (IH s hs).2.1 k
                        exact (h1.add h2).congr fun p hp =>
                          iteratedDeriv_fun_add ((hz_smooth s).1 p.1 (hsub hp.1)).contDiffAt
                            ((IH s hs).1 k p.1 hp.1).contDiffAt
                      exact (((continuousOn_const.mul (hcs i (by omega))).mul (hcs j (by omega))).mul
                        (hcs (r + 1 - i - j) (by omega)))
                  have hcont_r : ContinuousOn
                      (fun p : ℝ × ℝ => iteratedDeriv (r + 1) (fun w => u_k p.1 w ^ 3) p.2)
                      (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := by
                    have h1 := (hz_smooth (r + 1)).2.1.mono (Set.prod_mono hsub Set.Subset.rfl)
                    have h2 := (IH (r + 1) hr_lt).2.1 k
                    exact ((((continuousOn_const (c := (3 : ℝ))).mul (hu_cont.pow 2)).mul (h1.add h2)).add hcont_lower_r).congr
                      fun p hp => hsplit_r p.1 hp.1 p.2
                  -- Bound via compactness of `[-T₀, T₀] × [0, 1]` and periodicity!
                  have hMr : ∃ Mr : ℝ, 0 ≤ Mr ∧ ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y,
                      |iteratedDeriv (r + 1) (fun w => u_k τ w ^ 3) y| ≤ Mr := by
                    obtain ⟨M0, hM0⟩ := ((isCompact_Icc (a := (-T₀ : ℝ)) (b := T₀)).prod
                      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
                      (hcont_r.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))
                    refine ⟨max M0 0, le_max_right _ _, fun τ hτ y => ?_⟩
                    have hper_r : Function.Periodic (iteratedDeriv (r + 1) (fun w => u_k τ w ^ 3)) 1 :=
                      iteratedDeriv_periodic (fun w => by rw [hu_per τ hτ w]) (r + 1)
                    have hfrac : Int.fract y ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
                    have hfy : iteratedDeriv (r + 1) (fun w => u_k τ w ^ 3) y =
                        iteratedDeriv (r + 1) (fun w => u_k τ w ^ 3) (Int.fract y) := by
                      have hy : y = Int.fract y + (⌊y⌋ : ℤ) • (1 : ℝ) := by
                        rw [Int.fract, zsmul_eq_mul, mul_one]; ring
                      have h1 := hper_r.zsmul ⌊y⌋ (Int.fract y)
                      rwa [← hy] at h1
                    rw [hfy]
                    have hb0 := hM0 (τ, Int.fract y) ⟨hτ, hfrac⟩
                    exact (show |iteratedDeriv (r + 1) (fun w => u_k τ w ^ 3) (Int.fract y)| ≤ M0 by
                      simpa [Real.norm_eq_abs] using hb0).trans (le_max_left _ _)
                  obtain ⟨Mr, hMr0, hMr_b⟩ := hMr
                  refine ⟨hcont_r, ⟨Mr, hMr0, hMr_b⟩, fun t ht => ?_⟩
                  ext x
                  rw [iteratedDeriv_succ, heq_prev t ht]
                  have hrc_prev' : ContinuousOn (Function.uncurry fun τ y => iteratedDeriv r (fun w => u_k τ w ^ 3) y)
                      (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := hrc_prev
                  have hcont_r' : ContinuousOn (Function.uncurry fun τ y => iteratedDeriv (r + 1) (fun w => u_k τ w ^ 3) y)
                      (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := hcont_r
                  have hd := hasDerivAt_duhamelOp hβ0 hβ1 hT0.le hMr_prev0 hMr0 hrc_prev' hcont_r'
                    (fun τ hτ => iteratedDeriv_periodic (fun w => by rw [hu_per τ hτ w]) r)
                    (fun τ hτ => iteratedDeriv_periodic (fun w => by rw [hu_per τ hτ w]) (r + 1))
                    hMr_prev hMr_b
                    (fun τ hτ y => hasDerivAt_iteratedDeriv_of_contDiff
                      (((hu_cd τ hτ).pow 3).of_le hle_m) y)
                    ht x
                  exact hd.deriv
            exact hrec m' le_rfl
          obtain ⟨hG_cont, ⟨MG, hMG0, hG_b⟩, hG_eq⟩ := hG_cont_bound
          have hhasDeriv : ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
              HasDerivAt (iteratedDeriv m' (picardV β z₀ (k + 1) t)) (duhamelOp β G' t x) x := by
            intro t ht x
            rw [hG_eq t ht]
            exact hasDerivAt_duhamelOp hβ0 hβ1 hT0.le hMG0 (by positivity) hG_cont hG'_cont
              hG_per hG'_per hG_b hG'_bound
              (fun τ hτ y => hasDerivAt_iteratedDeriv_of_contDiff ((hu_cd τ hτ).pow 3) y) ht x
          have hiter_eq : ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
              iteratedDeriv m (picardV β z₀ (k + 1) t) x = duhamelOp β G' t x := fun t ht x => by
            rw [iteratedDeriv_succ]; exact (hhasDeriv t ht x).deriv
          have hdu_cont : ContinuousOn (Function.uncurry (duhamelOp β G')) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
            duhamelOp_continuousOn hβ0 hβ1 hT0.le (by positivity) hG'_cont hG'_bound
          have hcd_next : ∀ t ∈ Set.Icc (-T₀) T₀, ContDiff ℝ m (picardV β z₀ (k + 1) t) := by
            intro t ht
            refine contDiff_of_forall_hasDerivAt (hprev.1 (k + 1) t ht) (fun x => ?_) ?_
            · rw [hiter_eq t ht x]; exact hhasDeriv t ht x
            · exact (hdu_cont.comp_continuous (continuous_const.prodMk continuous_id)
                fun _ => ⟨ht, trivial⟩).congr fun x => (hiter_eq t ht x).symm
          have hcont_next : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (picardV β z₀ (k + 1) p.1) p.2)
              (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
            hdu_cont.congr fun p hp => hiter_eq p.1 hp.1 p.2
          have hb_next : ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x, |iteratedDeriv m (picardV β z₀ (k + 1) t) x| ≤ B := by
            intro t ht x
            rw [hiter_eq t ht x]
            have hle := duhamelOp_abs_le hβ0 hβ1 hT0.le (by positivity) hG'_cont hG'_bound ht x
            calc |duhamelOp β G' t x|
                ≤ K₀ * (3 * (Mz + 1) ^ 2 * (Bzm + B) + A) := hle
              _ = K₀ * (3 * (Mz + 1) ^ 2) * B + K₀ * (3 * (Mz + 1) ^ 2 * Bzm + A) := by ring
              _ ≤ (1 / 4) * B + (1 / 2) * B := by
                  have h1 : K₀ * (3 * (Mz + 1) ^ 2) * B ≤ (1 / 4) * B :=
                    mul_le_mul_of_nonneg_right hK_contr hB0
                  have h2 : K₀ * (3 * (Mz + 1) ^ 2 * Bzm + A) = (1 / 2) * B := by simp [B]; ring
                  linarith
              _ ≤ B := by linarith
          exact ⟨hhasDeriv, hcd_next, hcont_next, hb_next⟩
        -- Induct on k to establish ContDiff, ContinuousOn, and uniform bound B for all k
        have hall_k : ∀ k : ℕ,
            (∀ t ∈ Set.Icc (-T₀) T₀, ContDiff ℝ m (picardV β z₀ k t)) ∧
            ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (picardV β z₀ k p.1) p.2)
              (Set.Icc (-T₀) T₀ ×ˢ Set.univ) ∧
            (∀ t ∈ Set.Icc (-T₀) T₀, ∀ x, |iteratedDeriv m (picardV β z₀ k t) x| ≤ B) := by
          intro k
          induction k with
          | zero =>
              refine ⟨fun _ _ => contDiff_const,
                by simpa [picardV, iteratedDeriv_const, show m ≠ 0 by omega] using continuousOn_const,
                fun _ _ _ => by simp [picardV, iteratedDeriv_const, show m ≠ 0 by omega, hB0]⟩
          | succ k ihk =>
              have hs := hstep_deriv k ihk.1 ihk.2.1 ihk.2.2
              exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩
        -- Geometric Cauchy bound `C * (3/4)^k` for `iteratedDeriv m (picardV (k+1) - picardV k)`
        set E : ℝ := K₀ * (6 * (Mz + 1) * (Bzm + B) + L)
        have hE0 : 0 ≤ E := by positivity
        set C : ℝ := max (2 * B) (4 * E)
        have hC0 : 0 ≤ C := by positivity
        have hcauchy_k : ∀ k : ℕ, ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
            |iteratedDeriv m (picardV β z₀ (k + 1) t) x - iteratedDeriv m (picardV β z₀ k t) x| ≤
              C * (3 / 4 : ℝ) ^ k := by
          intro k
          induction k with
          | zero =>
              intro t ht x
              rw [pow_zero, mul_one]
              have h1 := (hall_k 1).2.2 t ht x
              have h0 := (hall_k 0).2.2 t ht x
              exact (abs_sub _ _).trans (by linarith [le_max_left (2 * B) (4 * E)])
          | succ k ihk =>
              intro t ht x
              have hs1 := hstep_deriv (k + 1) (hall_k (k + 1)).1 (hall_k (k + 1)).2.1 (hall_k (k + 1)).2.2
              have hs0 := hstep_deriv k (hall_k k).1 (hall_k k).2.1 (hall_k k).2.2
              let u1 : ℝ → ℝ → ℝ := fun τ y => z₀ τ y + picardV β z₀ (k + 1) τ y
              let u0 : ℝ → ℝ → ℝ := fun τ y => z₀ τ y + picardV β z₀ k τ y
              let G1 : ℝ → ℝ → ℝ := fun τ y => iteratedDeriv m (fun w => u1 τ w ^ 3) y
              let G0 : ℝ → ℝ → ℝ := fun τ y => iteratedDeriv m (fun w => u0 τ w ^ 3) y
              have hiter1 : iteratedDeriv m (picardV β z₀ (k + 2) t) x = duhamelOp β G1 t x := by
                rw [iteratedDeriv_succ]; exact (hs1.1 t ht x).deriv
              have hiter0 : iteratedDeriv m (picardV β z₀ (k + 1) t) x = duhamelOp β G0 t x := by
                rw [iteratedDeriv_succ]; exact (hs0.1 t ht x).deriv
              rw [hiter1, hiter0]
              -- Express G1, G0 via iteratedDeriv_cube_split and apply duhamelOp_sub + duhamelOp_abs_le
              have hG1_eq : ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y,
                  G1 τ y = 3 * u1 τ y ^ 2 * (iteratedDeriv m (z₀ τ) y + iteratedDeriv m (picardV β z₀ (k + 1) τ) y) +
                    lowerCubicDeriv m (u1 τ) y := fun τ hτ y => by
                dsimp [G1]
                rw [iteratedDeriv_cube_split hm1 ((hz_m_cd τ (hsub hτ)).add ((hall_k (k + 1)).1 τ hτ)) y]
                have hadd1 : iteratedDeriv m (u1 τ) y = iteratedDeriv m (z₀ τ) y + iteratedDeriv m (picardV β z₀ (k + 1) τ) y :=
                  iteratedDeriv_fun_add (hz_m_cd τ (hsub hτ)).contDiffAt ((hall_k (k + 1)).1 τ hτ).contDiffAt
                rw [hadd1]
              have hG0_eq : ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y,
                  G0 τ y = 3 * u0 τ y ^ 2 * (iteratedDeriv m (z₀ τ) y + iteratedDeriv m (picardV β z₀ k τ) y) +
                    lowerCubicDeriv m (u0 τ) y := fun τ hτ y => by
                dsimp [G0]
                rw [iteratedDeriv_cube_split hm1 ((hz_m_cd τ (hsub hτ)).add ((hall_k k).1 τ hτ)) y]
                have hadd0 : iteratedDeriv m (u0 τ) y = iteratedDeriv m (z₀ τ) y + iteratedDeriv m (picardV β z₀ k τ) y :=
                  iteratedDeriv_fun_add (hz_m_cd τ (hsub hτ)).contDiffAt ((hall_k k).1 τ hτ).contDiffAt
                rw [hadd0]
              have hu1_c : ContinuousOn (Function.uncurry u1) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
                (hz_cont.mono (Set.prod_mono hsub Set.Subset.rfl)).add
                  (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H (k + 1)).1
              have hu0_c : ContinuousOn (Function.uncurry u0) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
                (hz_cont.mono (Set.prod_mono hsub Set.Subset.rfl)).add
                  (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).1
              have hz_mc := hz_m_cont.mono (Set.prod_mono hsub Set.Subset.rfl)
              have hG1_c : ContinuousOn (Function.uncurry G1) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
                ((((continuousOn_const (c := (3 : ℝ))).mul (hu1_c.pow 2)).mul (hz_mc.add (hall_k (k + 1)).2.1)).add
                  (hl_cont (k + 1))).congr fun p hp => hG1_eq p.1 hp.1 p.2
              have hG0_c : ContinuousOn (Function.uncurry G0) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
                ((((continuousOn_const (c := (3 : ℝ))).mul (hu0_c.pow 2)).mul (hz_mc.add (hall_k k).2.1)).add
                  (hl_cont k)).congr fun p hp => hG0_eq p.1 hp.1 p.2
              have hG1_p : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (G1 τ) 1 := fun τ hτ =>
                iteratedDeriv_periodic (fun y => by
                  dsimp [u1]
                  rw [hz_per τ (hsub hτ) y,
                    (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H (k + 1)).2.1 τ hτ y]) m
              have hG0_p : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (G0 τ) 1 := fun τ hτ =>
                iteratedDeriv_periodic (fun y => by
                  dsimp [u0]
                  rw [hz_per τ (hsub hτ) y,
                    (picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).2.1 τ hτ y]) m
              have hG1_b : ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y, |G1 τ y| ≤ 3 * (Mz + 1) ^ 2 * (Bzm + B) + A := by
                intro τ hτ y; rw [hG1_eq τ hτ y]
                have hub : |u1 τ y| ≤ Mz + 1 := (abs_add_le _ _).trans (add_le_add ((hz_H τ (hsub hτ)).1 y)
                  ((picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H (k + 1)).2.2 τ hτ |>.1 y))
                have husq : |u1 τ y ^ 2| ≤ (Mz + 1) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hub 2
                have hdm : |iteratedDeriv m (z₀ τ) y + iteratedDeriv m (picardV β z₀ (k + 1) τ) y| ≤ Bzm + B :=
                  (abs_add_le _ _).trans (add_le_add (hzm_b τ (hsub hτ) y) ((hall_k (k + 1)).2.2 τ hτ y))
                refine (abs_add_le _ _).trans (add_le_add ?_ (hl_bound (k + 1) τ hτ y))
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
                exact mul_le_mul (mul_le_mul_of_nonneg_left husq (by norm_num)) hdm (abs_nonneg _) (by positivity)
              have hG0_b : ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y, |G0 τ y| ≤ 3 * (Mz + 1) ^ 2 * (Bzm + B) + A := by
                intro τ hτ y; rw [hG0_eq τ hτ y]
                have hub : |u0 τ y| ≤ Mz + 1 := (abs_add_le _ _).trans (add_le_add ((hz_H τ (hsub hτ)).1 y)
                  ((picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).2.2 τ hτ |>.1 y))
                have husq : |u0 τ y ^ 2| ≤ (Mz + 1) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hub 2
                have hdm : |iteratedDeriv m (z₀ τ) y + iteratedDeriv m (picardV β z₀ k τ) y| ≤ Bzm + B :=
                  (abs_add_le _ _).trans (add_le_add (hzm_b τ (hsub hτ) y) ((hall_k k).2.2 τ hτ y))
                refine (abs_add_le _ _).trans (add_le_add ?_ (hl_bound k τ hτ y))
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
                exact mul_le_mul (mul_le_mul_of_nonneg_left husq (by norm_num)) hdm (abs_nonneg _) (by positivity)
              have hdiff_b : ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y,
                  |G1 τ y - G0 τ y| ≤
                    (3 * (Mz + 1) ^ 2 * C + 6 * (Mz + 1) * (Bzm + B) + L) * (3 / 4 : ℝ) ^ k := by
                intro τ hτ y
                rw [hG1_eq τ hτ y, hG0_eq τ hτ y]
                set w1 := iteratedDeriv m (picardV β z₀ (k + 1) τ) y
                set w0 := iteratedDeriv m (picardV β z₀ k τ) y
                set wz := iteratedDeriv m (z₀ τ) y
                have hsplit : (3 * u1 τ y ^ 2 * (wz + w1) + lowerCubicDeriv m (u1 τ) y) -
                    (3 * u0 τ y ^ 2 * (wz + w0) + lowerCubicDeriv m (u0 τ) y) =
                    3 * u1 τ y ^ 2 * (w1 - w0) +
                    3 * (u1 τ y - u0 τ y) * (u1 τ y + u0 τ y) * (wz + w0) +
                    (lowerCubicDeriv m (u1 τ) y - lowerCubicDeriv m (u0 τ) y) := by ring
                rw [hsplit]
                have hu1b : |u1 τ y| ≤ Mz + 1 := (abs_add_le _ _).trans (add_le_add ((hz_H τ (hsub hτ)).1 y)
                  ((picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H (k + 1)).2.2 τ hτ |>.1 y))
                have hu0b : |u0 τ y| ≤ Mz + 1 := (abs_add_le _ _).trans (add_le_add ((hz_H τ (hsub hτ)).1 y)
                  ((picardV_invariants hβ0 hβ1 hMz hT0 hT1 hb1 hz_cont hz_per hz_H k).2.2 τ hτ |>.1 y))
                have hdu : |u1 τ y - u0 τ y| ≤ (3 / 4 : ℝ) ^ k := by
                  have : u1 τ y - u0 τ y = picardV β z₀ (k + 1) τ y - picardV β z₀ k τ y := by dsimp [u1, u0]; ring
                  rw [this]
                  exact ((picardV_step_holder hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz_cont hz_per hz_H k τ hτ).1 y).trans
                    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) k)
                have hp1 : |3 * u1 τ y ^ 2 * (w1 - w0)| ≤ 3 * (Mz + 1) ^ 2 * (C * (3 / 4 : ℝ) ^ k) := by
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
                  have hsq : |u1 τ y| ^ 2 ≤ (Mz + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu1b 2
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) (ihk τ hτ y) (abs_nonneg _) (by positivity)
                have hp2 : |3 * (u1 τ y - u0 τ y) * (u1 τ y + u0 τ y) * (wz + w0)| ≤
                    6 * (Mz + 1) * (Bzm + B) * (3 / 4 : ℝ) ^ k := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
                  have hsum_u : |u1 τ y + u0 τ y| ≤ 2 * (Mz + 1) :=
                    (abs_add_le _ _).trans (by linarith)
                  have hzw : |wz + w0| ≤ Bzm + B :=
                    (abs_add_le _ _).trans (add_le_add (hzm_b τ (hsub hτ) y) ((hall_k k).2.2 τ hτ y))
                  have hprod1 : 3 * |u1 τ y - u0 τ y| * |u1 τ y + u0 τ y| ≤ 6 * (Mz + 1) * (3 / 4 : ℝ) ^ k := by
                    have := mul_le_mul (mul_le_mul_of_nonneg_left hdu (by norm_num : (0 : ℝ) ≤ 3)) hsum_u
                      (abs_nonneg _) (by positivity)
                    linarith
                  have := mul_le_mul hprod1 hzw (abs_nonneg _) (by positivity)
                  linarith
                have hp3 := hl_cauchy k τ hτ y
                calc |3 * u1 τ y ^ 2 * (w1 - w0) +
                      3 * (u1 τ y - u0 τ y) * (u1 τ y + u0 τ y) * (wz + w0) +
                      (lowerCubicDeriv m (u1 τ) y - lowerCubicDeriv m (u0 τ) y)|
                    ≤ |3 * u1 τ y ^ 2 * (w1 - w0)| +
                      |3 * (u1 τ y - u0 τ y) * (u1 τ y + u0 τ y) * (wz + w0)| +
                      |lowerCubicDeriv m (u1 τ) y - lowerCubicDeriv m (u0 τ) y| :=
                        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
                  _ ≤ (3 * (Mz + 1) ^ 2 * C + 6 * (Mz + 1) * (Bzm + B) + L) * (3 / 4 : ℝ) ^ k := by linarith
              rw [← duhamelOp_sub hβ0 hβ1 hT0.le (by positivity) (by positivity) hG1_c hG0_c hG1_p hG0_p
                hG1_b hG0_b ht x]
              have hGdiff_c : ContinuousOn (Function.uncurry fun τ y => G1 τ y - G0 τ y)
                  (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := hG1_c.sub hG0_c
              have hle := duhamelOp_abs_le hβ0 hβ1 hT0.le (by positivity) hGdiff_c hdiff_b ht x
              have h4E : E ≤ C / 4 := by linarith [le_max_right (2 * B) (4 * E)]
              calc |duhamelOp β (fun τ y => G1 τ y - G0 τ y) t x|
                  ≤ K₀ * ((3 * (Mz + 1) ^ 2 * C + 6 * (Mz + 1) * (Bzm + B) + L) * (3 / 4 : ℝ) ^ k) := hle
                _ = (K₀ * (3 * (Mz + 1) ^ 2) * C + E) * (3 / 4 : ℝ) ^ k := by simp [E]; ring
                _ ≤ ((1 / 4) * C + (1 / 4) * C) * (3 / 4 : ℝ) ^ k := by
                    have h1 : K₀ * (3 * (Mz + 1) ^ 2) * C ≤ (1 / 4) * C :=
                      mul_le_mul_of_nonneg_right hK_contr hC0
                    gcongr; linarith
                _ = (1 / 2 : ℝ) * C * (3 / 4 : ℝ) ^ k := by ring
                _ ≤ (3 / 4 : ℝ) * C * (3 / 4 : ℝ) ^ k := by
                    have : 0 ≤ C * (3 / 4 : ℝ) ^ k := by positivity
                    nlinarith
                _ = C * (3 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        -- Limit of `iteratedDeriv m (picardV k t)` via telescoping tsum and `hasDerivAt_of_tendstoUniformly`
        let wLim : ℝ → ℝ → ℝ := fun t x =>
          ∑' k : ℕ, (iteratedDeriv m (picardV β z₀ (k + 1) t) x - iteratedDeriv m (picardV β z₀ k t) x)
        have hgeom34 : Summable (fun k : ℕ => C * (3 / 4 : ℝ) ^ k) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
        have hwLim_cont' : ContinuousOn (fun p : ℝ × ℝ => wLim p.1 p.2) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
          continuousOn_tsum (fun k => (hall_k (k + 1)).2.1.sub (hall_k k).2.1) hgeom34 fun k p hp => by
            rw [Real.norm_eq_abs]; exact hcauchy_k k p.1 hp.1 p.2
        have hwLim_cont : ContinuousOn (Function.uncurry wLim) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
          hwLim_cont'.congr fun _ _ => rfl
        have hwLim_unif : ∀ t ∈ Set.Icc (-T₀) T₀,
            TendstoUniformly (fun k x => iteratedDeriv m (picardV β z₀ k t) x) (wLim t) atTop := by
          intro t ht
          have htele : ∀ k x, (∑ j ∈ Finset.range k,
              (iteratedDeriv m (picardV β z₀ (j + 1) t) x - iteratedDeriv m (picardV β z₀ j t) x)) =
              iteratedDeriv m (picardV β z₀ k t) x := by
            intro k x
            induction k with
            | zero => simp [picardV, iteratedDeriv_const, show m ≠ 0 by omega]
            | succ k ihk => rw [Finset.sum_range_succ, ihk]; ring
          have hu := tendstoUniformly_tsum_nat hgeom34 (f := fun k x =>
            iteratedDeriv m (picardV β z₀ (k + 1) t) x - iteratedDeriv m (picardV β z₀ k t) x)
            fun k x => by rw [Real.norm_eq_abs]; exact hcauchy_k k t ht x
          simpa only [htele] using hu
        have hsol_deriv : ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
            HasDerivAt (iteratedDeriv m' (solV β z₀ t)) (wLim t x) x := by
          intro t ht x
          exact hasDerivAt_of_tendstoUniformly (hwLim_unif t ht)
            (Filter.Eventually.of_forall fun k y => hasDerivAt_iteratedDeriv_of_contDiff ((hall_k k).1 t ht) y)
            (fun y => hprev.2.2.2.2.2 t ht y) x
        have hsol_iter_eq : ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x,
            iteratedDeriv m (solV β z₀ t) x = wLim t x := fun t ht x => by
          rw [iteratedDeriv_succ]; exact (hsol_deriv t ht x).deriv
        refine ⟨fun k => (hall_k k).1, fun k => (hall_k k).2.1, ⟨B, C, hB0, hC0, fun k => (hall_k k).2.2, hcauchy_k⟩,
          fun t ht => contDiff_of_forall_hasDerivAt (hprev.2.2.2.1 t ht)
            (fun x => by rw [hsol_iter_eq t ht x]; exact hsol_deriv t ht x)
            ((hwLim_cont.comp_continuous (continuous_const.prodMk continuous_id)
              fun _ => ⟨ht, trivial⟩).congr fun x => (hsol_iter_eq t ht x).symm),
          hwLim_cont.congr fun p hp => hsol_iter_eq p.1 hp.1 p.2,
          fun t ht x => by
            rw [hsol_iter_eq t ht x]
            exact (hwLim_unif t ht).tendsto_at x⟩


/-! ### Part 4: Fourier decay, pointwise inversion, mode ODE, and joint C^∞ regularity -/

private lemma spatialFourier_eq_expMode (f : ℝ → ℝ) (n : ℤ) :
    OMA.S_arxiv_2604_05938.spatialFourier f n =
      ∫ x in (0 : ℝ)..1, (f x : ℂ) * expMode (-n) x := by
  unfold OMA.S_arxiv_2604_05938.spatialFourier expMode
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 2; push_cast; ring

private lemma spatialFourier_deriv {f f' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hper : Function.Periodic f 1) (n : ℤ) :
    OMA.S_arxiv_2604_05938.spatialFourier f' n =
      ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I * OMA.S_arxiv_2604_05938.spatialFourier f n := by
  rw [spatialFourier_eq_expMode, spatialFourier_eq_expMode]
  set c : ℂ := ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hu : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt (fun y : ℝ => (f y : ℂ)) (f' x : ℂ) x :=
    fun x _ => (hderiv x).ofReal_comp
  have hv : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun y : ℝ => expMode (-n) y) (-c * expMode (-n) x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ => -c * (y : ℂ)) (-c * 1) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
    have hexp := hlin.cexp
    have hfun : (fun y : ℝ => Complex.exp (-c * (y : ℂ))) = fun y => expMode (-n) y := by
      ext y; simp only [expMode, c]; congr 1; push_cast; ring
    have hpt : Complex.exp (-c * (x : ℂ)) = expMode (-n) x := congrFun hfun x
    rw [hfun, hpt] at hexp
    have hval : expMode (-n) x * (-c * 1) = -c * expMode (-n) x := by ring
    rwa [hval] at hexp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (Complex.continuous_ofReal.comp hf_cont).continuousOn (continuous_expMode (-n)).continuousOn
    hu hv
    ((Complex.continuous_ofReal.comp hf').intervalIntegrable _ _)
    ((continuous_const.mul (continuous_expMode (-n))).intervalIntegrable _ _)
  dsimp only [Function.comp_def] at hibp
  have hbdry : (f 1 : ℂ) * expMode (-n) 1 - (f 0 : ℂ) * expMode (-n) 0 = 0 := by
    have h1 : f 1 = f 0 := by simpa using hper 0
    have h2 : expMode (-n) 1 = expMode (-n) 0 := by simpa using expMode_periodic (-n) 0
    rw [h1, h2, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hrhs : (∫ x in (0 : ℝ)..1, (f x : ℂ) * (-c * expMode (-n) x)) =
      -c * ∫ x in (0 : ℝ)..1, (f x : ℂ) * expMode (-n) x := by
    have : (fun x => (f x : ℂ) * (-c * expMode (-n) x)) = fun x => -c * ((f x : ℂ) * expMode (-n) x) := by
      ext x; ring
    rw [this, intervalIntegral.integral_const_mul]
  rw [hrhs, neg_mul] at hibp
  exact (neg_inj.mp hibp).symm

private lemma spatialFourier_iteratedDeriv {f : ℝ → ℝ} (m : ℕ)
    (hf : ContDiff ℝ m f) (hper : Function.Periodic f 1) (n : ℤ) :
    OMA.S_arxiv_2604_05938.spatialFourier (iteratedDeriv m f) n =
      (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * OMA.S_arxiv_2604_05938.spatialFourier f n := by
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
      have hle : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
      have hprev := ih (hf.of_le hle)
      have hd : ∀ x, HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x :=
        hasDerivAt_iteratedDeriv_of_contDiff hf
      have hc : Continuous (iteratedDeriv (m + 1) f) :=
        hf.continuous_iteratedDeriv (m + 1) le_rfl
      rw [spatialFourier_deriv hd hc (iteratedDeriv_periodic hper m) n, hprev, pow_succ']; ring

private lemma norm_spatialFourier_le_bound {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ x, |f x| ≤ B) (n : ℤ) :
    ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ≤ B := by
  rw [spatialFourier_eq_expMode]
  have hb : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖(f x : ℂ) * expMode (-n) x‖ ≤ B := fun x _ => by
    rw [norm_mul, expMode_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hfB x
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa using h

private lemma norm_spatialFourier_decay {f : ℝ → ℝ} (m : ℕ) (hf : ContDiff ℝ m f)
    (hper : Function.Periodic f 1) {B₀ Bm : ℝ} (hB₀ : 0 ≤ B₀) (hBm : 0 ≤ Bm)
    (hf0 : ∀ x, |f x| ≤ B₀) (hfm : ∀ x, |iteratedDeriv m f x| ≤ Bm) (n : ℤ) :
    ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ≤ (B₀ + Bm) / (1 + (n.natAbs : ℝ)) ^ m := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.natAbs_zero, Nat.cast_zero, add_zero, one_pow, div_one]
    exact (norm_spatialFourier_le_bound hf.continuous hB₀ hf0 0).trans (by linarith)
  · have hm_eq := spatialFourier_iteratedDeriv m hf hper n
    have hnorm_lhs : ‖OMA.S_arxiv_2604_05938.spatialFourier (iteratedDeriv m f) n‖ ≤ Bm :=
      norm_spatialFourier_le_bound (hf.continuous_iteratedDeriv m le_rfl) hBm hfm n
    rw [hm_eq, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hnorm_lhs
    have hge : 1 + (n.natAbs : ℝ) ≤ |2 * Real.pi * (n : ℝ)| := by
      have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← natAbs_cast_eq_abs]
      nlinarith [Real.pi_gt_three]
    have hpow_ge : (1 + (n.natAbs : ℝ)) ^ m ≤ |2 * Real.pi * (n : ℝ)| ^ m :=
      pow_le_pow_left₀ (by positivity) hge m
    have hpos : (0 : ℝ) < (1 + (n.natAbs : ℝ)) ^ m := by positivity
    rw [le_div_iff₀' hpos]
    calc (1 + (n.natAbs : ℝ)) ^ m * ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖
        ≤ |2 * Real.pi * (n : ℝ)| ^ m * ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ :=
          mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)
      _ ≤ Bm := hnorm_lhs
      _ ≤ B₀ + Bm := by linarith

private lemma summable_inv_one_add_natAbs_sq :
    Summable (fun n : ℤ => (1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
  have hnat : Summable (fun k : ℕ => (1 : ℝ) / (1 + (k : ℝ)) ^ 2) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (Nat.succ_injective)
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_succ, add_comm, one_div]
  have hpos : Summable (fun k : ℕ => (1 : ℝ) / (1 + ((k : ℤ).natAbs : ℝ)) ^ 2) := by
    simpa using hnat
  have hneg : Summable (fun k : ℕ => (1 : ℝ) / (1 + ((-(k + 1 : ℕ) : ℤ).natAbs : ℝ)) ^ 2) := by
    refine (hnat.comp_injective Nat.succ_injective).congr fun k => ?_
    simp only [Function.comp_apply, Int.natAbs_neg, Int.natAbs_natCast]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hpos, ?_⟩
  refine (hnat.congr fun k => ?_)
  simp only [Int.natAbs_neg, Int.natAbs_natCast]

/-- Pointwise Fourier series inversion for continuous 1-periodic functions with summable coefficients. -/
private lemma hasSum_spatialFourier_expMode {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f 1)
    (hsum : Summable (fun n : ℤ => OMA.S_arxiv_2604_05938.spatialFourier f n)) (x : ℝ) :
    HasSum (fun n : ℤ => OMA.S_arxiv_2604_05938.spatialFourier f n * expMode n x) (f x : ℂ) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hperC : Function.Periodic (fun y : ℝ => (f y : ℂ)) 1 := fun y => by simp [hper y]
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hperC.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (Complex.continuous_ofReal.comp hf)⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff g n = OMA.S_arxiv_2604_05938.spatialFourier f n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral g n 0, zero_add, div_one, one_smul,
      spatialFourier_eq_expMode]
    refine intervalIntegral.integral_congr fun y _ => ?_
    change fourier (-n) (y : AddCircle (1 : ℝ)) • (f y : ℂ) = (f y : ℂ) * expMode (-n) y
    rw [fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 1
    simp only [expMode, div_one]
    congr 1; push_cast; ring
  have hsum_g : Summable (fourierCoeff g) := by
    simpa only [funext hcoeff] using hsum
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_g (x : AddCircle (1 : ℝ))
  have hval : g (x : AddCircle (1 : ℝ)) = (f x : ℂ) := rfl
  rw [hval] at hpt
  refine hpt.congr_fun fun n => ?_
  rw [hcoeff n, smul_eq_mul, fourier_coe_apply]
  congr 1
  simp only [expMode, div_one]
  congr 1; push_cast; ring

/-- First and second time derivatives of a Fourier Duhamel mode `t ↦ -∫_0^t sinMult β (t-τ) n * h τ dτ`. -/
private lemma mode_duhamel_derivs {β T₀ : ℝ} (hβ0 : 0 < β) (hT0 : 0 < T₀) (n : ℤ) {h : ℝ → ℂ}
    (hh : ContinuousOn h (Set.Icc (-T₀) T₀)) :
    let v : ℝ → ℂ := fun t => -(∫ τ in (0 : ℝ)..t, ((sinMult β (t - τ) n : ℝ) : ℂ) * h τ)
    let v1 : ℝ → ℂ := fun t => -(∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * h τ)
    v 0 = 0 ∧ v1 0 = 0 ∧
    (∀ t ∈ Set.Ioo (-T₀) T₀, HasDerivAt v (v1 t) t) ∧
    (∀ t ∈ Set.Ioo (-T₀) T₀, HasDerivAt v1 (-((freq β n ^ 2 : ℝ) : ℂ) * v t - h t) t) := by
  dsimp only
  set v : ℝ → ℂ := fun t => -(∫ τ in (0 : ℝ)..t, ((sinMult β (t - τ) n : ℝ) : ℂ) * h τ)
  set v1 : ℝ → ℂ := fun t => -(∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * h τ)
  have hv0 : v 0 = 0 := by simp [v]
  have hv10 : v1 0 = 0 := by simp [v1]
  have hsub : ∀ t ∈ Set.Ioo (-T₀) T₀, Set.uIcc (0 : ℝ) t ⊆ Set.Icc (-T₀) T₀ := fun t ht τ hτ => by
    rcases le_total 0 t with h0 | h0
    · rw [Set.uIcc_of_le h0] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans ht.2.le⟩
    · rw [Set.uIcc_of_ge h0] at hτ; exact ⟨ht.1.le.trans hτ.1, by linarith [hτ.2]⟩
  have hmem_nhds : ∀ t ∈ Set.Ioo (-T₀) T₀, Set.Icc (-T₀) T₀ ∈ 𝓝 t := fun t ht =>
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self
  have hint_fn : ∀ (g : ℝ → ℂ), Continuous g → ∀ t ∈ Set.Ioo (-T₀) T₀,
      HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, g τ * h τ) (g t * h t) t := by
    intro g hg t ht
    have hcont : ContinuousOn (fun τ => g τ * h τ) (Set.Icc (-T₀) T₀) := hg.continuousOn.mul hh
    have hint : IntervalIntegrable (fun τ => g τ * h τ) volume 0 t :=
      (hcont.mono (hsub t ht)).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter (fun τ => g τ * h τ) (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcont.mono Set.Ioo_subset_Icc_self) t ht
    have hca : ContinuousAt (fun τ => g τ * h τ) t :=
      hcont.continuousAt (hmem_nhds t ht)
    exact intervalIntegral.integral_hasDerivAt_right hint hsm hca
  by_cases hn : n = 0
  · subst hn
    have hfreq0 : freq β 0 = 0 := by simp [freq, Real.zero_rpow hβ0.ne']
    have hv_eq : ∀ t ∈ Set.Ioo (-T₀) T₀,
        v t = -((t : ℂ) * (∫ τ in (0 : ℝ)..t, h τ) - (∫ τ in (0 : ℝ)..t, (τ : ℂ) * h τ)) := by
      intro t ht
      simp only [v, sinMult, ↓reduceIte]
      have h1 : (∫ τ in (0 : ℝ)..t, ((t - τ : ℝ) : ℂ) * h τ) =
          (∫ τ in (0 : ℝ)..t, (t : ℂ) * h τ) - (∫ τ in (0 : ℝ)..t, (τ : ℂ) * h τ) := by
        have hi1 : IntervalIntegrable (fun τ => (t : ℂ) * h τ) volume 0 t :=
          ((continuousOn_const.mul hh).mono (hsub t ht)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun τ => (τ : ℂ) * h τ) volume 0 t :=
          ((Complex.continuous_ofReal.continuousOn.mul hh).mono (hsub t ht)).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun τ _ => by push_cast; ring
      rw [h1, intervalIntegral.integral_const_mul]
    have hv1_eq : ∀ t : ℝ, v1 t = -(∫ τ in (0 : ℝ)..t, h τ) := fun t => by
      simp [v1, hfreq0]
    refine ⟨hv0, hv10, ?_, ?_⟩
    · intro t ht
      have hI0 := hint_fn (fun _ => 1) continuous_const t ht
      simp only [one_mul] at hI0
      have hI1 := hint_fn (fun τ => (τ : ℂ)) Complex.continuous_ofReal t ht
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have hd := ((hof.mul hI0).sub hI1).neg
      have hval : -((1 : ℂ) * (∫ τ in (0 : ℝ)..t, h τ) + (t : ℂ) * h t - (t : ℂ) * h t) = v1 t := by
        rw [hv1_eq]; ring
      rw [hval] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hv_eq s hs
    · intro t ht
      have hI0 := hint_fn (fun _ => 1) continuous_const t ht
      simp only [one_mul] at hI0
      have hd := hI0.neg
      have hval : -h t = -((freq β 0 ^ 2 : ℝ) : ℂ) * v t - h t := by simp [hfreq0]
      rw [hval] at hd
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hv1_eq)
  · set om := freq β n
    have hom : 0 < om := freq_pos hn
    let Cfun : ℝ → ℂ := fun τ => ((Real.cos (τ * om) : ℝ) : ℂ)
    let Sfun : ℝ → ℂ := fun τ => ((Real.sin (τ * om) : ℝ) : ℂ)
    have hCcont : Continuous Cfun := Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.mul continuous_const))
    have hScont : Continuous Sfun := Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.mul continuous_const))
    have hCd : ∀ t, HasDerivAt Cfun (-(om : ℂ) * Sfun t) t := fun t => by
      have h1 : HasDerivAt (fun s => Real.cos (s * om)) (-Real.sin (t * om) * om) t := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_cos (t * om)).comp t (by simpa using (hasDerivAt_id t).mul_const om)
      have h2 := h1.ofReal_comp
      have heq : ((-Real.sin (t * om) * om : ℝ) : ℂ) = -(om : ℂ) * Sfun t := by simp [Sfun]; ring
      rwa [heq] at h2
    have hSd : ∀ t, HasDerivAt Sfun ((om : ℂ) * Cfun t) t := fun t => by
      have h1 : HasDerivAt (fun s => Real.sin (s * om)) (Real.cos (t * om) * om) t := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_sin (t * om)).comp t (by simpa using (hasDerivAt_id t).mul_const om)
      have h2 := h1.ofReal_comp
      have heq : ((Real.cos (t * om) * om : ℝ) : ℂ) = (om : ℂ) * Cfun t := by simp [Cfun]; ring
      rwa [heq] at h2
    let IC : ℝ → ℂ := fun t => ∫ τ in (0 : ℝ)..t, Cfun τ * h τ
    let IS : ℝ → ℂ := fun t => ∫ τ in (0 : ℝ)..t, Sfun τ * h τ
    have hv_eq : ∀ t ∈ Set.Ioo (-T₀) T₀,
        v t = -(Sfun t / (om : ℂ) * IC t - Cfun t / (om : ℂ) * IS t) := by
      intro t ht
      simp only [v, sinMult, if_neg hn]
      congr 1
      have h1 : (∫ τ in (0 : ℝ)..t, ((Real.sin ((t - τ) * om) / om : ℝ) : ℂ) * h τ) =
          (∫ τ in (0 : ℝ)..t, (Sfun t / (om : ℂ)) * (Cfun τ * h τ)) -
          (∫ τ in (0 : ℝ)..t, (Cfun t / (om : ℂ)) * (Sfun τ * h τ)) := by
        have hi1 : IntervalIntegrable (fun τ => (Sfun t / (om : ℂ)) * (Cfun τ * h τ)) volume 0 t :=
          ((continuousOn_const.mul (hCcont.continuousOn.mul hh)).mono (hsub t ht)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun τ => (Cfun t / (om : ℂ)) * (Sfun τ * h τ)) volume 0 t :=
          ((continuousOn_const.mul (hScont.continuousOn.mul hh)).mono (hsub t ht)).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        have hsin : Real.sin ((t - τ) * om) = Real.sin (t * om) * Real.cos (τ * om) - Real.cos (t * om) * Real.sin (τ * om) := by
          rw [sub_mul, Real.sin_sub]
        rw [hsin]; simp only [Cfun, Sfun]; push_cast; ring
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hv1_eq : ∀ t ∈ Set.Ioo (-T₀) T₀,
        v1 t = -(Cfun t * IC t + Sfun t * IS t) := by
      intro t ht
      simp only [v1]
      congr 1
      have h1 : (∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * om) : ℝ) : ℂ) * h τ) =
          (∫ τ in (0 : ℝ)..t, Cfun t * (Cfun τ * h τ)) +
          (∫ τ in (0 : ℝ)..t, Sfun t * (Sfun τ * h τ)) := by
        have hi1 : IntervalIntegrable (fun τ => Cfun t * (Cfun τ * h τ)) volume 0 t :=
          ((continuousOn_const.mul (hCcont.continuousOn.mul hh)).mono (hsub t ht)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun τ => Sfun t * (Sfun τ * h τ)) volume 0 t :=
          ((continuousOn_const.mul (hScont.continuousOn.mul hh)).mono (hsub t ht)).intervalIntegrable
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        have hcos : Real.cos ((t - τ) * om) = Real.cos (t * om) * Real.cos (τ * om) + Real.sin (t * om) * Real.sin (τ * om) := by
          rw [sub_mul, Real.cos_sub]
        rw [hcos]; simp only [Cfun, Sfun]; push_cast; ring
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have homC : (om : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom.ne'
    refine ⟨hv0, hv10, ?_, ?_⟩
    · intro t ht
      have hIC := hint_fn Cfun hCcont t ht
      have hIS := hint_fn Sfun hScont t ht
      have hd1 := ((hSd t).div_const (om : ℂ)).mul hIC
      have hd2 := ((hCd t).div_const (om : ℂ)).mul hIS
      have hd := (hd1.sub hd2).neg
      have hval : -(((om : ℂ) * Cfun t / (om : ℂ) * IC t + Sfun t / (om : ℂ) * (Cfun t * h t)) -
          (-(om : ℂ) * Sfun t / (om : ℂ) * IS t + Cfun t / (om : ℂ) * (Sfun t * h t))) = v1 t := by
        rw [hv1_eq t ht]
        field_simp [homC]; ring
      rw [hval] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hv_eq s hs
    · intro t ht
      have hIC := hint_fn Cfun hCcont t ht
      have hIS := hint_fn Sfun hScont t ht
      have hd1 := (hCd t).mul hIC
      have hd2 := (hSd t).mul hIS
      have hd := (hd1.add hd2).neg
      have hcs : Cfun t * Cfun t + Sfun t * Sfun t = 1 := by
        simp only [Cfun, Sfun]
        have h1 : Real.cos (t * om) * Real.cos (t * om) + Real.sin (t * om) * Real.sin (t * om) = 1 := by
          simpa [sq] using Real.cos_sq_add_sin_sq (t * om)
        exact_mod_cast h1
      have hval : -((-(om : ℂ) * Sfun t * IC t + Cfun t * (Cfun t * h t)) +
          ((om : ℂ) * Cfun t * IS t + Sfun t * (Sfun t * h t))) =
          -((om ^ 2 : ℝ) : ℂ) * v t - h t := by
        rw [hv_eq t ht]
        have hcs' : Cfun t * (Cfun t * h t) + Sfun t * (Sfun t * h t) = h t := by
          calc Cfun t * (Cfun t * h t) + Sfun t * (Sfun t * h t)
              = (Cfun t * Cfun t + Sfun t * Sfun t) * h t := by ring
            _ = 1 * h t := by rw [hcs]
            _ = h t := one_mul _
        have hsq : ((om ^ 2 : ℝ) : ℂ) = (om : ℂ) * (om : ℂ) := by push_cast; ring
        rw [hsq]
        field_simp [homC]
        linear_combination -hcs'
      rw [hval] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hv1_eq s hs

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-- Product-rule iterated Fréchet derivative norm bound for `(t, x) ↦ a t * expMode n x`. -/
private lemma norm_iteratedFDeriv_mode_prod {k : ℕ} {a : ℝ → ℂ} (ha : ContDiff ℝ k a)
    (n : ℤ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => a q.1 * expMode n q.2) p‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedDeriv i a p.1‖ * |2 * Real.pi * (n : ℝ)| ^ (k - i) := by
  let L1 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L2 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simp [L1, Prod.norm_def]
  have hL2 : ‖L2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simp [L2, Prod.norm_def]
  have hf1 : ContDiff ℝ k (a ∘ L1) := ha.comp L1.contDiff
  have hexp_cd : ContDiff ℝ ∞ (expMode n) := by
    unfold expMode
    have hlin : ContDiff ℝ ∞ (fun x : ℝ => ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
    exact Complex.contDiff_exp.comp hlin
  have hf2 : ContDiff ℝ k (expMode n ∘ L2) := (hexp_cd.of_le (natCast_le_infty k)).comp L2.contDiff
  have hmul := norm_iteratedFDeriv_mul_le hf1 hf2 p (n := k) le_rfl
  refine hmul.trans (Finset.sum_le_sum fun i hi => ?_)
  simp only [Finset.mem_range] at hi
  have hi_le : (i : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast (show i ≤ k by omega)
  have hki_le : ((k - i : ℕ) : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast Nat.sub_le k i
  have hb1 : ‖iteratedFDeriv ℝ i (a ∘ L1) p‖ ≤ ‖iteratedDeriv i a p.1‖ := by
    rw [L1.iteratedFDeriv_comp_right ha p hi_le]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hprod : (∏ _ : Fin i, ‖L1‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL1)
    calc ‖iteratedDeriv i a p.1‖ * ∏ _ : Fin i, ‖L1‖ ≤ ‖iteratedDeriv i a p.1‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖iteratedDeriv i a p.1‖ := mul_one _
  have hexp_deriv : ∀ (j : ℕ) (x : ℝ),
      iteratedDeriv j (expMode n) x = (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ j * expMode n x := by
    intro j
    induction j with
    | zero => intro x; simp [iteratedDeriv_zero]
    | succ j ih =>
        intro x
        rw [iteratedDeriv_succ]
        have heq : iteratedDeriv j (expMode n) =
            fun y => (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ j * expMode n y := funext ih
        rw [heq]
        set c : ℂ := ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I
        have hlin : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        have hd : HasDerivAt (expMode n) (c * expMode n x) x := by
          have h1 := hlin.cexp
          have hfun : (fun y : ℝ => Complex.exp (c * (y : ℂ))) = expMode n := by
            ext y; simp only [expMode, c]; congr 1; push_cast; ring
          have hpt : Complex.exp (c * (x : ℂ)) = expMode n x := congrFun hfun x
          rw [hfun, hpt] at h1
          have hmul1 : expMode n x * (c * 1) = c * expMode n x := by ring
          rwa [hmul1] at h1
        have hdp := hd.const_mul (c ^ j)
        rw [hdp.deriv, pow_succ]; ring
  have hb2 : ‖iteratedFDeriv ℝ (k - i) (expMode n ∘ L2) p‖ ≤ |2 * Real.pi * (n : ℝ)| ^ (k - i) := by
    rw [L2.iteratedFDeriv_comp_right (hexp_cd.of_le (natCast_le_infty k)) p hki_le]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, show L2 p = p.2 from rfl, hexp_deriv (k - i) p.2,
      norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      expMode_norm, mul_one]
    have hprod : (∏ _ : Fin (k - i), ‖L2‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL2)
    calc |2 * Real.pi * (n : ℝ)| ^ (k - i) * ∏ _ : Fin (k - i), ‖L2‖
        ≤ |2 * Real.pi * (n : ℝ)| ^ (k - i) * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = |2 * Real.pi * (n : ℝ)| ^ (k - i) := mul_one _
  have h12 : ‖iteratedFDeriv ℝ i (a ∘ L1) p‖ * ‖iteratedFDeriv ℝ (k - i) (expMode n ∘ L2) p‖ ≤
      ‖iteratedDeriv i a p.1‖ * |2 * Real.pi * (n : ℝ)| ^ (k - i) :=
    mul_le_mul hb1 hb2 (norm_nonneg _) (norm_nonneg _)
  have hc : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (a ∘ L1) p‖ * ‖iteratedFDeriv ℝ (k - i) (expMode n ∘ L2) p‖
      = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i (a ∘ L1) p‖ * ‖iteratedFDeriv ℝ (k - i) (expMode n ∘ L2) p‖) := by ring
    _ ≤ (k.choose i : ℝ) * (‖iteratedDeriv i a p.1‖ * |2 * Real.pi * (n : ℝ)| ^ (k - i)) :=
        mul_le_mul_of_nonneg_left h12 hc
    _ = (k.choose i : ℝ) * ‖iteratedDeriv i a p.1‖ * |2 * Real.pi * (n : ℝ)| ^ (k - i) := by ring



/-! ### Part 4B: Time bootstrap, joint C^∞ regularity, and Fourier PDE for `solV` -/

private lemma contDiffOn_succ_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {p : ℕ} {f f' : ℝ → E}
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (hf' : ContDiffOn ℝ p f' s) :
    ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) f s := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hf'.congr fun t ht => (hd t ht).deriv

private lemma iteratedDeriv_succ_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {f f' : ℝ → E}
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (j : ℕ) {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv (j + 1) f t = iteratedDeriv j f' t := by
  rw [iteratedDeriv_succ']
  exact Filter.EventuallyEq.iteratedDeriv_eq j (by
    filter_upwards [hs.mem_nhds ht] with τ hτ
    exact (hd τ hτ).deriv)

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {p : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ p f s) {j : ℕ} (hj : j < p) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
  induction j generalizing f p with
  | zero =>
      rw [iteratedDeriv_zero, iteratedDeriv_one]
      have h1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) f s :=
        hf.of_le (show ((0 : WithTop ℕ∞) + 1) ≤ (p : WithTop ℕ∞) by exact_mod_cast hj)
      have hdiff := ((contDiffOn_succ_iff_deriv_of_isOpen hs).mp h1).1 t ht
      exact (hdiff.differentiableAt (hs.mem_nhds ht)).hasDerivAt
  | succ j ih =>
      rcases p with _ | p'
      · omega
      · have hderiv_cd : ContDiffOn ℝ p' (deriv f) s :=
          hf.deriv_of_isOpen hs (by exact_mod_cast le_rfl)
        have h := ih hderiv_cd (by omega)
        simpa only [← iteratedDeriv_succ'] using h

private lemma spatialFourier_of_tsum_expMode {g : ℝ → ℝ} {c : ℤ → ℂ}
    (hsum : Summable (fun n : ℤ => ‖c n‖))
    (hg : ∀ x : ℝ, (g x : ℂ) = ∑' n : ℤ, c n * expMode n x) (m : ℤ) :
    OMA.S_arxiv_2604_05938.spatialFourier g m = c m := by
  rw [spatialFourier_eq_expMode]
  have hpt : ∀ x : ℝ, (g x : ℂ) * expMode (-m) x = ∑' n : ℤ, c n * expMode (n - m) x := by
    intro x
    rw [hg x, ← tsum_mul_right]
    congr 1; ext n
    rw [mul_assoc, sub_eq_add_neg, expMode_add]
  simp_rw [hpt, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint : ∀ n : ℤ, Integrable (fun x => c n * expMode (n - m) x) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun n => (continuous_const.mul (continuous_expMode (n - m))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hnorm_sum : Summable (fun n : ℤ => ∫ x in Set.Ioc (0 : ℝ) 1, ‖c n * expMode (n - m) x‖) := by
    refine hsum.congr fun n => ?_
    simp only [norm_mul, expMode_norm, mul_one, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1), sub_zero, one_mul]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm_sum]
  have heach : ∀ n : ℤ, (∫ x in Set.Ioc (0 : ℝ) 1, c n * expMode (n - m) x) =
      if n = m then c m else 0 := by
    intro n
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, integral_expMode_zero_one]
    by_cases hnm : n = m
    · subst hnm; simp
    · have : n - m ≠ 0 := sub_ne_zero.mpr hnm
      simp [hnm, this]
  simp_rw [heach]
  rw [tsum_ite_eq]

private lemma freq_sq_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (n : ℤ) :
    freq β n ^ 2 ≤ 2 * Real.pi * (1 + (n.natAbs : ℝ)) := by
  by_cases hn : n = 0
  · subst hn; simp [freq, Real.zero_rpow hβ0.ne']; positivity
  · have hge1 : (1 : ℝ) ≤ |2 * Real.pi * (n : ℝ)| := by
      have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← natAbs_cast_eq_abs]
      nlinarith [Real.pi_gt_three]
    have hsq : freq β n ^ 2 = |2 * Real.pi * (n : ℝ)| ^ (2 * β) := by
      unfold freq
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    rw [hsq]
    calc |2 * Real.pi * (n : ℝ)| ^ (2 * β)
        ≤ |2 * Real.pi * (n : ℝ)| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      _ = |2 * Real.pi * (n : ℝ)| := Real.rpow_one _
      _ = 2 * Real.pi * (n.natAbs : ℝ) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← natAbs_cast_eq_abs]
      _ ≤ 2 * Real.pi * (1 + (n.natAbs : ℝ)) := by
          have : (0 : ℝ) ≤ 2 * Real.pi := by positivity
          linarith

private lemma freq_sq_eq_rpow {β : ℝ} (n : ℤ) :
    freq β n ^ 2 = |2 * Real.pi * (n : ℝ)| ^ (2 * β) := by
  unfold freq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; push_cast; ring

/-- Helper: reconstruct space-time partial derivatives of a Fourier series with super-polynomial decay. -/
private lemma fourier_series_space_time_smooth {T₀ : ℝ} (hT0 : 0 < T₀) (r : ℕ)
    {v : ℝ → ℝ → ℝ} {hatV : ℝ → ℤ → ℂ}
    (hv_eq : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x, (v t x : ℂ) = ∑' n : ℤ, hatV t n * expMode n x)
    (hhat_cd : ∀ n : ℤ, ContDiffOn ℝ r (fun t => hatV t n) (Set.Ioo (-T₀) T₀))
    (hhat_dec : ∀ j ≤ r, ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ n : ℤ, ‖iteratedDeriv j (fun τ => hatV τ n) t‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m) :
    ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => v τ x) (Set.Ioo (-T₀) T₀)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        ((iteratedDeriv j (fun τ => v τ x) t : ℝ) : ℂ) =
          ∑' n : ℤ, iteratedDeriv j (fun τ => hatV τ n) t * expMode n x) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => v τ x) t)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => v τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => v τ x) p.1) p.2)
        (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => v τ x) t) x| ≤ B := by
  let S2 : ℝ := ∑' n : ℤ, (1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun n => by positivity
  -- Define candidate complex series for (j, m)
  let W : ℕ → ℕ → ℝ → ℝ → ℂ := fun j m t x =>
    ∑' n : ℤ, iteratedDeriv j (fun τ => hatV τ n) t *
      ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * expMode n x)
  have hterm_bound : ∀ j ≤ r, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x (n : ℤ),
        ‖iteratedDeriv j (fun τ => hatV τ n) t *
          ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * expMode n x)‖ ≤
          C * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
    intro j hj m
    obtain ⟨B, hB0, hB⟩ := hhat_dec j hj (m + 2)
    refine ⟨B * (2 * Real.pi) ^ m, by positivity, fun t ht x n => ?_⟩
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, expMode_norm, mul_one]
    have h1 := hB t ht n
    have h2 : |2 * Real.pi * (n : ℝ)| ^ m ≤ (2 * Real.pi) ^ m * (1 + (n.natAbs : ℝ)) ^ m := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← natAbs_cast_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) m) (by positivity)
    have hpos1 : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
    calc ‖iteratedDeriv j (fun τ => hatV τ n) t‖ * |2 * Real.pi * (n : ℝ)| ^ m
        ≤ (B / (1 + (n.natAbs : ℝ)) ^ (m + 2)) * ((2 * Real.pi) ^ m * (1 + (n.natAbs : ℝ)) ^ m) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = B * (2 * Real.pi) ^ m * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
          rw [pow_add]; field_simp [hpos1.ne']
  -- Step 1: time derivatives of `v` match `W j 0`
  have htime : ∀ j ≤ r,
      (∀ x, ContDiffOn ℝ j (fun τ => v τ x) (Set.Ioo (-T₀) T₀)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x, ((iteratedDeriv j (fun τ => v τ x) t : ℝ) : ℂ) = W j 0 t x) := by
    intro j
    induction j with
    | zero =>
        intro _
        have hW0_cont : ContinuousOn (Function.uncurry (W 0 0)) (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) := by
          obtain ⟨C, hC0, hC⟩ := hterm_bound 0 (Nat.zero_le r) 0
          refine continuousOn_tsum (fun n => ?_) (summable_inv_one_add_natAbs_sq.mul_left C)
            (fun n p hp => hC p.1 hp.1 p.2 n)
          have h1 : ContinuousOn (fun p : ℝ × ℝ => hatV p.1 n) (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) :=
            ((hhat_cd n).of_le (show ((0 : ℕ) : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) by exact_mod_cast Nat.zero_le r)).continuousOn.comp
              continuous_fst.continuousOn fun p hp => hp.1
          exact (h1.mul ((continuous_expMode n).comp continuous_snd).continuousOn).congr fun p _ => by
            simp [iteratedDeriv_zero]
        refine ⟨fun x => contDiffOn_zero.mpr ?_, fun t ht x => by simpa [W, iteratedDeriv_zero] using hv_eq t ht x⟩
        have hcomp : ContinuousOn (fun τ => (W 0 0 τ x).re) (Set.Ioo (-T₀) T₀) :=
          Complex.continuous_re.comp_continuousOn
            (hW0_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ => ⟨hτ, trivial⟩)
        exact hcomp.congr fun τ hτ => by
          have := hv_eq τ hτ x
          simp only [W, iteratedDeriv_zero, pow_zero, one_mul]
          rw [← this, Complex.ofReal_re]
    | succ j ih =>
        intro hjr
        obtain ⟨hcd_j, heq_j⟩ := ih (Nat.le_of_succ_le hjr)
        obtain ⟨C, hC0, hC⟩ := hterm_bound (j + 1) hjr 0
        obtain ⟨C0, hC0', hC_prev⟩ := hterm_bound j (Nat.le_of_succ_le hjr) 0
        have hhd_W : ∀ x, ∀ t ∈ Set.Ioo (-T₀) T₀,
            HasDerivAt (fun τ => W j 0 τ x) (W (j + 1) 0 t x) t := by
          intro x t ht
          have hg : ∀ (n : ℤ) (y : ℝ), y ∈ Set.Ioo (-T₀) T₀ →
              HasDerivAt (fun τ => iteratedDeriv j (fun s => hatV s n) τ * (1 * expMode n x))
                (iteratedDeriv (j + 1) (fun s => hatV s n) y * (1 * expMode n x)) y := fun n y hy =>
            (hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_Ioo (hhat_cd n) (by omega) hy).mul_const _
          have hg0 : Summable (fun n : ℤ => iteratedDeriv j (fun s => hatV s n) 0 * (1 * expMode n x)) :=
            Summable.of_norm_bounded (summable_inv_one_add_natAbs_sq.mul_left C0) fun n => by
              simpa [pow_zero] using hC_prev 0 ⟨by linarith, hT0⟩ x n
          have hts := hasDerivAt_tsum_of_isPreconnected
            (summable_inv_one_add_natAbs_sq.mul_left C) isOpen_Ioo (convex_Ioo (-T₀) T₀).isPreconnected
            hg (fun n y hy => by simpa [pow_zero] using hC y hy x n)
            ⟨by linarith, hT0⟩ hg0 ht
          simpa [W, pow_zero] using hts
        have hhd_real : ∀ x, ∀ t ∈ Set.Ioo (-T₀) T₀,
            HasDerivAt (iteratedDeriv j (fun τ => v τ x)) (W (j + 1) 0 t x).re t := by
          intro x t ht
          have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hhd_W x t ht)
          refine h1.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
          simp only [Function.comp_apply, Complex.reCLM_apply, ← heq_j τ hτ x, Complex.ofReal_re]
        have hre_eq : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
            ((iteratedDeriv (j + 1) (fun τ => v τ x) t : ℝ) : ℂ) = W (j + 1) 0 t x := by
          intro t ht x
          have h1 : HasDerivAt (fun τ => ((iteratedDeriv j (fun s => v s x) τ : ℝ) : ℂ))
              ((iteratedDeriv (j + 1) (fun s => v s x) t : ℝ) : ℂ) t := by
            have hd := hhd_real x t ht
            have heq : iteratedDeriv (j + 1) (fun s => v s x) t = (W (j + 1) 0 t x).re := by
              rw [iteratedDeriv_succ]; exact hd.deriv
            rw [heq]
            exact hd.ofReal_comp
          have h2 : HasDerivAt (fun τ => ((iteratedDeriv j (fun s => v s x) τ : ℝ) : ℂ)) (W (j + 1) 0 t x) t := by
            refine (hhd_W x t ht).congr_of_eventuallyEq ?_
            filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
            exact heq_j τ hτ x
          exact h1.unique h2
        have hW_succ_cont' : ContinuousOn (fun p : ℝ × ℝ => W (j + 1) 0 p.1 p.2) (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) := by
          refine continuousOn_tsum (fun n => ?_) (summable_inv_one_add_natAbs_sq.mul_left C)
            (fun n p hp => hC p.1 hp.1 p.2 n)
          have h1 : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv (j + 1) (fun s => hatV s n) p.1)
              (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) := by
            have hcd_n : ContDiffOn ℝ (j + 1) (fun s => hatV s n) (Set.Ioo (-T₀) T₀) :=
              (hhat_cd n).of_le (by exact_mod_cast hjr)
            have hcont_t : ContinuousOn (iteratedDeriv (j + 1) (fun s => hatV s n)) (Set.Ioo (-T₀) T₀) := by
              have hiter_cd : ∀ (k : ℕ) (f : ℝ → ℂ), ContDiffOn ℝ k f (Set.Ioo (-T₀) T₀) →
                  ContinuousOn (iteratedDeriv k f) (Set.Ioo (-T₀) T₀) := by
                intro k
                induction k with
                | zero => intro f hf; simpa [iteratedDeriv_zero] using hf.continuousOn
                | succ k ihk =>
                    intro f hf
                    rw [iteratedDeriv_succ']
                    exact ihk (deriv f) (hf.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl))
              exact hiter_cd (j + 1) _ hcd_n
            exact hcont_t.comp continuous_fst.continuousOn fun p hp => hp.1
          exact (h1.mul ((continuous_expMode n).comp continuous_snd).continuousOn).congr fun p _ => by
            simp [pow_zero]
        have hcd_succ : ∀ x, ContDiffOn ℝ (j + 1) (fun τ => v τ x) (Set.Ioo (-T₀) T₀) := by
          intro x
          have hlift : ∀ (k : ℕ) (g : ℝ → ℝ),
              ContDiffOn ℝ k g (Set.Ioo (-T₀) T₀) →
              (∀ t ∈ Set.Ioo (-T₀) T₀, HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t) →
              ContinuousOn (iteratedDeriv (k + 1) g) (Set.Ioo (-T₀) T₀) →
              ContDiffOn ℝ (k + 1) g (Set.Ioo (-T₀) T₀) := by
            intro k
            induction k with
            | zero =>
                intro g _ hd hc
                have h0 : ContDiffOn ℝ (0 : ℕ) (iteratedDeriv 1 g) (Set.Ioo (-T₀) T₀) := contDiffOn_zero.mpr hc
                exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo (fun t ht => by simpa [iteratedDeriv_zero] using hd t ht) h0
            | succ k ihk =>
                intro g hg hd hc
                have hdg : ContDiffOn ℝ k (deriv g) (Set.Ioo (-T₀) T₀) :=
                  hg.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl)
                have hrew : ∀ m : ℕ, iteratedDeriv m (deriv g) = iteratedDeriv (m + 1) g := fun m =>
                  (iteratedDeriv_succ' (n := m) (f := g)).symm
                have hdg' : ContDiffOn ℝ (k + 1) (deriv g) (Set.Ioo (-T₀) T₀) :=
                  ihk (deriv g) hdg (fun t ht => by rw [hrew k, hrew (k + 1)]; exact hd t ht)
                    (by rw [hrew (k + 1)]; exact hc)
                exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo
                  (fun t ht => ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
                    (by simpa [Nat.cast_succ] using hg)).1 t ht |>.differentiableAt (isOpen_Ioo.mem_nhds ht) |>.hasDerivAt)
                  hdg'
          apply hlift j (fun τ => v τ x) (hcd_j x)
          · intro t ht
            have h1 := hhd_real x t ht
            have h2 := hre_eq t ht x
            have h3 : (W (j + 1) 0 t x).re = iteratedDeriv (j + 1) (fun τ => v τ x) t := by
              rw [← h2, Complex.ofReal_re]
            rwa [h3] at h1
          · have hcomp : ContinuousOn (fun τ => (W (j + 1) 0 τ x).re) (Set.Ioo (-T₀) T₀) :=
              (Complex.continuous_re.comp_continuousOn
                (hW_succ_cont'.comp (continuous_id.prodMk continuous_const).continuousOn
                  fun τ hτ => ⟨hτ, trivial⟩)).congr fun _ _ => rfl
            exact hcomp.congr fun τ hτ => by dsimp only; rw [← hre_eq τ hτ x, Complex.ofReal_re]
        exact ⟨hcd_succ, hre_eq⟩
  -- Step 2: spatial derivatives of `x ↦ iteratedDeriv j (v · x) t` match `(W j m t x).re`
  intro j hjr m
  obtain ⟨hcd_j, heq_j⟩ := htime j hjr
  have hspace : ∀ k : ℕ,
      (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ k (fun x => iteratedDeriv j (fun τ => v τ x) t)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        ((iteratedDeriv k (fun x => iteratedDeriv j (fun τ => v τ x) t) x : ℝ) : ℂ) = W j k t x) ∧
      ContinuousOn (Function.uncurry (W j k)) (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) := by
    intro k
    induction k with
    | zero =>
        obtain ⟨C, hC0, hC⟩ := hterm_bound j hjr 0
        have hW_c : ContinuousOn (Function.uncurry (W j 0)) (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) := by
          refine continuousOn_tsum (fun n => ?_) (summable_inv_one_add_natAbs_sq.mul_left C)
            (fun n p hp => hC p.1 hp.1 p.2 n)
          have hiter_c : ContinuousOn (iteratedDeriv j (fun s => hatV s n)) (Set.Ioo (-T₀) T₀) := by
            have hiter_cd : ∀ (q : ℕ) (f : ℝ → ℂ), ContDiffOn ℝ q f (Set.Ioo (-T₀) T₀) →
                ContinuousOn (iteratedDeriv q f) (Set.Ioo (-T₀) T₀) := by
              intro q
              induction q with
              | zero => intro f hf; simpa [iteratedDeriv_zero] using hf.continuousOn
              | succ q ihq =>
                  intro f hf
                  rw [iteratedDeriv_succ']
                  exact ihq (deriv f) (hf.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl))
            exact hiter_cd j _ ((hhat_cd n).of_le (by exact_mod_cast hjr))
          exact ((hiter_c.comp continuous_fst.continuousOn fun p hp => hp.1).mul
            ((continuous_expMode n).comp continuous_snd).continuousOn).congr fun p _ => by
              simp [pow_zero]
        refine ⟨fun t ht => contDiff_zero.mpr ?_, fun t ht x => by simpa [iteratedDeriv_zero] using heq_j t ht x, hW_c⟩
        have hc : Continuous (fun x => (W j 0 t x).re) :=
          Complex.continuous_re.comp
            (hW_c.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, trivial⟩)
        exact hc.congr fun x => by rw [← heq_j t ht x, Complex.ofReal_re]
    | succ k ihk =>
        obtain ⟨hcd_k, heq_k, hWc_k⟩ := ihk
        obtain ⟨C, hC0, hC⟩ := hterm_bound j hjr (k + 1)
        obtain ⟨C0, hC0', hC_prev⟩ := hterm_bound j hjr k
        have hW_c : ContinuousOn (Function.uncurry (W j (k + 1))) (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) := by
          refine continuousOn_tsum (fun n => ?_) (summable_inv_one_add_natAbs_sq.mul_left C)
            (fun n p hp => hC p.1 hp.1 p.2 n)
          have hiter_c : ContinuousOn (iteratedDeriv j (fun s => hatV s n)) (Set.Ioo (-T₀) T₀) := by
            have hiter_cd : ∀ (q : ℕ) (f : ℝ → ℂ), ContDiffOn ℝ q f (Set.Ioo (-T₀) T₀) →
                ContinuousOn (iteratedDeriv q f) (Set.Ioo (-T₀) T₀) := by
              intro q
              induction q with
              | zero => intro f hf; simpa [iteratedDeriv_zero] using hf.continuousOn
              | succ q ihq =>
                  intro f hf
                  rw [iteratedDeriv_succ']
                  exact ihq (deriv f) (hf.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl))
            exact hiter_cd j _ ((hhat_cd n).of_le (by exact_mod_cast hjr))
          exact (hiter_c.comp continuous_fst.continuousOn fun p hp => hp.1).mul
            (continuous_const.mul ((continuous_expMode n).comp continuous_snd)).continuousOn
        have hhd_x : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
            HasDerivAt (fun y => W j k t y) (W j (k + 1) t x) x := by
          intro t ht x
          have hg : ∀ (n : ℤ) (y : ℝ),
              HasDerivAt (fun z => iteratedDeriv j (fun τ => hatV τ n) t *
                ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ k * expMode n z))
                (iteratedDeriv j (fun τ => hatV τ n) t *
                  ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ (k + 1) * expMode n y)) y := by
            intro n y
            set c : ℂ := ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I
            have hlin : HasDerivAt (fun z : ℝ => c * (z : ℂ)) (c * 1) y := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
            have hexp : HasDerivAt (expMode n) (c * expMode n y) y := by
              have h1 := hlin.cexp
              have hfun : (fun z : ℝ => Complex.exp (c * (z : ℂ))) = expMode n := by
                ext z; simp only [expMode, c]; congr 1; push_cast; ring
              have hpt : Complex.exp (c * (y : ℂ)) = expMode n y := congrFun hfun y
              rw [hfun, hpt] at h1
              have hval : expMode n y * (c * 1) = c * expMode n y := by ring
              rwa [hval] at h1
            have hd := (hexp.const_mul (c ^ k)).const_mul (iteratedDeriv j (fun τ => hatV τ n) t)
            have hval : iteratedDeriv j (fun τ => hatV τ n) t * (c ^ k * (c * expMode n y)) =
                iteratedDeriv j (fun τ => hatV τ n) t * (c ^ (k + 1) * expMode n y) := by
              rw [pow_succ]; ring
            rwa [hval] at hd
          have hg0 : Summable (fun n : ℤ => iteratedDeriv j (fun τ => hatV τ n) t *
              ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ k * expMode n 0)) :=
            Summable.of_norm_bounded (summable_inv_one_add_natAbs_sq.mul_left C0) fun n => hC_prev t ht 0 n
          exact hasDerivAt_tsum (summable_inv_one_add_natAbs_sq.mul_left C) hg
            (fun n y => hC t ht y n) hg0 x
        have hhd_real : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
            HasDerivAt (iteratedDeriv k (fun y => iteratedDeriv j (fun τ => v τ y) t))
              (W j (k + 1) t x).re x := by
          intro t ht x
          have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hhd_x t ht x)
          have hfun : (fun y => (W j k t y).re) =
              iteratedDeriv k (fun y => iteratedDeriv j (fun τ => v τ y) t) := by
            ext y; rw [← heq_k t ht y, Complex.ofReal_re]
          simpa only [Function.comp_def, Complex.reCLM_apply, hfun] using h1
        have heq_succ : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
            ((iteratedDeriv (k + 1) (fun y => iteratedDeriv j (fun τ => v τ y) t) x : ℝ) : ℂ) = W j (k + 1) t x := by
          intro t ht x
          have h1 : HasDerivAt (fun y => ((iteratedDeriv k (fun z => iteratedDeriv j (fun τ => v τ z) t) y : ℝ) : ℂ))
              ((iteratedDeriv (k + 1) (fun z => iteratedDeriv j (fun τ => v τ z) t) x : ℝ) : ℂ) x := by
            have hd := hhd_real t ht x
            have heq : iteratedDeriv (k + 1) (fun z => iteratedDeriv j (fun τ => v τ z) t) x =
                (W j (k + 1) t x).re := by rw [iteratedDeriv_succ]; exact hd.deriv
            rw [heq]; exact hd.ofReal_comp
          have h2 : HasDerivAt (fun y => ((iteratedDeriv k (fun z => iteratedDeriv j (fun τ => v τ z) t) y : ℝ) : ℂ))
              (W j (k + 1) t x) x := by
            have hfun : (fun y => ((iteratedDeriv k (fun z => iteratedDeriv j (fun τ => v τ z) t) y : ℝ) : ℂ)) =
                fun y => W j k t y := by ext y; exact heq_k t ht y
            rw [hfun]; exact hhd_x t ht x
          exact h1.unique h2
        refine ⟨fun t ht => contDiff_of_forall_hasDerivAt (hcd_k t ht) ?_ ?_, heq_succ, hW_c⟩
        · intro x
          have h1 := hhd_real t ht x
          have h3 : (W j (k + 1) t x).re = iteratedDeriv (k + 1) (fun y => iteratedDeriv j (fun τ => v τ y) t) x := by
            rw [← heq_succ t ht x, Complex.ofReal_re]
          rwa [h3] at h1
        · have hc : Continuous (fun x => (W j (k + 1) t x).re) :=
            Complex.continuous_re.comp
              (hW_c.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, trivial⟩)
          exact hc.congr fun x => by rw [← heq_succ t ht x, Complex.ofReal_re]
  obtain ⟨hcd_m, heq_m, hWc_m⟩ := hspace m
  obtain ⟨Cm, hCm0, hCm⟩ := hterm_bound j hjr m
  refine ⟨hcd_j, fun t ht x => by simpa [W, pow_zero] using heq_j t ht x, hcd_m, ?_, ?_,
    ⟨Cm * S2, by positivity, ?_⟩⟩
  · intro t ht x
    have h1 := heq_j t ht (x + 1)
    have h2 := heq_j t ht x
    have hW_per : W j 0 t (x + 1) = W j 0 t x := by
      simp only [W]; congr 1; ext n; rw [expMode_periodic n x]
    rw [hW_per, ← h2] at h1
    exact Complex.ofReal_injective h1
  · exact (Complex.continuous_re.comp_continuousOn hWc_m).congr fun p hp => by
      simp only [Function.comp_apply, Function.uncurry, ← heq_m p.1 hp.1 p.2, Complex.ofReal_re]
  · intro t ht x
    have hnorm : |iteratedDeriv m (fun y => iteratedDeriv j (fun τ => v τ y) t) x| = ‖W j m t x‖ := by
      rw [← heq_m t ht x, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hle := norm_tsum_le_tsum_norm ((Summable.of_norm_bounded
      (summable_inv_one_add_natAbs_sq.mul_left Cm) fun n => hCm t ht x n).norm)
    refine hle.trans ?_
    calc ∑' n : ℤ, ‖iteratedDeriv j (fun τ => hatV τ n) t *
            ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * expMode n x)‖
        ≤ ∑' n : ℤ, Cm * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) :=
          Summable.tsum_le_tsum (fun n => hCm t ht x n)
            (Summable.of_norm_bounded (summable_inv_one_add_natAbs_sq.mul_left Cm) fun n => hCm t ht x n).norm
            (summable_inv_one_add_natAbs_sq.mul_left Cm)
      _ = Cm * S2 := tsum_mul_left

/-- Helper: Fourier coefficients of a smooth 1-periodic space-time function `H(t, x)` are `C^r` in `t`
with super-polynomial decay of all time derivatives up to order `r`. -/
private lemma spatialFourier_time_smooth_decay {T₀ : ℝ} (r : ℕ) {H : ℝ → ℝ → ℝ}
    (hH : ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => H τ x) (Set.Ioo (-T₀) T₀)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => H τ x) t)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => H τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => H τ x) p.1) p.2)
        (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => H τ x) t) x| ≤ B) :
    (∀ n : ℤ, ContDiffOn ℝ r (fun t => OMA.S_arxiv_2604_05938.spatialFourier (H t) n) (Set.Ioo (-T₀) T₀)) ∧
    (∀ j ≤ r, ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ n : ℤ,
        ‖iteratedDeriv j (fun τ => OMA.S_arxiv_2604_05938.spatialFourier (H τ) n) t‖ ≤
          B / (1 + (n.natAbs : ℝ)) ^ m) := by
  -- Show for every j < r and n, differentiating `t ↦ spatialFourier (iteratedDeriv j (H · x) t) n` commutes with ∫
  have hderiv_step : ∀ j < r, ∀ n : ℤ, ∀ t ∈ Set.Ioo (-T₀) T₀,
      HasDerivAt (fun τ => OMA.S_arxiv_2604_05938.spatialFourier (fun x => iteratedDeriv j (fun s => H s x) τ) n)
        (OMA.S_arxiv_2604_05938.spatialFourier (fun x => iteratedDeriv (j + 1) (fun s => H s x) t) n) t := by
    intro j hj n t ht
    obtain ⟨_, hcd_j, _, _, ⟨Bj, hBj0, hBj⟩⟩ := hH j (Nat.le_of_lt hj) 0
    obtain ⟨hcd_t, hcd_j1, _, _, ⟨Bj1, hBj10, hBj1⟩⟩ := hH (j + 1) hj 0
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := (0 : ℝ)) (b := 1)
      (F := fun τ x => ((iteratedDeriv j (fun s => H s x) τ : ℝ) : ℂ) * expMode (-n) x)
      (F' := fun τ x => ((iteratedDeriv (j + 1) (fun s => H s x) τ : ℝ) : ℂ) * expMode (-n) x)
      (bound := fun _ => Bj1)
      (s := Set.Ioo (-T₀) T₀) (x₀ := t) (isOpen_Ioo.mem_nhds ht)
      (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        exact ((Complex.continuous_ofReal.comp (hcd_j τ hτ).continuous).mul
          (continuous_expMode (-n))).aestronglyMeasurable)
      (((Complex.continuous_ofReal.comp (hcd_j t ht).continuous).mul
        (continuous_expMode (-n))).intervalIntegrable _ _)
      (((Complex.continuous_ofReal.comp (hcd_j1 t ht).continuous).mul
        (continuous_expMode (-n))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x _ τ hτ => by
        rw [norm_mul, expMode_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        simpa [iteratedDeriv_zero] using hBj1 τ hτ x)
      (intervalIntegrable_const)
      (Filter.Eventually.of_forall fun x _ τ hτ =>
        ((hasDerivAt_iteratedDeriv_of_contDiffOn isOpen_Ioo (hcd_t x) (Nat.lt_succ_self j) hτ).ofReal_comp).mul_const _)
    simpa only [← spatialFourier_eq_expMode] using h.2
  have hiter_eq : ∀ j ≤ r, ∀ n : ℤ,
      ContDiffOn ℝ j (fun τ => OMA.S_arxiv_2604_05938.spatialFourier (H τ) n) (Set.Ioo (-T₀) T₀) ∧
      ∀ t ∈ Set.Ioo (-T₀) T₀,
        iteratedDeriv j (fun τ => OMA.S_arxiv_2604_05938.spatialFourier (H τ) n) t =
          OMA.S_arxiv_2604_05938.spatialFourier (fun x => iteratedDeriv j (fun s => H s x) t) n := by
    intro j hj n
    induction j with
    | zero =>
        obtain ⟨_, _, _, hcont0, _⟩ := hH 0 (Nat.zero_le r) 0
        have hc : ContinuousOn (fun τ => OMA.S_arxiv_2604_05938.spatialFourier (H τ) n) (Set.Ioo (-T₀) T₀) := by
          rw [continuousOn_iff_continuous_domRestrict]
          let g : (Set.Ioo (-T₀) T₀) → ℝ → ℂ := fun τ x => (H τ.1 x : ℂ) * expMode (-n) x
          have hg : Continuous (Function.uncurry g) := by
            have h1 : Continuous (fun p : (Set.Ioo (-T₀) T₀) × ℝ => H p.1.1 p.2) := by
              have hc' : ContinuousOn (Function.uncurry H) (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) :=
                hcont0.congr fun p _ => by simp [iteratedDeriv_zero, Function.uncurry]
              exact hc'.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
                fun p => ⟨p.1.2, trivial⟩
            exact ((Complex.continuous_ofReal.comp h1).mul ((continuous_expMode (-n)).comp continuous_snd)).congr fun _ => rfl
          have hint_c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 1
          exact hint_c.congr fun τ => (spatialFourier_eq_expMode (H τ.1) n).symm
        exact ⟨contDiffOn_zero.mpr hc, fun t _ => by simp [iteratedDeriv_zero]⟩
    | succ j ih =>
        obtain ⟨hcd_j, heq_j⟩ := ih (Nat.le_of_succ_le hj)
        have hhd : ∀ t ∈ Set.Ioo (-T₀) T₀,
            HasDerivAt (iteratedDeriv j (fun τ => OMA.S_arxiv_2604_05938.spatialFourier (H τ) n))
              (OMA.S_arxiv_2604_05938.spatialFourier (fun x => iteratedDeriv (j + 1) (fun s => H s x) t) n) t := by
          intro t ht
          refine (hderiv_step j hj n t ht).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
          exact heq_j τ hτ
        have heq_succ : ∀ t ∈ Set.Ioo (-T₀) T₀,
            iteratedDeriv (j + 1) (fun τ => OMA.S_arxiv_2604_05938.spatialFourier (H τ) n) t =
              OMA.S_arxiv_2604_05938.spatialFourier (fun x => iteratedDeriv (j + 1) (fun s => H s x) t) n := by
          intro t ht
          rw [iteratedDeriv_succ]
          exact (hhd t ht).deriv
        obtain ⟨_, _, _, hcont_j1, _⟩ := hH (j + 1) hj 0
        have hc_j1 : ContinuousOn (fun τ => OMA.S_arxiv_2604_05938.spatialFourier
            (fun x => iteratedDeriv (j + 1) (fun s => H s x) τ) n) (Set.Ioo (-T₀) T₀) := by
          rw [continuousOn_iff_continuous_domRestrict]
          let g : (Set.Ioo (-T₀) T₀) → ℝ → ℂ := fun τ x =>
            ((iteratedDeriv (j + 1) (fun s => H s x) τ.1 : ℝ) : ℂ) * expMode (-n) x
          have hg : Continuous (Function.uncurry g) := by
            have h1 : Continuous (fun p : (Set.Ioo (-T₀) T₀) × ℝ =>
                iteratedDeriv (j + 1) (fun s => H s p.2) p.1.1) := by
              have hc' : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv (j + 1) (fun s => H s p.2) p.1)
                  (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) :=
                hcont_j1.congr fun p _ => by simp [iteratedDeriv_zero]
              exact (hc'.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
                fun p => ⟨p.1.2, trivial⟩).congr fun _ => rfl
            exact ((Complex.continuous_ofReal.comp h1).mul ((continuous_expMode (-n)).comp continuous_snd)).congr fun _ => rfl
          have hint_c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 1
          exact hint_c.congr fun τ => (spatialFourier_eq_expMode _ n).symm
        have hlift : ∀ (k : ℕ) (g : ℝ → ℂ),
            ContDiffOn ℝ k g (Set.Ioo (-T₀) T₀) →
            (∀ t ∈ Set.Ioo (-T₀) T₀, HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t) →
            ContinuousOn (iteratedDeriv (k + 1) g) (Set.Ioo (-T₀) T₀) →
            ContDiffOn ℝ (k + 1) g (Set.Ioo (-T₀) T₀) := by
          intro k
          induction k with
          | zero =>
              intro g _ hd hc
              exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo
                (fun t ht => by simpa [iteratedDeriv_zero] using hd t ht) (contDiffOn_zero.mpr hc)
          | succ k ihk =>
              intro g hg hd hc
              have hdg : ContDiffOn ℝ k (deriv g) (Set.Ioo (-T₀) T₀) :=
                hg.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl)
              have hrew : ∀ m : ℕ, iteratedDeriv m (deriv g) = iteratedDeriv (m + 1) g := fun m =>
                (iteratedDeriv_succ' (n := m) (f := g)).symm
              have hdg' := ihk (deriv g) hdg (fun t ht => by rw [hrew k, hrew (k + 1)]; exact hd t ht)
                (by rw [hrew (k + 1)]; exact hc)
              exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo
                (fun t ht => ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
                  (by simpa [Nat.cast_succ] using hg)).1 t ht |>.differentiableAt (isOpen_Ioo.mem_nhds ht) |>.hasDerivAt)
                hdg'
        refine ⟨hlift j _ hcd_j (fun t ht => by rw [heq_succ t ht]; exact hhd t ht)
          (hc_j1.congr fun t ht => heq_succ t ht), heq_succ⟩
  refine ⟨fun n => (hiter_eq r le_rfl n).1, fun j hj m => ?_⟩
  obtain ⟨_, _, _, _, ⟨B0, hB0, hB0_le⟩⟩ := hH j hj 0
  obtain ⟨_, hcd_m, hper_j, _, ⟨Bm, hBm, hBm_le⟩⟩ := hH j hj m
  refine ⟨B0 + Bm, by positivity, fun t ht n => ?_⟩
  rw [(hiter_eq j hj n).2 t ht]
  exact norm_spatialFourier_decay m (hcd_m t ht) (hper_j t ht) hB0 hBm
    (fun x => by simpa [iteratedDeriv_zero] using hB0_le t ht x) (hBm_le t ht) n

/-- Helper: cubic power preserves the space-time smooth + bounded property up to time order `r`. -/
private lemma space_time_smooth_add_cube {T₀ : ℝ} (r : ℕ) {z₀ v : ℝ → ℝ → ℝ}
    (hz : ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x) (Set.Ioo (-T₀) T₀)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) p.1) p.2)
        (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) x| ≤ B)
    (hv : ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => v τ x) (Set.Ioo (-T₀) T₀)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => v τ x) t)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => v τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => v τ x) p.1) p.2)
        (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => v τ x) t) x| ≤ B) :
    let H : ℝ → ℝ → ℝ := fun t x => (z₀ t x + v t x) ^ 3
    ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => H τ x) (Set.Ioo (-T₀) T₀)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => H τ x) t)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => H τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => H τ x) p.1) p.2)
        (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => H τ x) t) x| ≤ B := by
  dsimp only
  -- First prove the property is closed under addition and multiplication
  have hmul : ∀ {f g : ℝ → ℝ → ℝ},
      (∀ j ≤ r, ∀ m : ℕ,
        (∀ x, ContDiffOn ℝ j (fun τ => f τ x) (Set.Ioo (-T₀) T₀)) ∧
        (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => f τ x) t)) ∧
        (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => f τ x) t) 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => f τ x) p.1) p.2)
          (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
          |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => f τ x) t) x| ≤ B) →
      (∀ j ≤ r, ∀ m : ℕ,
        (∀ x, ContDiffOn ℝ j (fun τ => g τ x) (Set.Ioo (-T₀) T₀)) ∧
        (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => g τ x) t)) ∧
        (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => g τ x) t) 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => g τ x) p.1) p.2)
          (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
          |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => g τ x) t) x| ≤ B) →
      ∀ j ≤ r, ∀ m : ℕ,
        (∀ x, ContDiffOn ℝ j (fun τ => f τ x * g τ x) (Set.Ioo (-T₀) T₀)) ∧
        (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t)) ∧
        (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t) 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) p.1) p.2)
          (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
          |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t) x| ≤ B := by
    intro f g hf hg j hj m
    have htime_cd : ∀ x, ContDiffOn ℝ j (fun τ => f τ x * g τ x) (Set.Ioo (-T₀) T₀) := fun x =>
      ((hf j hj 0).1 x).mul ((hg j hj 0).1 x)
    have hleib_t : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        iteratedDeriv j (fun τ => f τ x * g τ x) t =
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            iteratedDeriv i (fun τ => f τ x) t * iteratedDeriv (j - i) (fun τ => g τ x) t := by
      intro t ht x
      have hf1 : ContDiffAt ℝ j (fun τ => f τ x) t := ((hf j hj 0).1 x).contDiffAt (isOpen_Ioo.mem_nhds ht)
      have hg1 : ContDiffAt ℝ j (fun τ => g τ x) t := ((hg j hj 0).1 x).contDiffAt (isOpen_Ioo.mem_nhds ht)
      exact iteratedDeriv_fun_mul hf1 hg1
    have hsp_cd : ∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t) := by
      intro t ht
      have hfun : (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t) =
          fun x => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            iteratedDeriv i (fun τ => f τ x) t * iteratedDeriv (j - i) (fun τ => g τ x) t :=
        funext (hleib_t t ht)
      rw [hfun]
      exact ContDiff.sum fun i hi => by
        simp only [Finset.mem_range] at hi
        exact (contDiff_const.mul ((hf i (by omega) m).2.1 t ht)).mul ((hg (j - i) (by omega) m).2.1 t ht)
    have hper : ∀ t ∈ Set.Ioo (-T₀) T₀,
        Function.Periodic (fun x => iteratedDeriv j (fun τ => f τ x * g τ x) t) 1 := by
      intro t ht x
      dsimp only
      rw [hleib_t t ht (x + 1), hleib_t t ht x]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have hfp := (hf i (by omega) 0).2.2.1 t ht x
      have hgp := (hg (j - i) (by omega) 0).2.2.1 t ht x
      dsimp only at hfp hgp
      rw [hfp, hgp]
    have hleib_xm : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        iteratedDeriv m (fun y => iteratedDeriv j (fun τ => f τ y * g τ y) t) x =
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
              iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) t) x *
              iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) t) x := by
      intro t ht x
      have hfun : (fun y => iteratedDeriv j (fun τ => f τ y * g τ y) t) =
          ∑ i ∈ Finset.range (j + 1), (fun y => (j.choose i : ℝ) *
            (iteratedDeriv i (fun τ => f τ y) t * iteratedDeriv (j - i) (fun τ => g τ y) t)) := by
        ext y; simp only [Finset.sum_apply]; rw [hleib_t t ht y]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfun, iteratedDeriv_sum (fun i hi => by
        simp only [Finset.mem_range] at hi
        exact (contDiff_const.mul (((hf i (by omega) m).2.1 t ht).mul ((hg (j - i) (by omega) m).2.1 t ht))).contDiffAt)]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [iteratedDeriv_const_mul_field]
      congr 1
      exact iteratedDeriv_fun_mul ((hf i (by omega) m).2.1 t ht).contDiffAt
        ((hg (j - i) (by omega) m).2.1 t ht).contDiffAt
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ => iteratedDeriv m (fun y => iteratedDeriv j (fun τ => f τ y * g τ y) p.1) p.2)
        (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) := by
      have hsum_c : ContinuousOn (fun p : ℝ × ℝ =>
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
              iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) p.1) p.2 *
              iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) p.1) p.2)
          (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) := by
        refine continuousOn_finset_sum _ fun i hi => continuousOn_const.mul ?_
        simp only [Finset.mem_range] at hi
        refine continuousOn_finset_sum _ fun l hl => ?_
        simp only [Finset.mem_range] at hl
        exact (continuousOn_const.mul (hf i (by omega) l).2.2.2.1).mul (hg (j - i) (by omega) (m - l)).2.2.2.1
      exact hsum_c.congr fun p hp => hleib_xm p.1 hp.1 p.2
    have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        |iteratedDeriv m (fun y => iteratedDeriv j (fun τ => f τ y * g τ y) t) x| ≤ B := by
      have hterm_b : ∀ i l : ℕ,
          ∃ Bijl : ℝ, 0 ≤ Bijl ∧ ∀ (hi : i ∈ Finset.range (j + 1)) (hl : l ∈ Finset.range (m + 1)),
            ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
              |(j.choose i : ℝ) * ((m.choose l : ℝ) *
                iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) t) x *
                iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) t) x)| ≤ Bijl := by
        intro i l
        by_cases hi : i ∈ Finset.range (j + 1)
        · by_cases hl : l ∈ Finset.range (m + 1)
          · have hi' : i ≤ j := by simp only [Finset.mem_range] at hi; omega
            have hl' : l ≤ m := by simp only [Finset.mem_range] at hl; omega
            obtain ⟨Bf, hBf0, hBf⟩ := (hf i (by omega) l).2.2.2.2
            obtain ⟨Bg, hBg0, hBg⟩ := (hg (j - i) (by omega) (m - l)).2.2.2.2
            refine ⟨(j.choose i : ℝ) * ((m.choose l : ℝ) * Bf * Bg), by positivity, fun _ _ t ht x => ?_⟩
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
            have h1 : (m.choose l : ℝ) * |iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) t) x| *
                |iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) t) x| ≤
                (m.choose l : ℝ) * Bf * Bg :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hBf t ht x) (Nat.cast_nonneg _))
                (hBg t ht x) (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          · exact ⟨0, le_rfl, fun _ hl' => (hl hl').elim⟩
        · exact ⟨0, le_rfl, fun hi' => (hi hi').elim⟩
      choose Bijl hBijl0 hBijl using hterm_b
      refine ⟨∑ i ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (m + 1), Bijl i l,
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hBijl0 i l, fun t ht x => ?_⟩
      rw [hleib_xm t ht x]
      calc |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
                iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) t) x *
                iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) t) x|
          ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) *
              ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
                iteratedDeriv l (fun y => iteratedDeriv i (fun τ => f τ y) t) x *
                iteratedDeriv (m - l) (fun y => iteratedDeriv (j - i) (fun τ => g τ y) t) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (m + 1), Bijl i l := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mul_sum]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun l hl => hBijl i l hi hl t ht x)
    exact ⟨htime_cd, hsp_cd, hper, hcont, hbound⟩
  -- Next prove closure under addition
  have hadd : ∀ j ≤ r, ∀ m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x + v τ x) (Set.Ioo (-T₀) T₀)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x + v τ x) t)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x + v τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x + v τ x) p.1) p.2)
        (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x + v τ x) t) x| ≤ B := by
    intro j hj m
    have heq_t : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        iteratedDeriv j (fun τ => z₀ τ x + v τ x) t =
          iteratedDeriv j (fun τ => z₀ τ x) t + iteratedDeriv j (fun τ => v τ x) t := fun t ht x =>
      iteratedDeriv_fun_add (((hz j hj 0).1 x).contDiffAt (isOpen_Ioo.mem_nhds ht))
        (((hv j hj 0).1 x).contDiffAt (isOpen_Ioo.mem_nhds ht))
    have heq_xm : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        iteratedDeriv m (fun y => iteratedDeriv j (fun τ => z₀ τ y + v τ y) t) x =
          iteratedDeriv m (fun y => iteratedDeriv j (fun τ => z₀ τ y) t) x +
          iteratedDeriv m (fun y => iteratedDeriv j (fun τ => v τ y) t) x := by
      intro t ht x
      have hfun : (fun y => iteratedDeriv j (fun τ => z₀ τ y + v τ y) t) =
          fun y => iteratedDeriv j (fun τ => z₀ τ y) t + iteratedDeriv j (fun τ => v τ y) t :=
        funext (heq_t t ht)
      rw [hfun]
      exact iteratedDeriv_fun_add ((hz j hj m).2.1 t ht).contDiffAt ((hv j hj m).2.1 t ht).contDiffAt
    obtain ⟨Bz, hBz0, hBz⟩ := (hz j hj m).2.2.2.2
    obtain ⟨Bv, hBv0, hBv⟩ := (hv j hj m).2.2.2.2
    refine ⟨fun x => ((hz j hj 0).1 x).add ((hv j hj 0).1 x),
      fun t ht => by
        have hfun : (fun y => iteratedDeriv j (fun τ => z₀ τ y + v τ y) t) =
            fun y => iteratedDeriv j (fun τ => z₀ τ y) t + iteratedDeriv j (fun τ => v τ y) t :=
          funext (heq_t t ht)
        rw [hfun]; exact ((hz j hj m).2.1 t ht).add ((hv j hj m).2.1 t ht),
      fun t ht x => by
        dsimp only
        have hzp := (hz j hj 0).2.2.1 t ht x
        have hvp := (hv j hj 0).2.2.1 t ht x
        dsimp only at hzp hvp
        rw [heq_t t ht (x + 1), heq_t t ht x, hzp, hvp],
      ((hz j hj m).2.2.2.1.add (hv j hj m).2.2.2.1).congr fun p hp => heq_xm p.1 hp.1 p.2,
      ⟨Bz + Bv, by positivity, fun t ht x => by
        rw [heq_xm t ht x]; exact (abs_add_le _ _).trans (add_le_add (hBz t ht x) (hBv t ht x))⟩⟩
  have hcb := hmul hadd (hmul hadd hadd)
  intro j hj m
  have hfun : ∀ τ x, (z₀ τ x + v τ x) ^ 3 = (z₀ τ x + v τ x) * ((z₀ τ x + v τ x) * (z₀ τ x + v τ x)) :=
    fun τ x => by ring
  simpa only [hfun] using hcb j hj m

set_option maxHeartbeats 800000 in
/-- Full time-regularity and super-polynomial spatial Fourier decay bootstrap for `solV`. -/
private lemma solV_time_bootstrap {β γ Mz T₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hMz : 1 ≤ Mz) (hT0 : 0 < T₀) (hT1 : T₀ ≤ 1)
    (hb1 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3) ≤ 1)
    (hb2 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2) ≤ 1 / 2)
    {z₀ : ℝ → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z₀) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (hz_per : ∀ t ∈ Set.Icc (-1) 1, Function.Periodic (z₀ t) 1)
    (hz_H : ∀ t ∈ Set.Icc (-1) 1, IsHolderBound γ Mz (z₀ t))
    (hz_smooth : ∀ m : ℕ,
      (∀ t ∈ Set.Icc (-1) 1, ContDiff ℝ m (z₀ t)) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (z₀ p.1) p.2) (Set.Icc (-1) 1 ×ˢ Set.univ) ∧
      ∃ Bz : ℝ, 0 ≤ Bz ∧ ∀ t ∈ Set.Icc (-1) 1, ∀ x, |iteratedDeriv m (z₀ t) x| ≤ Bz)
    (hz_ts : ∀ (j m : ℕ),
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x) (Set.Ioo (-T₀) T₀)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) p.1) p.2)
        (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) x| ≤ B) :
    let v := solV β z₀
    let hatV : ℝ → ℤ → ℂ := fun t n => OMA.S_arxiv_2604_05938.spatialFourier (v t) n
    let hatH : ℝ → ℤ → ℂ := fun t n => OMA.S_arxiv_2604_05938.spatialFourier (fun x => (z₀ t x + v t x) ^ 3) n
    (∀ n : ℤ, ContDiffOn ℝ ∞ (fun t => hatV t n) (Set.Ioo (-T₀) T₀)) ∧
    (∀ p m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ n : ℤ, ‖iteratedDeriv p (fun τ => hatV τ n) t‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m) ∧
    (∀ n : ℤ, hatV 0 n = 0 ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀,
        HasDerivAt (fun τ => hatV τ n)
          (-(∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * hatH τ n)) t) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀,
        HasDerivAt (fun s => -(∫ τ in (0 : ℝ)..s, ((Real.cos ((s - τ) * freq β n) : ℝ) : ℂ) * hatH τ n))
          (-((freq β n ^ 2 : ℝ) : ℂ) * hatV t n - hatH t n) t)) := by
  dsimp only
  set v := solV β z₀
  set hatV : ℝ → ℤ → ℂ := fun t n => OMA.S_arxiv_2604_05938.spatialFourier (v t) n
  set hatH : ℝ → ℤ → ℂ := fun t n => OMA.S_arxiv_2604_05938.spatialFourier (fun x => (z₀ t x + v t x) ^ 3) n
  have hsub : Set.Icc (-T₀) T₀ ⊆ Set.Icc (-1) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsol := solV_properties hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz_cont hz_per hz_H
  have hboot := picardV_spatial_bootstrap hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz_cont hz_per hz_H hz_smooth
  -- First establish Duhamel Fourier identity and mode ODE on Ioo (-T₀) T₀
  have hF_c : ContinuousOn (Function.uncurry fun τ y => (z₀ τ y + v τ y) ^ 3) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) :=
    ((hz_cont.mono (Set.prod_mono hsub Set.Subset.rfl)).add hsol.1).pow 3
  have hF_p : ∀ τ ∈ Set.Icc (-T₀) T₀, Function.Periodic (fun y => (z₀ τ y + v τ y) ^ 3) 1 :=
    fun τ hτ y => by dsimp only [v]; rw [hz_per τ (hsub hτ) y, hsol.2.1 τ hτ y]
  have hF_b : ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ y, |(z₀ τ y + v τ y) ^ 3| ≤ 4 * (Mz + 1) ^ 3 :=
    fun τ hτ => (((hz_H τ (hsub hτ)).add (hsol.2.2.1 τ hτ)).cube (by linarith)).1
  have hhatV_eq : ∀ t ∈ Set.Icc (-T₀) T₀, ∀ n : ℤ,
      hatV t n = -(∫ τ in (0 : ℝ)..t, ((sinMult β (t - τ) n : ℝ) : ℂ) * hatH τ n) := by
    intro t ht n
    have hv_eq_t : v t = duhamelOp β (fun τ y => (z₀ τ y + v τ y) ^ 3) t := funext (hsol.2.2.2.2 t ht)
    dsimp only [hatV, hatH]
    rw [hv_eq_t]
    exact spatialFourier_duhamelOp hβ0 hβ1 hT0.le (by positivity) hF_c hF_p hF_b ht n
  have hhatH_cont : ∀ n : ℤ, ContinuousOn (fun τ => hatH τ n) (Set.Icc (-T₀) T₀) := by
    intro n
    rw [continuousOn_iff_continuous_domRestrict]
    let g : (Set.Icc (-T₀) T₀) → ℝ → ℂ := fun τ x => (((z₀ τ.1 x + v τ.1 x) ^ 3 : ℝ) : ℂ) * expMode (-n) x
    have hg : Continuous (Function.uncurry g) :=
      (Complex.continuous_ofReal.comp
        (hF_c.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          fun p => ⟨p.1.2, trivial⟩)).mul ((continuous_expMode (-n)).comp continuous_snd)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 1).congr
      fun τ => (spatialFourier_eq_expMode _ n).symm
  have hmode : ∀ n : ℤ, hatV 0 n = 0 ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀,
        HasDerivAt (fun τ => hatV τ n)
          (-(∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * hatH τ n)) t) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀,
        HasDerivAt (fun s => -(∫ τ in (0 : ℝ)..s, ((Real.cos ((s - τ) * freq β n) : ℝ) : ℂ) * hatH τ n))
          (-((freq β n ^ 2 : ℝ) : ℂ) * hatV t n - hatH t n) t) := by
    intro n
    obtain ⟨h0, _, hd1, hd2⟩ := mode_duhamel_derivs hβ0 hT0 n (hhatH_cont n)
    refine ⟨by rw [hhatV_eq 0 ⟨by linarith, hT0.le⟩ n]; exact h0, fun t ht => ?_, fun t ht => ?_⟩
    · refine (hd1 t ht).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      exact hhatV_eq τ (Set.Ioo_subset_Icc_self hτ) n
    · have h2 := hd2 t ht
      dsimp only at h2
      rwa [← hhatV_eq t (Set.Ioo_subset_Icc_self ht) n] at h2
  -- Base decay (p = 0) for `hatV` from `picardV_spatial_bootstrap` + `norm_spatialFourier_decay`
  have hdec0 : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc (-T₀) T₀, ∀ n : ℤ, ‖hatV t n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m := by
    intro m
    obtain ⟨_, _, ⟨Bm, _, hBm0, _, hBm_k, _⟩, hcd_m, _, htend_m⟩ := hboot m
    have hv_bm : ∀ t ∈ Set.Icc (-T₀) T₀, ∀ x, |iteratedDeriv m (v t) x| ≤ Bm := fun t ht x =>
      le_of_tendsto (htend_m t ht x).abs (Filter.Eventually.of_forall fun k => hBm_k k t ht x)
    refine ⟨1 + Bm, by positivity, fun t ht n =>
      norm_spatialFourier_decay m (hcd_m t ht) (hsol.2.1 t ht) zero_le_one hBm0
        (hsol.2.2.1 t ht).1 (hv_bm t ht) n⟩
  -- Pointwise Fourier inversion for `v` on `Ioo (-T₀) T₀`
  have hv_inv : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x, (v t x : ℂ) = ∑' n : ℤ, hatV t n * expMode n x := by
    intro t ht x
    obtain ⟨B2, hB20, hB2⟩ := hdec0 2
    have hsum : Summable (fun n : ℤ => hatV t n) :=
      Summable.of_norm_bounded (summable_inv_one_add_natAbs_sq.mul_left B2) fun n => by
        simpa [div_eq_mul_inv, one_div] using hB2 t (Set.Ioo_subset_Icc_self ht) n
    exact (hasSum_spatialFourier_expMode ((hboot 0).2.2.2.1 t (Set.Ioo_subset_Icc_self ht)).continuous
      (hsol.2.1 t (Set.Ioo_subset_Icc_self ht)) hsum x).tsum_eq.symm
  -- Base decay for `hatH` on `Icc (-T₀) T₀` (for p = 1 velocity bound)
  have hhatH_dec0 : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc (-T₀) T₀, ∀ n : ℤ, ‖hatH t n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m := by
    intro m
    -- Both `z₀ t` and `v t` are spatially C^m with uniform bounds on `Icc (-T₀) T₀`
    have hu_b : ∀ r : ℕ, ∃ Bu : ℝ, 0 ≤ Bu ∧ ∀ t ∈ Set.Icc (-T₀) T₀,
        ContDiff ℝ r (fun x => z₀ t x + v t x) ∧
        ∀ x, |iteratedDeriv r (fun y => z₀ t y + v t y) x| ≤ Bu := by
      intro r
      obtain ⟨hz_cd, _, ⟨Bz, hBz0, hBz⟩⟩ := hz_smooth r
      obtain ⟨_, _, ⟨Bv, _, hBv0, _, hBv_k, _⟩, hv_cd, _, hv_tend⟩ := hboot r
      refine ⟨Bz + Bv, by positivity, fun t ht => ⟨(hz_cd t (hsub ht)).add (hv_cd t ht), fun x => ?_⟩⟩
      rw [iteratedDeriv_fun_add (hz_cd t (hsub ht)).contDiffAt (hv_cd t ht).contDiffAt]
      exact (abs_add_le _ _).trans (add_le_add (hBz t (hsub ht) x)
        (le_of_tendsto (hv_tend t ht x).abs (Filter.Eventually.of_forall fun k => hBv_k k t ht x)))
    -- Bound m-th derivative of `(z₀ + v)^3` using Leibniz rule on `u * (u * u)`
    choose Bu hBu0 hBu using hu_b
    let Bm : ℝ := ∑ i ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - i + 1),
      (m.choose i : ℝ) * ((m - i).choose l : ℝ) * Bu i * Bu l * Bu (m - i - l)
    have hBm0 : 0 ≤ Bm := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hBu0 i)) (hBu0 l)) (hBu0 _)
    refine ⟨4 * (Mz + 1) ^ 3 + Bm, by positivity, fun t ht n => ?_⟩
    have hu_cd : ContDiff ℝ m (fun x => z₀ t x + v t x) := (hBu m t ht).1
    have hcb_cd : ContDiff ℝ m (fun x => (z₀ t x + v t x) ^ 3) := hu_cd.pow 3
    refine norm_spatialFourier_decay m hcb_cd (hF_p t ht) (by positivity) hBm0 (hF_b t ht) (fun x => ?_) n
    have hcb : (fun y => (z₀ t y + v t y) ^ 3) =
        (fun y => z₀ t y + v t y) * (fun y => (z₀ t y + v t y) * (z₀ t y + v t y)) := by
      ext y; simp only [Pi.mul_apply]; ring
    rw [hcb, iteratedDeriv_mul hu_cd.contDiffAt (hu_cd.mul hu_cd).contDiffAt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hle : ((m - i : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast Nat.sub_le m i
    have heq2 : (fun y => (z₀ t y + v t y) * (z₀ t y + v t y)) = (fun y => z₀ t y + v t y) * (fun y => z₀ t y + v t y) := rfl
    rw [heq2, iteratedDeriv_mul (hu_cd.contDiffAt.of_le hle) (hu_cd.contDiffAt.of_le hle), Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    rw [show (m.choose i : ℝ) * iteratedDeriv i (fun y => z₀ t y + v t y) x *
        (((m - i).choose l : ℝ) * iteratedDeriv l (fun y => z₀ t y + v t y) x *
          iteratedDeriv (m - i - l) (fun y => z₀ t y + v t y) x) =
        (m.choose i : ℝ) * ((m - i).choose l : ℝ) *
          iteratedDeriv i (fun y => z₀ t y + v t y) x *
          iteratedDeriv l (fun y => z₀ t y + v t y) x *
          iteratedDeriv (m - i - l) (fun y => z₀ t y + v t y) x by ring]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := (hBu i t ht).2 x
    have h2 := (hBu l t ht).2 x
    have h3 := (hBu (m - i - l) t ht).2 x
    have hc1 : 0 ≤ (m.choose i : ℝ) * ((m - i).choose l : ℝ) := by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hc1) h2 (abs_nonneg _) (mul_nonneg hc1 (hBu0 i)))
      h3 (abs_nonneg _) (mul_nonneg (mul_nonneg hc1 (hBu0 i)) (hBu0 l))
  -- Strong induction on p : ℕ
  have hind : ∀ p : ℕ,
      (∀ n : ℤ, ContDiffOn ℝ p (fun t => hatV t n) (Set.Ioo (-T₀) T₀)) ∧
      (∀ j ≤ p, ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
        ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ n : ℤ,
          ‖iteratedDeriv j (fun τ => hatV τ n) t‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p IH =>
        match p with
        | 0 =>
            refine ⟨fun n => contDiffOn_zero.mpr ?_, fun j hj m => ?_⟩
            · have hd := (hmode n).2.1
              exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
            · have hj0 : j = 0 := by omega
              subst hj0
              obtain ⟨B, hB0, hB⟩ := hdec0 m
              exact ⟨B, hB0, fun t ht n => by simpa [iteratedDeriv_zero] using hB t (Set.Ioo_subset_Icc_self ht) n⟩
        | 1 =>
            refine ⟨fun n => ?_, fun j hj m => ?_⟩
            · have hcont_v1 : ContinuousOn (fun s => -(∫ τ in (0 : ℝ)..s,
                  ((Real.cos ((s - τ) * freq β n) : ℝ) : ℂ) * hatH τ n)) (Set.Ioo (-T₀) T₀) :=
                fun t ht => ((hmode n).2.2 t ht).continuousAt.continuousWithinAt
              exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.1 (contDiffOn_zero.mpr hcont_v1)
            · rcases Nat.eq_zero_or_pos j with rfl | hj1
              · obtain ⟨B, hB0, hB⟩ := hdec0 m
                exact ⟨B, hB0, fun t ht n => by simpa [iteratedDeriv_zero] using hB t (Set.Ioo_subset_Icc_self ht) n⟩
              · have hj_eq : j = 1 := by omega
                subst hj_eq
                obtain ⟨B, hB0, hB⟩ := hhatH_dec0 m
                refine ⟨T₀ * B, by positivity, fun t ht n => ?_⟩
                rw [iteratedDeriv_one, ((hmode n).2.1 t ht).deriv, norm_neg]
                have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) t,
                    ‖((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * hatH τ n‖ ≤ B / (1 + (n.natAbs : ℝ)) ^ m := by
                  intro τ hτ
                  have hτm : τ ∈ Set.Icc (-T₀) T₀ := by
                    have hτ' := Set.uIoc_subset_uIcc hτ
                    rcases le_total 0 t with h | h
                    · rw [Set.uIcc_of_le h] at hτ'; exact ⟨by linarith [hτ'.1], hτ'.2.trans ht.2.le⟩
                    · rw [Set.uIcc_of_ge h] at hτ'; exact ⟨ht.1.le.trans hτ'.1, by linarith [hτ'.2]⟩
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  calc |Real.cos ((t - τ) * freq β n)| * ‖hatH τ n‖
                      ≤ 1 * (B / (1 + (n.natAbs : ℝ)) ^ m) :=
                        mul_le_mul (Real.abs_cos_le_one _) (hB τ hτm n) (norm_nonneg _) zero_le_one
                    _ = B / (1 + (n.natAbs : ℝ)) ^ m := one_mul _
                have hni := intervalIntegral.norm_integral_le_of_norm_le_const hbd
                rw [sub_zero] at hni
                have habst : |t| ≤ T₀ := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
                calc ‖∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * hatH τ n‖
                    ≤ B / (1 + (n.natAbs : ℝ)) ^ m * |t| := hni
                  _ ≤ B / (1 + (n.natAbs : ℝ)) ^ m * T₀ :=
                      mul_le_mul_of_nonneg_left habst (by positivity)
                  _ = T₀ * B / (1 + (n.natAbs : ℝ)) ^ m := by ring
        | r + 2 =>
            obtain ⟨hcd_r, hdec_r⟩ := IH r (by omega)
            obtain ⟨_, hdec_r1⟩ := IH (r + 1) (by omega)
            -- Lift `v` to space-time C^r using `fourier_series_space_time_smooth`, then `H = (z₀ + v)^3`, then `hatH`!
            have hv_st := fourier_series_space_time_smooth hT0 r hv_inv hcd_r hdec_r
            have hH_st := space_time_smooth_add_cube r (fun j _ m => hz_ts j m)
              (fun j hj m => let h := hv_st j hj m; ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
            obtain ⟨hhatH_cd, hhatH_dec⟩ := spatialFourier_time_smooth_decay r hH_st
            have hcd_r2 : ∀ n : ℤ, ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (fun t => hatV t n) (Set.Ioo (-T₀) T₀) := by
              intro n
              have hrhs_cd : ContDiffOn ℝ r (fun t => -((freq β n ^ 2 : ℝ) : ℂ) * hatV t n - hatH t n)
                  (Set.Ioo (-T₀) T₀) :=
                (contDiffOn_const.mul (hcd_r n)).sub (hhatH_cd n)
              have hv1_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
                  (fun s => -(∫ τ in (0 : ℝ)..s, ((Real.cos ((s - τ) * freq β n) : ℝ) : ℂ) * hatH τ n))
                  (Set.Ioo (-T₀) T₀) :=
                contDiffOn_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.2 hrhs_cd
              exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.1 hv1_cd
            refine ⟨hcd_r2, fun j hj m => ?_⟩
            by_cases hjl : j ≤ r + 1
            · exact hdec_r1 j hjl m
            · have hj_eq : j = r + 2 := by omega
              subst hj_eq
              obtain ⟨Bv, hBv0, hBv⟩ := hdec_r r le_rfl (m + 1)
              obtain ⟨Bh, hBh0, hBh⟩ := hhatH_dec r le_rfl m
              refine ⟨2 * Real.pi * Bv + Bh, by positivity, fun t ht n => ?_⟩
              have h1 := iteratedDeriv_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.1 (r + 1) ht
              have h2 := iteratedDeriv_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.2 r ht
              rw [h1, h2]
              have hsub_id : iteratedDeriv r (fun τ => -((freq β n ^ 2 : ℝ) : ℂ) * hatV τ n - hatH τ n) t =
                  -((freq β n ^ 2 : ℝ) : ℂ) * iteratedDeriv r (fun τ => hatV τ n) t -
                  iteratedDeriv r (fun τ => hatH τ n) t := by
                have hcd1 : ContDiffAt ℝ r (fun τ => -((freq β n ^ 2 : ℝ) : ℂ) * hatV τ n) t :=
                  (contDiffOn_const.mul (hcd_r n)).contDiffAt (isOpen_Ioo.mem_nhds ht)
                have hcd2 : ContDiffAt ℝ r (fun τ => hatH τ n) t :=
                  (hhatH_cd n).contDiffAt (isOpen_Ioo.mem_nhds ht)
                rw [iteratedDeriv_fun_sub hcd1 hcd2, iteratedDeriv_const_mul_field]
              rw [hsub_id]
              have ht1 : ‖-((freq β n ^ 2 : ℝ) : ℂ) * iteratedDeriv r (fun τ => hatV τ n) t‖ ≤
                  2 * Real.pi * Bv / (1 + (n.natAbs : ℝ)) ^ m := by
                rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                have hf2 := freq_sq_le hβ0 hβ1 n
                have hpos : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
                calc freq β n ^ 2 * ‖iteratedDeriv r (fun τ => hatV τ n) t‖
                    ≤ (2 * Real.pi * (1 + (n.natAbs : ℝ))) * (Bv / (1 + (n.natAbs : ℝ)) ^ (m + 1)) :=
                      mul_le_mul hf2 (hBv t ht n) (norm_nonneg _) (by positivity)
                  _ = 2 * Real.pi * Bv / (1 + (n.natAbs : ℝ)) ^ m := by
                      rw [pow_succ]; field_simp [hpos.ne']
              have ht2 := hBh t ht n
              calc ‖-((freq β n ^ 2 : ℝ) : ℂ) * iteratedDeriv r (fun τ => hatV τ n) t -
                      iteratedDeriv r (fun τ => hatH τ n) t‖
                  ≤ ‖-((freq β n ^ 2 : ℝ) : ℂ) * iteratedDeriv r (fun τ => hatV τ n) t‖ +
                    ‖iteratedDeriv r (fun τ => hatH τ n) t‖ := norm_sub_le _ _
                _ ≤ 2 * Real.pi * Bv / (1 + (n.natAbs : ℝ)) ^ m + Bh / (1 + (n.natAbs : ℝ)) ^ m :=
                    add_le_add ht1 ht2
                _ = (2 * Real.pi * Bv + Bh) / (1 + (n.natAbs : ℝ)) ^ m := by ring
  exact ⟨fun n => contDiffOn_infty.mpr fun p => (hind p).1 n,
    fun p m => (hind p).2 p le_rfl m, hmode⟩

private lemma contDiff_expMode (n : ℤ) : ContDiff ℝ ∞ (expMode n) := by
  unfold expMode
  have hlin : ContDiff ℝ ∞ (fun x : ℝ => ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  exact Complex.contDiff_exp.comp hlin

private lemma contDiff_tsum_mode_prod_bound {a : ℤ → ℝ → ℂ} (ha_cd : ∀ n : ℤ, ContDiff ℝ ∞ (a n))
    (ha_dec : ∀ i m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (τ : ℝ) (n : ℤ),
      ‖iteratedDeriv i (a n) τ‖ ≤ A / (1 + (n.natAbs : ℝ)) ^ m) (k : ℕ) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (n : ℤ) (p : ℝ × ℝ),
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => a n q.1 * expMode n q.2) p‖ ≤
        Ck * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
  obtain ⟨Ak, hAk⟩ := Classical.skolem.mp (fun i => ha_dec i (k + 2))
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Ak i * (2 * Real.pi) ^ (k - i),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hAk i).1) (by positivity),
    fun n p => ?_⟩
  refine (norm_iteratedFDeriv_mode_prod ((ha_cd n).of_le (natCast_le_infty k)) n p).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have h1 := (hAk i).2 p.1 n
  have h2 : |2 * Real.pi * (n : ℝ)| ^ (k - i) ≤ (2 * Real.pi) ^ (k - i) * (1 + (n.natAbs : ℝ)) ^ k := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← natAbs_cast_eq_abs, mul_pow]
    have hle1 : (n.natAbs : ℝ) ^ (k - i) ≤ (1 + (n.natAbs : ℝ)) ^ (k - i) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
    have hle2 : (1 + (n.natAbs : ℝ)) ^ (k - i) ≤ (1 + (n.natAbs : ℝ)) ^ k :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n.natAbs]) (Nat.sub_le k i)
    exact mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)
  have hpos : (0 : ℝ) < 1 + (n.natAbs : ℝ) := by positivity
  calc (k.choose i : ℝ) * ‖iteratedDeriv i (a n) p.1‖ * |2 * Real.pi * (n : ℝ)| ^ (k - i)
      ≤ (k.choose i : ℝ) * (Ak i / (1 + (n.natAbs : ℝ)) ^ (k + 2)) *
          ((2 * Real.pi) ^ (k - i) * (1 + (n.natAbs : ℝ)) ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (by positivity)
          (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hAk i).1 (by positivity)))
    _ = (k.choose i : ℝ) * Ak i * (2 * Real.pi) ^ (k - i) * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2) := by
        rw [pow_add]; field_simp [hpos.ne']

/-- Abstract helper: `ContDiff ℝ ∞` of a 2D Fourier series `∑' n, a n t * expMode n x` with super-polynomial decay. -/
private lemma contDiff_tsum_mode_prod {a : ℤ → ℝ → ℂ} (ha_cd : ∀ n : ℤ, ContDiff ℝ ∞ (a n))
    (ha_dec : ∀ i m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (τ : ℝ) (n : ℤ),
      ‖iteratedDeriv i (a n) τ‖ ≤ A / (1 + (n.natAbs : ℝ)) ^ m) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => ∑' n : ℤ, a n q.1 * expMode n q.2) := by
  obtain ⟨Ck, hCk⟩ := Classical.skolem.mp (contDiff_tsum_mode_prod_bound ha_cd ha_dec)
  let v : ℕ → ℤ → ℝ := fun k n => Ck k * ((1 : ℝ) / (1 + (n.natAbs : ℝ)) ^ 2)
  have hv : ∀ k : ℕ, Summable (v k) := fun k => summable_inv_one_add_natAbs_sq.mul_left (Ck k)
  refine contDiff_tsum (N := (⊤ : ℕ∞)) (v := v) ?_ (fun k _ => hv k) (fun k n p _ => (hCk k).2 n p)
  intro n
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => a n q.1) := (ha_cd n).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => expMode n q.2) := (contDiff_expMode n).comp contDiff_snd
  exact h1.mul h2

/-- Joint C^∞ regularity on `[-T₀/2, T₀/2] × ℝ`, Fourier PDE, velocity formula, and zero initial data for `solV`. -/
private lemma solV_joint_smooth_and_pde {β γ Mz T₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hMz : 1 ≤ Mz) (hT0 : 0 < T₀) (hT1 : T₀ ≤ 1)
    (hb1 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3) ≤ 1)
    (hb2 : T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2) ≤ 1 / 2)
    {z₀ : ℝ → ℝ → ℝ}
    (hz_cont : ContinuousOn (Function.uncurry z₀) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (hz_per : ∀ t ∈ Set.Icc (-1) 1, Function.Periodic (z₀ t) 1)
    (hz_H : ∀ t ∈ Set.Icc (-1) 1, IsHolderBound γ Mz (z₀ t))
    (hz_smooth : ∀ m : ℕ,
      (∀ t ∈ Set.Icc (-1) 1, ContDiff ℝ m (z₀ t)) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (z₀ p.1) p.2) (Set.Icc (-1) 1 ×ˢ Set.univ) ∧
      ∃ Bz : ℝ, 0 ≤ Bz ∧ ∀ t ∈ Set.Icc (-1) 1, ∀ x, |iteratedDeriv m (z₀ t) x| ≤ Bz)
    (hz_ts : ∀ (j m : ℕ),
      (∀ x, ContDiffOn ℝ j (fun τ => z₀ τ x) (Set.Ioo (-T₀) T₀)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) p.1) p.2)
        (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z₀ τ x) t) x| ≤ B) :
    let v := solV β z₀
    (∀ t ∈ Set.Icc (-(T₀ / 2)) (T₀ / 2), ∀ x : ℝ, ContDiffAt ℝ ∞ (Function.uncurry v) (t, x)) ∧
    (∀ t ∈ Set.Ioo (-T₀) T₀, ∀ n : ℤ,
      OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity v t) n =
        -(∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) *
          OMA.S_arxiv_2604_05938.spatialFourier (fun x => (z₀ τ x + v τ x) ^ 3) n)) ∧
    (∀ t ∈ Set.Ioo (-T₀) T₀, ∀ n : ℤ,
      OMA.S_arxiv_2604_05938.spatialFourier (fun x => iteratedDeriv 2 (fun τ => v τ x) t) n +
        ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * OMA.S_arxiv_2604_05938.spatialFourier (v t) n +
        OMA.S_arxiv_2604_05938.spatialFourier (fun x => (z₀ t x + v t x) ^ 3) n = 0) ∧
    (∀ n : ℤ, OMA.S_arxiv_2604_05938.spatialFourier (v 0) n = 0) ∧
    (∀ n : ℤ, OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity v 0) n = 0) ∧
    (∀ t ∈ Set.Ioo (-T₀) T₀, Continuous (OMA.S_arxiv_2604_05938.waveVelocity v t)) ∧
    (∀ t ∈ Set.Ioo (-T₀) T₀, Continuous (fun x => iteratedDeriv 2 (fun τ => v τ x) t)) := by
  dsimp only
  set v := solV β z₀
  set hatV : ℝ → ℤ → ℂ := fun t n => OMA.S_arxiv_2604_05938.spatialFourier (v t) n
  set hatH : ℝ → ℤ → ℂ := fun t n => OMA.S_arxiv_2604_05938.spatialFourier (fun x => (z₀ t x + v t x) ^ 3) n
  obtain ⟨hhat_inf, hhat_dec, hmode⟩ :=
    solV_time_bootstrap hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz_cont hz_per hz_H hz_smooth hz_ts
  have hsol := solV_properties hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz_cont hz_per hz_H
  have hboot := picardV_spatial_bootstrap hβ0 hβ1 hMz hT0 hT1 hb1 hb2 hz_cont hz_per hz_H hz_smooth
  -- Pointwise Fourier inversion for `v`
  have hv_inv : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x, (v t x : ℂ) = ∑' n : ℤ, hatV t n * expMode n x := by
    intro t ht x
    obtain ⟨B2, hB20, hB2⟩ := hhat_dec 0 2
    have hsum : Summable (fun n : ℤ => hatV t n) :=
      Summable.of_norm_bounded (summable_inv_one_add_natAbs_sq.mul_left B2) fun n => by
        simpa [iteratedDeriv_zero, div_eq_mul_inv, one_div] using hB2 t ht n
    exact (hasSum_spatialFourier_expMode ((hboot 0).2.2.2.1 t (Set.Ioo_subset_Icc_self ht)).continuous
      (hsol.2.1 t (Set.Ioo_subset_Icc_self ht)) hsum x).tsum_eq.symm
  -- 1. Joint C^∞ regularity via ContDiffBump + contDiff_tsum
  have hjoint : ∀ t ∈ Set.Icc (-(T₀ / 2)) (T₀ / 2), ∀ x : ℝ, ContDiffAt ℝ ∞ (Function.uncurry v) (t, x) := by
    let φ : ContDiffBump (0 : ℝ) :=
      ⟨(3 / 4) * T₀, (7 / 8) * T₀, by positivity, by linarith⟩
    let φC : ℝ → ℂ := fun τ => (φ τ : ℂ)
    have hφC_cd : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp φ.contDiff
    let a : ℤ → ℝ → ℂ := fun n τ => φC τ * hatV τ n
    have ha_zero_out : ∀ n : ℤ, ∀ τ : ℝ, (7 / 8) * T₀ ≤ |τ| → a n τ = 0 := by
      intro n τ hτ
      have hnot : τ ∉ Function.support φ := by
        rw [φ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
        exact not_lt.mpr hτ
      rw [Function.notMem_support] at hnot
      simp [a, φC, hnot]
    have ha_cd : ∀ n : ℤ, ContDiff ℝ ∞ (a n) := by
      intro n
      rw [contDiff_iff_contDiffAt]
      intro τ
      by_cases hτ : τ ∈ Set.Ioo (-T₀) T₀
      · exact hφC_cd.contDiffAt.mul ((hhat_inf n).contDiffAt (isOpen_Ioo.mem_nhds hτ))
      · have hge : T₀ ≤ |τ| := by
          rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hτ
          rcases hτ with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [Metric.ball_mem_nhds τ (show 0 < T₀ / 16 by positivity)] with s hs
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hs_ge : (7 / 8) * T₀ ≤ |s| := by
          have htri := abs_sub_abs_le_abs_sub τ s
          rw [abs_sub_comm] at hs
          linarith [(abs_lt.mp hs).2]
        exact ha_zero_out n s hs_ge
    -- Global bound on `‖iteratedDeriv i (a n) τ‖`
    have ha_dec : ∀ (i m : ℕ), ∃ A : ℝ, 0 ≤ A ∧
        ∀ (τ : ℝ) (n : ℤ), ‖iteratedDeriv i (a n) τ‖ ≤ A / (1 + (n.natAbs : ℝ)) ^ m := by
      intro i m
      -- Bound each derivative `j ≤ i` of `φC` globally using compactness of `[-T₀, T₀]`
      have hφ_b : ∀ j : ℕ, ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ τ : ℝ, ‖iteratedDeriv j φC τ‖ ≤ Cφ := by
        intro j
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T₀) (b := T₀)).exists_bound_of_continuousOn
          (hφC_cd.continuous_iteratedDeriv j (natCast_le_infty j)).continuousOn
        refine ⟨max M 0, le_max_right _ _, fun τ => ?_⟩
        by_cases hτ : τ ∈ Set.Icc (-T₀) T₀
        · exact (hM τ hτ).trans (le_max_left _ _)
        · have hge : T₀ < |τ| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hτ
            rcases hτ with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hev : φC =ᶠ[𝓝 τ] (0 : ℝ → ℂ) := by
            filter_upwards [Metric.ball_mem_nhds τ (show 0 < T₀ / 16 by positivity)] with s hs
            rw [Metric.mem_ball, Real.dist_eq] at hs
            have hs_ge : (7 / 8) * T₀ ≤ |s| := by
              have htri := abs_sub_abs_le_abs_sub τ s
              rw [abs_sub_comm] at hs
              linarith [(abs_lt.mp hs).2]
            have hnot : s ∉ Function.support φ := by
              rw [φ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]; exact not_lt.mpr hs_ge
            rw [Function.notMem_support] at hnot
            simp [φC, hnot]
          rw [hev.iteratedDeriv_eq j]
          have : iteratedDeriv j (0 : ℝ → ℂ) τ = 0 := by
            have : (0 : ℝ → ℂ) = fun _ => (0 : ℂ) := rfl
            rw [this, iteratedDeriv_const]; split_ifs <;> rfl
          rw [this, norm_zero]
          exact le_max_right _ _
      choose Cφ hCφ0 hCφ using hφ_b
      choose Bv hBv0 hBv using fun j => hhat_dec j m
      refine ⟨∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * Cφ j * Bv (i - j),
        Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCφ0 j)) (hBv0 _),
        fun τ n => ?_⟩
      by_cases hτ : τ ∈ Set.Ioo (-T₀) T₀
      · have hleib : iteratedDeriv i (a n) τ = ∑ j ∈ Finset.range (i + 1),
            (i.choose j : ℝ) * iteratedDeriv j φC τ * iteratedDeriv (i - j) (fun s => hatV s n) τ := by
          have := iteratedDeriv_fun_mul (hφC_cd.contDiffAt.of_le (natCast_le_infty i))
            (((hhat_inf n).contDiffAt (isOpen_Ioo.mem_nhds hτ)).of_le (natCast_le_infty i)) (n := i)
          simpa [a] using this
        rw [hleib]
        calc ‖∑ j ∈ Finset.range (i + 1),
                (i.choose j : ℝ) * iteratedDeriv j φC τ * iteratedDeriv (i - j) (fun s => hatV s n) τ‖
            ≤ ∑ j ∈ Finset.range (i + 1),
                ‖(i.choose j : ℝ) * iteratedDeriv j φC τ * iteratedDeriv (i - j) (fun s => hatV s n) τ‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (i + 1),
                (i.choose j : ℝ) * Cφ j * (Bv (i - j) / (1 + (n.natAbs : ℝ)) ^ m) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hCφ j τ) (Nat.cast_nonneg _))
                (hBv (i - j) τ hτ n) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hCφ0 j))
          _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * Cφ j * Bv (i - j)) / (1 + (n.natAbs : ℝ)) ^ m := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
      · have hge : T₀ ≤ |τ| := by
          rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hτ
          rcases hτ with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        have hev : a n =ᶠ[𝓝 τ] (0 : ℝ → ℂ) := by
          filter_upwards [Metric.ball_mem_nhds τ (show 0 < T₀ / 16 by positivity)] with s hs
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hs_ge : (7 / 8) * T₀ ≤ |s| := by
            have htri := abs_sub_abs_le_abs_sub τ s
            rw [abs_sub_comm] at hs
            linarith [(abs_lt.mp hs).2]
          exact ha_zero_out n s hs_ge
        rw [hev.iteratedDeriv_eq i]
        have : iteratedDeriv i (0 : ℝ → ℂ) τ = 0 := by
          have : (0 : ℝ → ℂ) = fun _ => (0 : ℂ) := rfl
          rw [this, iteratedDeriv_const]; split_ifs <;> rfl
        rw [this, norm_zero]
        exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCφ0 j)) (hBv0 _)) (by positivity)
    have hF_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ∑' n : ℤ, a n q.1 * expMode n q.2) :=
      contDiff_tsum_mode_prod ha_cd ha_dec
    have hFre_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (∑' n : ℤ, a n q.1 * expMode n q.2).re) :=
      Complex.reCLM.contDiff.comp hF_cd
    intro t ht x
    refine hFre_cd.contDiffAt.congr_of_eventuallyEq ?_
    have hU : IsOpen (Set.Ioo (-(3 / 4) * T₀) ((3 / 4) * T₀) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have htU : (t, x) ∈ Set.Ioo (-(3 / 4) * T₀) ((3 / 4) * T₀) ×ˢ (Set.univ : Set ℝ) :=
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩
    filter_upwards [hU.mem_nhds htU] with q hq
    have hq_cb : q.1 ∈ Metric.closedBall (0 : ℝ) φ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      dsimp only [φ]
      exact abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hφ1 : φ q.1 = 1 := φ.one_of_mem_closedBall hq_cb
    have ha_eq : ∀ n : ℤ, a n q.1 = hatV q.1 n := fun n => by simp [a, φC, hφ1]
    have hq_Ioo : q.1 ∈ Set.Ioo (-T₀) T₀ := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    simp only [Function.uncurry, ha_eq]
    rw [← hv_inv q.1 hq_Ioo q.2, Complex.ofReal_re]
  -- 2. Time derivatives of `v` in Fourier space via `fourier_series_space_time_smooth` (for r = 2)
  have hst2 := fourier_series_space_time_smooth hT0 2 hv_inv
    (fun n => (hhat_inf n).of_le (natCast_le_infty 2)) (fun j _ m => hhat_dec j m)
  have hvel_sf : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ n : ℤ,
      OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity v t) n =
        -(∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) * hatH τ n) := by
    intro t ht n
    obtain ⟨B2, hB20, hB2⟩ := hhat_dec 1 2
    have hsum : Summable (fun k : ℤ => ‖iteratedDeriv 1 (fun τ => hatV τ k) t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by simpa [div_eq_mul_inv, one_div] using hB2 t ht k)
        (summable_inv_one_add_natAbs_sq.mul_left B2)
    have hpt := (hst2 1 (by norm_num) 0).2.1 t ht
    have hvel_eq : ∀ x, (OMA.S_arxiv_2604_05938.waveVelocity v t x : ℂ) =
        ∑' k : ℤ, iteratedDeriv 1 (fun τ => hatV τ k) t * expMode k x := fun x => by
      simpa [OMA.S_arxiv_2604_05938.waveVelocity, iteratedDeriv_one] using hpt x
    rw [spatialFourier_of_tsum_expMode hsum hvel_eq n, iteratedDeriv_one, ((hmode n).2.1 t ht).deriv]
  have hpde_sf : ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ n : ℤ,
      OMA.S_arxiv_2604_05938.spatialFourier (fun x => iteratedDeriv 2 (fun τ => v τ x) t) n +
        ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * hatV t n + hatH t n = 0 := by
    intro t ht n
    obtain ⟨B2, hB20, hB2⟩ := hhat_dec 2 2
    have hsum : Summable (fun k : ℤ => ‖iteratedDeriv 2 (fun τ => hatV τ k) t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by simpa [div_eq_mul_inv, one_div] using hB2 t ht k)
        (summable_inv_one_add_natAbs_sq.mul_left B2)
    have hpt := (hst2 2 le_rfl 0).2.1 t ht
    rw [spatialFourier_of_tsum_expMode hsum hpt n]
    have h1 := iteratedDeriv_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.1 1 ht
    have h2 := iteratedDeriv_succ_of_hasDerivAt isOpen_Ioo (hmode n).2.2 0 ht
    rw [h1, h2, iteratedDeriv_zero, ← freq_sq_eq_rpow n]
    ring
  refine ⟨hjoint, hvel_sf, hpde_sf, fun n => (hmode n).1, fun n => ?_, ?_, ?_⟩
  · rw [hvel_sf 0 ⟨by linarith, hT0⟩ n]
    simp
  · intro t ht
    exact ((hst2 1 (by norm_num) 0).2.2.1 t ht).continuous.congr fun x => by
      simp [OMA.S_arxiv_2604_05938.waveVelocity, iteratedDeriv_one]
  · intro t ht
    exact ((hst2 2 le_rfl 0).2.2.1 t ht).continuous


/-! ### Part 5: Free wave properties, C^γ ↪ H^s dyadic Parseval embedding, and proof of H2 -/

private def freeMode (sample : OMA.S_arxiv_2604_05938.WaveNoise) (α β : ℝ) (N : ℕ) (n : ℤ) (t : ℝ) : ℂ :=
  OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n * (Real.cos (t * freq β n) : ℂ) +
    OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n * ((sinMult β t n : ℝ) : ℂ)

private def freeMode' (sample : OMA.S_arxiv_2604_05938.WaveNoise) (α β : ℝ) (N : ℕ) (n : ℤ) (t : ℝ) : ℂ :=
  -((freq β n : ℝ) : ℂ) * OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n * (Real.sin (t * freq β n) : ℂ) +
    OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n * (Real.cos (t * freq β n) : ℂ)

private lemma fourierNoise_neg (sample : OMA.S_arxiv_2604_05938.WaveNoise) (i : Fin 2) (n : ℤ) :
    OMA.S_arxiv_2604_05938.fourierNoise sample i (-n) =
      starRingEnd ℂ (OMA.S_arxiv_2604_05938.fourierNoise sample i n) := by
  by_cases hn : n = 0
  · subst hn; simp [OMA.S_arxiv_2604_05938.fourierNoise]
  · have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
    simp only [OMA.S_arxiv_2604_05938.fourierNoise, if_neg hn, if_neg hneg, Int.natAbs_neg]
    apply Complex.ext
    · simp
    · simp only [Complex.conj_im]
      by_cases hp : 0 < n
      · have hnp : ¬ (n < 0) := by omega
        simp [hp, hnp]
      · have hnp : n < 0 := by omega
        simp [hp, hnp]

private lemma waveBracket_neg (n : ℤ) :
    OMA.S_arxiv_2604_05938.waveBracket (-n) = OMA.S_arxiv_2604_05938.waveBracket n := by
  unfold OMA.S_arxiv_2604_05938.waveBracket
  congr 1; push_cast; ring

private lemma truncatedData_neg (sample : OMA.S_arxiv_2604_05938.WaveNoise) (i : Fin 2)
    (e : ℝ) (N : ℕ) (n : ℤ) :
    OMA.S_arxiv_2604_05938.truncatedData sample i e N (-n) =
      starRingEnd ℂ (OMA.S_arxiv_2604_05938.truncatedData sample i e N n) := by
  unfold OMA.S_arxiv_2604_05938.truncatedData
  simp only [Int.natAbs_neg, waveBracket_neg]
  split_ifs with h
  · rw [map_div₀, fourierNoise_neg, Complex.conj_ofReal]
  · simp

private lemma freeMode_neg (sample : OMA.S_arxiv_2604_05938.WaveNoise) (α β : ℝ) (N : ℕ) (n : ℤ) (t : ℝ) :
    freeMode sample α β N (-n) t = starRingEnd ℂ (freeMode sample α β N n t) := by
  unfold freeMode
  rw [truncatedData_neg, truncatedData_neg, freq_neg, sinMult_neg]
  simp only [map_add, map_mul, Complex.conj_ofReal]

private lemma freeMode'_neg (sample : OMA.S_arxiv_2604_05938.WaveNoise) (α β : ℝ) (N : ℕ) (n : ℤ) (t : ℝ) :
    freeMode' sample α β N (-n) t = starRingEnd ℂ (freeMode' sample α β N n t) := by
  unfold freeMode'
  rw [truncatedData_neg, truncatedData_neg, freq_neg]
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal]

private lemma expMode_conj (n : ℤ) (x : ℝ) :
    starRingEnd ℂ (expMode n x) = expMode (-n) x := by
  unfold expMode
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma conj_sum_real {N : ℕ} {c : ℤ → ℂ} (hconj : ∀ n : ℤ, c (-n) = starRingEnd ℂ (c n)) (x : ℝ) :
    ((∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * expMode n x).re : ℂ) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * expMode n x := by
  set S : ℂ := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * expMode n x
  have hS : starRingEnd ℂ S = S := by
    simp only [S, map_sum]
    refine Finset.sum_bij (fun n _ => -n) (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun _ _ _ _ h => neg_inj.mp h)
      (fun m hm => ⟨-m, by simp only [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
      (fun n _ => by rw [map_mul, hconj n, expMode_conj])
  have him : S.im = 0 := by
    have := congrArg Complex.im hS
    simp only [Complex.conj_im] at this
    linarith
  apply Complex.ext
  · simp
  · simp [him]

private lemma freeMode_eq_zero_of_gt (sample : OMA.S_arxiv_2604_05938.WaveNoise) (α β : ℝ)
    (N : ℕ) {n : ℤ} (hn : N < n.natAbs) (t : ℝ) :
    freeMode sample α β N n t = 0 ∧ freeMode' sample α β N n t = 0 := by
  have hnot : ¬ n.natAbs ≤ N := not_le.mpr hn
  simp [freeMode, freeMode', OMA.S_arxiv_2604_05938.truncatedData, hnot]

private lemma freeMode_hasDerivAt {β : ℝ} (hβ0 : 0 < β)
    (sample : OMA.S_arxiv_2604_05938.WaveNoise) (α : ℝ) (N : ℕ) (n : ℤ) (t : ℝ) :
    HasDerivAt (freeMode sample α β N n) (freeMode' sample α β N n t) t ∧
    HasDerivAt (freeMode' sample α β N n)
      (-((freq β n ^ 2 : ℝ) : ℂ) * freeMode sample α β N n t) t := by
  by_cases hn : n = 0
  · subst hn
    have hf0 : freq β 0 = 0 := by simp [freq, Real.zero_rpow hβ0.ne']
    have hfm : freeMode sample α β N 0 = fun (s : ℝ) =>
        OMA.S_arxiv_2604_05938.truncatedData sample 0 α N 0 +
          OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N 0 * (s : ℂ) := by
      ext s; simp [freeMode, sinMult, hf0]
    have hfm' : freeMode' sample α β N 0 = fun _ =>
        OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N 0 := by
      ext s; simp [freeMode', hf0]
    rw [hfm, hfm']
    constructor
    · have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have h2 := (hasDerivAt_const t (OMA.S_arxiv_2604_05938.truncatedData sample 0 α N 0)).fun_add
        (h1.const_mul (OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N 0))
      simpa only [zero_add, mul_one] using h2
    · simpa [hf0] using hasDerivAt_const t (OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N 0)
  · set om := freq β n
    have hom : 0 < om := freq_pos hn
    have hcos : HasDerivAt (fun s : ℝ => (Real.cos (s * om) : ℂ)) (-(om : ℂ) * (Real.sin (t * om) : ℂ)) t := by
      have h1 : HasDerivAt (fun s => Real.cos (s * om)) (-Real.sin (t * om) * om) t := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_cos (t * om)).comp t (by simpa using (hasDerivAt_id t).mul_const om)
      have h2 := h1.ofReal_comp
      have heq : ((-Real.sin (t * om) * om : ℝ) : ℂ) = -(om : ℂ) * (Real.sin (t * om) : ℂ) := by push_cast; ring
      rwa [heq] at h2
    have hsin : HasDerivAt (fun s : ℝ => (Real.sin (s * om) : ℂ)) ((om : ℂ) * (Real.cos (t * om) : ℂ)) t := by
      have h1 : HasDerivAt (fun s => Real.sin (s * om)) (Real.cos (t * om) * om) t := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_sin (t * om)).comp t (by simpa using (hasDerivAt_id t).mul_const om)
      have h2 := h1.ofReal_comp
      have heq : ((Real.cos (t * om) * om : ℝ) : ℂ) = (om : ℂ) * (Real.cos (t * om) : ℂ) := by push_cast; ring
      rwa [heq] at h2
    have hsm : HasDerivAt (fun s : ℝ => (sinMult β s n : ℂ)) (Real.cos (t * om) : ℂ) t := by
      have hfun : (fun s : ℝ => (sinMult β s n : ℂ)) = fun s => (Real.sin (s * om) : ℂ) / (om : ℂ) := by
        ext s; simp [sinMult, if_neg hn, om]
      rw [hfun]
      have hd := hsin.div_const (om : ℂ)
      have hval : (om : ℂ) * (Real.cos (t * om) : ℂ) / (om : ℂ) = (Real.cos (t * om) : ℂ) := by
        have homC : (om : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom.ne'
        field_simp [homC]
      rwa [hval] at hd
    constructor
    · have hd := (hcos.const_mul (OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n)).add
        (hsm.const_mul (OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n))
      have hval : OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n * (-(om : ℂ) * (Real.sin (t * om) : ℂ)) +
          OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n * (Real.cos (t * om) : ℂ) =
          freeMode' sample α β N n t := by simp [freeMode', om]; ring
      rwa [hval] at hd
    · have hd := (hsin.const_mul (-((om : ℝ) : ℂ) * OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n)).add
        (hcos.const_mul (OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n))
      have hval : -((om : ℝ) : ℂ) * OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n *
            ((om : ℂ) * (Real.cos (t * om) : ℂ)) +
          OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n *
            (-(om : ℂ) * (Real.sin (t * om) : ℂ)) =
          -((om ^ 2 : ℝ) : ℂ) * freeMode sample α β N n t := by
        have homC : ((freq β n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom.ne'
        simp only [freeMode, sinMult, if_neg hn, om, Complex.ofReal_div]
        push_cast; field_simp [homC]; ring
      rwa [hval] at hd

private lemma freeMode_contDiff (sample : OMA.S_arxiv_2604_05938.WaveNoise) (α β : ℝ) (N : ℕ) (n : ℤ) :
    ContDiff ℝ ∞ (freeMode sample α β N n) := by
  unfold freeMode
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (Real.cos (t * freq β n) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => (sinMult β t n : ℂ)) := by
    by_cases hn : n = 0
    · subst hn
      have : (fun t : ℝ => (sinMult β t 0 : ℂ)) = fun (t : ℝ) => (t : ℂ) := by ext t; simp [sinMult]
      rw [this]; exact Complex.ofRealCLM.contDiff
    · have : (fun t : ℝ => (sinMult β t n : ℂ)) =
          fun t => (Real.sin (t * freq β n) : ℂ) / (freq β n : ℂ) := by
        ext t; simp [sinMult, if_neg hn]
      rw [this]
      exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const))).div_const _
  exact (contDiff_const.mul h1).add (contDiff_const.mul h2)

/-- Complete package of analytical properties for the free wave truncation `z N`. -/
private lemma freeWave_properties {β α : ℝ} (hβ0 : 0 < β)
    (sample : OMA.S_arxiv_2604_05938.WaveNoise) (z : ℕ → ℝ → ℝ → ℝ)
    (hz : ∀ (N : ℕ) (t x : ℝ),
      z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
        let freq := |2 * Real.pi * (n : ℝ)| ^ β
        (OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
          OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n *
            ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
          Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re)
    (N : ℕ) :
    (∀ t x, (z N t x : ℂ) = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode sample α β N n t * expMode n x) ∧
    ContDiff ℝ ∞ (Function.uncurry (z N)) ∧
    (∀ t, Function.Periodic (z N t) 1) ∧
    (∀ t n, OMA.S_arxiv_2604_05938.spatialFourier (z N t) n = freeMode sample α β N n t) ∧
    (∀ t n, OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z N) t) n =
      freeMode' sample α β N n t) ∧
    (∀ t n, OMA.S_arxiv_2604_05938.spatialFourier (fun x => iteratedDeriv 2 (fun τ => z N τ x) t) n +
      ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * OMA.S_arxiv_2604_05938.spatialFourier (z N t) n = 0) ∧
    (∀ n, OMA.S_arxiv_2604_05938.spatialFourier (z N 0) n = OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n) ∧
    (∀ n, OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z N) 0) n =
      OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n) := by
  have hzC : ∀ t x, (z N t x : ℂ) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode sample α β N n t * expMode n x := by
    intro t x
    rw [hz N t x]
    have hfun : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        let freq := |2 * Real.pi * (n : ℝ)| ^ β
        (OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
          OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n *
            ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
          Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode sample α β N n t * expMode n x := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [freeMode, freq, sinMult, expMode]
    rw [hfun]
    exact conj_sum_real (fun n => freeMode_neg sample α β N n t) x
  have hcd : ContDiff ℝ ∞ (Function.uncurry (z N)) := by
    have hfun : Function.uncurry (z N) =
        fun q : ℝ × ℝ => (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode sample α β N n q.1 * expMode n q.2).re := by
      ext q
      have := congrArg Complex.re (hzC q.1 q.2)
      simpa [Function.uncurry] using this
    rw [hfun]
    refine Complex.reCLM.contDiff.comp (ContDiff.sum fun n _ => ?_)
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => freeMode sample α β N n q.1) :=
      (freeMode_contDiff sample α β N n).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => expMode n q.2) :=
      (Complex.contDiff_exp.comp
        (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))).comp contDiff_snd
    exact h1.mul h2
  have hper : ∀ t, Function.Periodic (z N t) 1 := fun t x => by
    apply Complex.ofReal_injective
    rw [hzC t (x + 1), hzC t x]
    refine Finset.sum_congr rfl fun n _ => by rw [expMode_periodic n x]
  -- Helper: spatialFourier of a finite trig polynomial `∑_{|k| ≤ N} c k * expMode k x`
  have hsf_fin : ∀ (g : ℝ → ℝ) (c : ℤ → ℂ),
      (∀ x, (g x : ℂ) = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * expMode k x) →
      (∀ k, N < k.natAbs → c k = 0) →
      ∀ n : ℤ, OMA.S_arxiv_2604_05938.spatialFourier g n = c n := by
    intro g c hg hcz n
    rw [spatialFourier_eq_expMode]
    simp_rw [hg, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · have heach : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (∫ x in (0 : ℝ)..1, c k * expMode k x * expMode (-n) x) = if k = n then c n else 0 := by
        intro k _
        have hrw : (fun x => c k * expMode k x * expMode (-n) x) = fun x => c k * expMode (k - n) x := by
          ext x; rw [mul_assoc, sub_eq_add_neg, expMode_add]
        rw [hrw, intervalIntegral.integral_const_mul, integral_expMode_zero_one]
        by_cases hkn : k = n
        · subst hkn; simp
        · have : k - n ≠ 0 := sub_ne_zero.mpr hkn
          simp [hkn, this]
      rw [Finset.sum_congr rfl heach, Finset.sum_ite_eq']
      by_cases hmem : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      · simp [hmem]
      · simp only [if_neg hmem]
        have hgt : N < n.natAbs := by simp only [Finset.mem_Icc] at hmem; omega
        exact (hcz n hgt).symm
    · intro k _
      exact (((continuous_const.mul (continuous_expMode k)).mul (continuous_expMode (-n))).intervalIntegrable _ _)
  have hsf_z : ∀ t n, OMA.S_arxiv_2604_05938.spatialFourier (z N t) n = freeMode sample α β N n t := fun t =>
    hsf_fin (z N t) (fun k => freeMode sample α β N k t) (hzC t)
      (fun k hk => (freeMode_eq_zero_of_gt sample α β N hk t).1)
  have hvel_C : ∀ t x, (OMA.S_arxiv_2604_05938.waveVelocity (z N) t x : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode' sample α β N k t * expMode k x := by
    intro t x
    have hd_sum : HasDerivAt (fun τ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode sample α β N k τ * expMode k x)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode' sample α β N k t * expMode k x) t := by
      have h1 := HasDerivAt.fun_sum (u := Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun k _ => (freeMode_hasDerivAt hβ0 sample α N k t).1.mul_const (expMode k x))
      exact h1
    have hfun : (fun τ => (z N τ x : ℂ)) =
        fun τ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode sample α β N k τ * expMode k x :=
      funext fun τ => hzC τ x
    rw [← hfun] at hd_sum
    have hd_real : HasDerivAt (fun τ => z N τ x)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode' sample α β N k t * expMode k x).re t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_sum
      have hfun2 : (fun τ => ((z N τ x : ℂ)).re) = fun τ => z N τ x := by ext τ; simp
      simpa only [Function.comp_def, Complex.reCLM_apply, hfun2] using h1
    have hvel_eq : OMA.S_arxiv_2604_05938.waveVelocity (z N) t x =
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode' sample α β N k t * expMode k x).re :=
      hd_real.deriv
    rw [hvel_eq]
    exact conj_sum_real (fun k => freeMode'_neg sample α β N k t) x
  have hsf_vel : ∀ t n, OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z N) t) n =
      freeMode' sample α β N n t := fun t =>
    hsf_fin (OMA.S_arxiv_2604_05938.waveVelocity (z N) t) (fun k => freeMode' sample α β N k t) (hvel_C t)
      (fun k hk => (freeMode_eq_zero_of_gt sample α β N hk t).2)
  have hacc_C : ∀ t x, ((iteratedDeriv 2 (fun τ => z N τ x) t : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-((freq β k ^ 2 : ℝ) : ℂ) * freeMode sample α β N k t) * expMode k x := by
    intro t x
    have hd_sum : HasDerivAt
        (fun τ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode' sample α β N k τ * expMode k x)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-((freq β k ^ 2 : ℝ) : ℂ) * freeMode sample α β N k t) * expMode k x) t :=
      HasDerivAt.fun_sum (u := Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun k _ => (freeMode_hasDerivAt hβ0 sample α N k t).2.mul_const (expMode k x))
    have hfun : (fun τ => (OMA.S_arxiv_2604_05938.waveVelocity (z N) τ x : ℂ)) =
        fun τ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode' sample α β N k τ * expMode k x :=
      funext fun τ => hvel_C τ x
    rw [← hfun] at hd_sum
    have hd_real : HasDerivAt (fun τ => OMA.S_arxiv_2604_05938.waveVelocity (z N) τ x)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-((freq β k ^ 2 : ℝ) : ℂ) * freeMode sample α β N k t) * expMode k x).re t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_sum
      have hfun2 : (fun τ => ((OMA.S_arxiv_2604_05938.waveVelocity (z N) τ x : ℂ)).re) =
          fun τ => OMA.S_arxiv_2604_05938.waveVelocity (z N) τ x := by ext τ; simp
      simpa only [Function.comp_def, Complex.reCLM_apply, hfun2] using h1
    have h2_eq : iteratedDeriv 2 (fun τ => z N τ x) t =
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-((freq β k ^ 2 : ℝ) : ℂ) * freeMode sample α β N k t) * expMode k x).re := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hd_real.deriv
    rw [h2_eq]
    refine conj_sum_real (fun k => ?_) x
    rw [map_mul, map_neg, Complex.conj_ofReal, freq_neg, freeMode_neg]
  have hpde : ∀ t n, OMA.S_arxiv_2604_05938.spatialFourier (fun x => iteratedDeriv 2 (fun τ => z N τ x) t) n +
      ((|2 * Real.pi * (n : ℝ)| ^ (2 * β) : ℝ) : ℂ) * OMA.S_arxiv_2604_05938.spatialFourier (z N t) n = 0 := by
    intro t n
    have hsf2 := hsf_fin (fun x => iteratedDeriv 2 (fun τ => z N τ x) t)
      (fun k => -((freq β k ^ 2 : ℝ) : ℂ) * freeMode sample α β N k t) (hacc_C t)
      (fun k hk => by rw [(freeMode_eq_zero_of_gt sample α β N hk t).1, mul_zero]) n
    rw [hsf2, hsf_z t n, ← freq_sq_eq_rpow n]
    ring
  refine ⟨hzC, hcd, hper, hsf_z, hsf_vel, hpde, fun n => ?_, fun n => ?_⟩
  · rw [hsf_z 0 n]
    by_cases hn : n = 0
    · subst hn; simp [freeMode, sinMult]
    · simp [freeMode, sinMult, if_neg hn]
  · rw [hsf_vel 0 n]; simp [freeMode']

/-- Space-time derivative bounds for a single free wave cutoff `z N`, matching `solV_joint_smooth_and_pde`. -/
private lemma freeWave_smooth_bounds {β α T₀ : ℝ} (hβ0 : 0 < β) (hT0 : 0 < T₀)
    (sample : OMA.S_arxiv_2604_05938.WaveNoise) (z : ℕ → ℝ → ℝ → ℝ)
    (hz : ∀ (N : ℕ) (t x : ℝ),
      z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
        let freq := |2 * Real.pi * (n : ℝ)| ^ β
        (OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
          OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n *
            ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
          Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re)
    (N : ℕ) :
    (∀ m : ℕ,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ContDiff ℝ m (z N t)) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (z N p.1) p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ) ∧
      ∃ Bz : ℝ, 0 ≤ Bz ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x, |iteratedDeriv m (z N t) x| ≤ Bz) ∧
    (∀ j m : ℕ,
      (∀ x, ContDiffOn ℝ j (fun τ => z N τ x) (Set.Ioo (-T₀) T₀)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, ContDiff ℝ m (fun x => iteratedDeriv j (fun τ => z N τ x) t)) ∧
      (∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun x => iteratedDeriv j (fun τ => z N τ x) t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z N τ x) p.1) p.2)
        (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo (-T₀) T₀, ∀ x,
        |iteratedDeriv m (fun x => iteratedDeriv j (fun τ => z N τ x) t) x| ≤ B) := by
  obtain ⟨hzC, _, _, _, _, _, _, _⟩ := freeWave_properties hβ0 sample z hz N
  -- Explicit formula for mixed derivatives `(j in t, m in x)` of `z N`
  have hexp_iter : ∀ (n : ℤ) (m : ℕ) (x : ℝ),
      iteratedDeriv m (expMode n) x = (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * expMode n x := by
    intro n m
    induction m with
    | zero => intro x; simp [iteratedDeriv_zero]
    | succ m ih =>
        intro x
        rw [iteratedDeriv_succ, show iteratedDeriv m (expMode n) =
          fun y => (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * expMode n y from funext ih]
        set c : ℂ := ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I
        have hlin : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        have hexp : HasDerivAt (expMode n) (c * expMode n x) x := by
          have h1 := hlin.cexp
          have hfun : (fun y : ℝ => Complex.exp (c * (y : ℂ))) = expMode n := by
            ext y; simp only [expMode, c]; congr 1; push_cast; ring
          have hpt : Complex.exp (c * (x : ℂ)) = expMode n x := congrFun hfun x
          rw [hfun, hpt] at h1
          have hval : expMode n x * (c * 1) = c * expMode n x := by ring
          rwa [hval] at h1
        rw [(hexp.const_mul (c ^ m)).deriv, pow_succ]; ring
  have hmixed : ∀ (j m : ℕ) (t x : ℝ),
      iteratedDeriv m (fun y => iteratedDeriv j (fun τ => z N τ y) t) x =
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          iteratedDeriv j (freeMode sample α β N n) t *
            ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * expMode n x)).re := by
    intro j m t x
    -- First compute time derivative of `z N · y`
    have ht_eq : ∀ y : ℝ, iteratedDeriv j (fun τ => z N τ y) t =
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), iteratedDeriv j (freeMode sample α β N n) t * expMode n y).re := by
      intro y
      have hfun : (fun τ => z N τ y) = fun τ =>
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (freeMode sample α β N n τ * expMode n y).re := by
        ext τ
        have := congrArg Complex.re (hzC τ y)
        simpa [Complex.re_sum] using this
      rw [hfun]
      have hsum_fn : (fun τ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (freeMode sample α β N n τ * expMode n y).re) =
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fun τ => (freeMode sample α β N n τ * expMode n y).re := by
        ext τ; simp
      rw [hsum_fn, iteratedDeriv_sum (fun n _ =>
        show ContDiffAt ℝ j (fun τ => (freeMode sample α β N n τ * expMode n y).re) t from
          (Complex.reCLM.contDiff.comp ((freeMode_contDiff sample α β N n).mul contDiff_const)).contDiffAt.of_le (natCast_le_infty j))]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hre_comm : ∀ (k : ℕ) (f : ℝ → ℂ), ContDiff ℝ ∞ f → ∀ y,
          iteratedDeriv k (fun τ => (f τ).re) y = (iteratedDeriv k f y).re := by
        intro k
        induction k with
        | zero => intro f _ y; simp [iteratedDeriv_zero]
        | succ k ihk =>
            intro f hf y
            rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv k (fun τ => (f τ).re) =
              fun τ => (iteratedDeriv k f τ).re from funext (ihk f hf)]
            have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) y) y :=
              ((hf.of_le (natCast_le_infty (k + 1))).differentiable_iteratedDeriv' k y).hasDerivAt
            exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd).deriv
      rw [hre_comm j _ ((freeMode_contDiff sample α β N n).mul contDiff_const) t, iteratedDeriv_mul_const_field]
    have hfun_x : (fun y => iteratedDeriv j (fun τ => z N τ y) t) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fun y => (iteratedDeriv j (freeMode sample α β N n) t * expMode n y).re := by
      ext y; rw [ht_eq y, Complex.re_sum, Finset.sum_apply]
    rw [hfun_x, iteratedDeriv_sum (fun n _ => by
      have hexp : ContDiff ℝ ∞ (expMode n) :=
        Complex.contDiff_exp.comp
          (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))
      exact show ContDiffAt ℝ m (fun y => (iteratedDeriv j (freeMode sample α β N n) t * expMode n y).re) x from
        (Complex.reCLM.contDiff.comp (contDiff_const.mul hexp)).contDiffAt.of_le (natCast_le_infty m))]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hexp : ContDiff ℝ ∞ (expMode n) :=
      Complex.contDiff_exp.comp
        (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))
    have hre_comm : ∀ (k : ℕ) (f : ℝ → ℂ), ContDiff ℝ ∞ f → ∀ y,
        iteratedDeriv k (fun s => (f s).re) y = (iteratedDeriv k f y).re := by
      intro k
      induction k with
      | zero => intro f _ y; simp [iteratedDeriv_zero]
      | succ k ihk =>
          intro f hf y
          rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv k (fun s => (f s).re) =
            fun s => (iteratedDeriv k f s).re from funext (ihk f hf)]
          have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) y) y :=
            ((hf.of_le (natCast_le_infty (k + 1))).differentiable_iteratedDeriv' k y).hasDerivAt
          exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd).deriv
    rw [hre_comm m _ (contDiff_const.mul hexp) x, iteratedDeriv_const_mul_field, hexp_iter n m x]
  -- Continuity and compactness bound on `[-R, R] × ℝ` for any R > 0
  have hgen : ∀ (R : ℝ) (j m : ℕ),
      (∀ t, ContDiff ℝ m (fun y => iteratedDeriv j (fun τ => z N τ y) t)) ∧
      Continuous (fun p : ℝ × ℝ => iteratedDeriv m (fun y => iteratedDeriv j (fun τ => z N τ y) p.1) p.2) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (-R) R, ∀ x,
        |iteratedDeriv m (fun y => iteratedDeriv j (fun τ => z N τ y) t) x| ≤ B := by
    intro R j m
    have hcd_x : ∀ t, ContDiff ℝ m (fun y => iteratedDeriv j (fun τ => z N τ y) t) := by
      intro t
      have hfun : (fun y => iteratedDeriv j (fun τ => z N τ y) t) =
          fun y => (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            iteratedDeriv j (freeMode sample α β N n) t * expMode n y).re := by
        ext y; simpa [iteratedDeriv_zero] using hmixed j 0 t y
      rw [hfun]
      refine (Complex.reCLM.contDiff.comp (ContDiff.sum fun n _ => contDiff_const.mul ?_)).of_le (natCast_le_infty m)
      exact Complex.contDiff_exp.comp
        (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))
    have hcont : Continuous (fun p : ℝ × ℝ => iteratedDeriv m (fun y => iteratedDeriv j (fun τ => z N τ y) p.1) p.2) := by
      have hfun : (fun p : ℝ × ℝ => iteratedDeriv m (fun y => iteratedDeriv j (fun τ => z N τ y) p.1) p.2) =
          fun p => (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            iteratedDeriv j (freeMode sample α β N n) p.1 *
              ((((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ m * expMode n p.2)).re :=
        funext fun p => hmixed j m p.1 p.2
      rw [hfun]
      refine Complex.continuous_re.comp (continuous_finset_sum _ fun n _ => ?_)
      have h1 : Continuous (fun p : ℝ × ℝ => iteratedDeriv j (freeMode sample α β N n) p.1) :=
        ((freeMode_contDiff sample α β N n).continuous_iteratedDeriv j (natCast_le_infty j)).comp continuous_fst
      exact h1.mul (continuous_const.mul ((continuous_expMode n).comp continuous_snd))
    have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (-R) R, ∀ x,
        |iteratedDeriv m (fun y => iteratedDeriv j (fun τ => z N τ y) t) x| ≤ B := by
      have hterm : ∀ n : ℤ, ∃ Mn : ℝ, 0 ≤ Mn ∧ ∀ t ∈ Set.Icc (-R) R,
          ‖iteratedDeriv j (freeMode sample α β N n) t‖ ≤ Mn := by
        intro n
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
          ((freeMode_contDiff sample α β N n).continuous_iteratedDeriv j (natCast_le_infty j)).continuousOn
        exact ⟨max M 0, le_max_right _ _, fun t ht => (hM t ht).trans (le_max_left _ _)⟩
      choose Mn hMn0 hMn using hterm
      refine ⟨∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Mn n * |2 * Real.pi * (n : ℝ)| ^ m,
        Finset.sum_nonneg fun n _ => mul_nonneg (hMn0 n) (by positivity), fun t ht x => ?_⟩
      rw [hmixed j m t x]
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_))
      rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, expMode_norm, mul_one]
      exact mul_le_mul_of_nonneg_right (hMn n t ht) (by positivity)
    exact ⟨hcd_x, hcont, hbound⟩
  constructor
  · intro m
    obtain ⟨hcd_x, hcont, ⟨B, hB0, hB⟩⟩ := hgen 1 0 m
    refine ⟨fun t _ => by simpa [iteratedDeriv_zero] using hcd_x t,
      by simpa [iteratedDeriv_zero] using hcont.continuousOn,
      ⟨B, hB0, fun t ht x => by simpa [iteratedDeriv_zero] using hB t ht x⟩⟩
  · intro j m
    obtain ⟨hcd_x, hcont, ⟨B, hB0, hB⟩⟩ := hgen T₀ j m
    have hcd_t : ∀ x, ContDiffOn ℝ j (fun τ => z N τ x) (Set.Ioo (-T₀) T₀) := by
      intro x
      have hfun : (fun τ => z N τ x) = fun τ =>
          (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), freeMode sample α β N n τ * expMode n x).re := by
        ext τ; have := congrArg Complex.re (hzC τ x); simpa using this
      rw [hfun]
      exact ((Complex.reCLM.contDiff.comp (ContDiff.sum fun n _ =>
        (freeMode_contDiff sample α β N n).mul contDiff_const)).of_le (natCast_le_infty j)).contDiffOn
    have hper_j : ∀ t ∈ Set.Ioo (-T₀) T₀, Function.Periodic (fun y => iteratedDeriv j (fun τ => z N τ y) t) 1 := by
      intro t _ x
      have h1 := hmixed j 0 t (x + 1)
      have h2 := hmixed j 0 t x
      simp only [iteratedDeriv_zero, pow_zero, one_mul] at h1 h2
      dsimp only
      rw [h1, h2]
      congr 1
      refine Finset.sum_congr rfl fun n _ => by rw [expMode_periodic n x]
    exact ⟨hcd_t, fun t _ => hcd_x t, hper_j, hcont.continuousOn,
      ⟨B, hB0, fun t ht x => hB t (Set.Ioo_subset_Icc_self ht) x⟩⟩

/-- Uniform `C^γ` bound on `[-1, 1]` for all `z N` from Cauchy convergence `hfree`. -/
private lemma freeWave_uniform_holder {β α γ : ℝ} (hβ0 : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (sample : OMA.S_arxiv_2604_05938.WaveNoise) (z : ℕ → ℝ → ℝ → ℝ)
    (hz : ∀ (N : ℕ) (t x : ℝ),
      z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
        let freq := |2 * Real.pi * (n : ℝ)| ^ β
        (OMA.S_arxiv_2604_05938.truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
          OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) N n *
            ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
          Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re)
    (hfree : ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N,
      ∀ t ∈ Set.Icc (-R) R, ∀ x y : ℝ,
        let d : ℝ → ℝ := fun x => z M t x - z K t x
        |d x| ≤ ε ∧ |d x - d y| ≤ ε * |x - y| ^ γ) :
    ∃ Mz : ℝ, 1 ≤ Mz ∧ ∀ (N : ℕ), ∀ t ∈ Set.Icc (-1 : ℝ) 1, IsHolderBound γ Mz (z N t) := by
  -- Each fixed `z k` has a C^γ bound on `[-1, 1]` from its C^0 and C^1 spatial bounds
  have hone : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, IsHolderBound γ Mk (z k t) := by
    intro k
    have hsm := (freeWave_smooth_bounds hβ0 zero_lt_one sample z hz k).1
    obtain ⟨_, _, ⟨B0, hB0, h0⟩⟩ := hsm 0
    obtain ⟨hcd1, _, ⟨B1, hB1, h1⟩⟩ := hsm 1
    refine ⟨max (2 * B0) B1, by positivity, fun t ht => ⟨fun x => ?_, fun x y => ?_⟩⟩
    · have hx : |z k t x| ≤ B0 := by simpa [iteratedDeriv_zero] using h0 t ht x
      linarith [le_max_left (2 * B0) B1]
    · by_cases hxy : |x - y| ≤ 1
      · have hlip : |z k t x - z k t y| ≤ B1 * |x - y| := by
          have hd : ∀ w : ℝ, HasDerivAt (z k t) (iteratedDeriv 1 (z k t) w) w := fun w => by
            simpa [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv_of_contDiff (m := 0) (by simpa using hcd1 t ht) w
          have hdist := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun w _ => (hd w).hasDerivWithinAt)
            (fun w _ => by rw [Real.norm_eq_abs]; exact h1 t ht w)
            convex_univ (Set.mem_univ y) (Set.mem_univ x)
          simpa [Real.norm_eq_abs] using hdist
        have hpow : |x - y| ≤ |x - y| ^ γ := by
          by_cases h0' : |x - y| = 0
          · simp [h0', Real.zero_rpow hγ0.ne']
          · have hpos : 0 < |x - y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0')
            calc |x - y| = |x - y| ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ |x - y| ^ γ := Real.rpow_le_rpow_of_exponent_ge hpos hxy hγ1.le
        calc |z k t x - z k t y| ≤ B1 * |x - y| := hlip
          _ ≤ B1 * |x - y| ^ γ := mul_le_mul_of_nonneg_left hpow hB1
          _ ≤ max (2 * B0) B1 * |x - y| ^ γ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)
      · push_neg at hxy
        have hpow : 1 ≤ |x - y| ^ γ := Real.one_le_rpow hxy.le hγ0.le
        have hx : |z k t x| ≤ B0 := by simpa [iteratedDeriv_zero] using h0 t ht x
        have hy : |z k t y| ≤ B0 := by simpa [iteratedDeriv_zero] using h0 t ht y
        calc |z k t x - z k t y| ≤ |z k t x| + |z k t y| := abs_sub _ _
          _ ≤ 2 * B0 := by linarith
          _ = (2 * B0) * 1 := (mul_one _).symm
          _ ≤ (2 * B0) * |x - y| ^ γ := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ max (2 * B0) B1 * |x - y| ^ γ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  choose Mk hMk0 hMk using hone
  obtain ⟨N₀, hN₀⟩ := hfree 1 1 zero_lt_one zero_lt_one
  let M₀ : ℝ := max 1 (∑ k ∈ Finset.range (N₀ + 1), Mk k)
  have hM₀_ge : ∀ k ≤ N₀, Mk k ≤ M₀ := fun k hk =>
    (Finset.single_le_sum (fun i _ => hMk0 i) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  refine ⟨M₀ + 1, by linarith [le_max_left 1 (∑ k ∈ Finset.range (N₀ + 1), Mk k)], fun N t ht => ?_⟩
  by_cases hN : N ≤ N₀
  · exact (hMk N t ht).mono (by linarith [hM₀_ge N hN])
  · push_neg at hN
    have hdiff : IsHolderBound γ 1 (fun x => z N t x - z N₀ t x) :=
      ⟨fun x => (hN₀ N hN.le N₀ le_rfl t ht x 0).1, fun x y => (hN₀ N hN.le N₀ le_rfl t ht x y).2⟩
    have hbase : IsHolderBound γ M₀ (z N₀ t) := (hMk N₀ t ht).mono (hM₀_ge N₀ le_rfl)
    have hsum := hbase.add hdiff
    have heq : (fun x => z N₀ t x + (z N t x - z N₀ t x)) = z N t := by ext x; ring
    rwa [heq] at hsum

/-- Finite-set Parseval inequality for continuous functions on `[0, 1]`. -/
private lemma parseval_finset {g : ℝ → ℝ} (hg : Continuous g) (S : Finset ℤ) :
    S.sum (fun n => ‖OMA.S_arxiv_2604_05938.spatialFourier g n‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..1, |g x| ^ 2 := by
  have hab : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp hg).continuousOn
  have hL2 : MemLp (fun x : ℝ => (g x : ℂ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound (Complex.continuous_ofReal.comp hg).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x (Set.Ioc_subset_Icc_self hx)
  have hhs := hasSum_sq_fourierCoeffOn hab hL2
  have hcoeff : ∀ n : ℤ, fourierCoeffOn hab (fun x : ℝ => (g x : ℂ)) n =
      OMA.S_arxiv_2604_05938.spatialFourier g n := by
    intro n
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, spatialFourier_eq_expMode]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 1
    simp only [expMode, div_one]
    congr 1; push_cast; ring
  have hrhs : ((1 : ℝ) - 0)⁻¹ • (∫ x in (0 : ℝ)..1, ‖(g x : ℂ)‖ ^ 2) = ∫ x in (0 : ℝ)..1, |g x| ^ 2 := by
    simp only [sub_zero, inv_one, one_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [hrhs] at hhs
  have hhs' : HasSum (fun n : ℤ => ‖OMA.S_arxiv_2604_05938.spatialFourier g n‖ ^ 2)
      (∫ x in (0 : ℝ)..1, |g x| ^ 2) := hhs.congr_fun fun n => by rw [hcoeff n]
  exact hhs'.summable.sum_le_tsum S (fun _ _ => sq_nonneg _) |>.trans_eq hhs'.tsum_eq

/-- Dyadic Parseval embedding `C^γ(𝕋) ↪ H^s(𝕋)` for `0 < s < γ < 1`. -/
private lemma holder_sobolev_bound {s γ : ℝ} (hs0 : 0 < s) (hsγ : s < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 0 ≤ M → ∀ {f : ℝ → ℝ},
      Continuous f → Function.Periodic f 1 → IsHolderBound γ M f →
      ∀ F : Finset ℤ,
        F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
          ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) ≤ C * M ^ 2 := by
  have hq_lt : (2 : ℝ) ^ (2 * (s - γ)) < 1 := by
    calc (2 : ℝ) ^ (2 * (s - γ)) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hq_nn : 0 ≤ (2 : ℝ) ^ (2 * (s - γ)) := by positivity
  let C : ℝ := 1 + (5 * Real.pi) ^ (2 * s) / (1 - (2 : ℝ) ^ (2 * (s - γ)))
  have hC_pos : 0 < C := by
    have h1 : 0 < 1 - (2 : ℝ) ^ (2 * (s - γ)) := sub_pos.mpr hq_lt
    have h2 : 0 ≤ (5 * Real.pi) ^ (2 * s) / (1 - (2 : ℝ) ^ (2 * (s - γ))) := by positivity
    linarith
  refine ⟨C, hC_pos, fun {M} hM {f} hf hper hH F => ?_⟩
  -- Handle `n = 0` separately and partition nonzero `n ∈ F` into dyadic shells `2^j ≤ |n| < 2^{j+1}`
  let J : ℕ := F.sup (fun n => n.natAbs) + 1
  let shell : ℕ → Finset ℤ := fun j => F.filter (fun n => 2 ^ j ≤ n.natAbs ∧ n.natAbs < 2 ^ (j + 1))
  -- For each shell j, apply Parseval to `g_j x = f (x + h_j) - f x` with `h_j = 1 / (4 * 2^j)`
  have hshell_bound : ∀ j : ℕ,
      (shell j).sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
        ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) ≤
        (5 * Real.pi) ^ (2 * s) * M ^ 2 * ((2 : ℝ) ^ (2 * (s - γ))) ^ j := by
    intro j
    set h : ℝ := 1 / (4 * (2 : ℝ) ^ j)
    have hh_pos : 0 < h := by positivity
    let g : ℝ → ℝ := fun x => f (x + h) - f x
    have hg_cont : Continuous g := (hf.comp (continuous_id.add continuous_const)).sub hf
    have hsf_g : ∀ n : ℤ, OMA.S_arxiv_2604_05938.spatialFourier g n =
        (expMode n h - 1) * OMA.S_arxiv_2604_05938.spatialFourier f n := by
      intro n
      rw [spatialFourier_eq_expMode, spatialFourier_eq_expMode]
      have hsub_int : (∫ x in (0 : ℝ)..1, (g x : ℂ) * expMode (-n) x) =
          (∫ x in (0 : ℝ)..1, (f (x + h) : ℂ) * expMode (-n) x) -
          (∫ x in (0 : ℝ)..1, (f x : ℂ) * expMode (-n) x) := by
        have hi1 : IntervalIntegrable (fun x => (f (x + h) : ℂ) * expMode (-n) x) volume 0 1 :=
          ((Complex.continuous_ofReal.comp (hf.comp (continuous_id.add continuous_const))).mul
            (continuous_expMode (-n))).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun x => (f x : ℂ) * expMode (-n) x) volume 0 1 :=
          ((Complex.continuous_ofReal.comp hf).mul (continuous_expMode (-n))).intervalIntegrable _ _
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun x _ => by simp only [g]; push_cast; ring
      have hshift : (∫ x in (0 : ℝ)..1, (f (x + h) : ℂ) * expMode (-n) x) =
          expMode n h * ∫ x in (0 : ℝ)..1, (f x : ℂ) * expMode (-n) x := by
        have hrw : (fun x => (f (x + h) : ℂ) * expMode (-n) x) =
            fun x => expMode n h * ((f (x + h) : ℂ) * expMode (-n) (x + h)) := by
          ext x
          have he : expMode n h * expMode (-n) (x + h) = expMode (-n) x := by
            unfold expMode
            rw [← Complex.exp_add]
            congr 1; push_cast; ring
          calc (f (x + h) : ℂ) * expMode (-n) x
              = (f (x + h) : ℂ) * (expMode n h * expMode (-n) (x + h)) := by rw [he]
            _ = expMode n h * ((f (x + h) : ℂ) * expMode (-n) (x + h)) := by ring
        rw [hrw, intervalIntegral.integral_const_mul]
        congr 1
        have hcomp := intervalIntegral.integral_comp_add_right (fun z => (f z : ℂ) * expMode (-n) z) h
          (a := (0 : ℝ)) (b := 1)
        rw [hcomp]
        have hper' : Function.Periodic (fun z => (f z : ℂ) * expMode (-n) z) 1 := fun z => by
          dsimp only; rw [hper z, expMode_periodic (-n) z]
        have hsh := hper'.intervalIntegral_add_eq h 0
        have ha : (0 : ℝ) + h = h := zero_add h
        have hb : (1 : ℝ) + h = h + 1 := add_comm 1 h
        have hc : (0 : ℝ) + 1 = 1 := zero_add 1
        rw [ha, hb]; rwa [hc] at hsh
      rw [hsub_int, hshift]; ring
    -- Lower bound `‖expMode n h - 1‖^2 ≥ 2` for `n ∈ shell j`
    have hlower : ∀ n ∈ shell j, 2 * ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2 ≤
        ‖OMA.S_arxiv_2604_05938.spatialFourier g n‖ ^ 2 := by
      intro n hn
      simp only [shell, Finset.mem_filter] at hn
      rw [hsf_g n, norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      set θ : ℝ := 2 * Real.pi * (n : ℝ) * h
      have hnorm_sq : ‖expMode n h - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
        have hexp : expMode n h = Complex.exp ((θ : ℂ) * Complex.I) := rfl
        rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, Complex.one_re,
          Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, add_zero, Complex.one_im]
        have hcs := Real.cos_sq_add_sin_sq θ
        simp only [sq] at hcs
        linear_combination hcs
      rw [hnorm_sq]
      have habs_θ : Real.pi / 2 ≤ |θ| ∧ |θ| ≤ Real.pi := by
        have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have hθ_abs : |θ| = (Real.pi / 2) * ((n.natAbs : ℝ) / (2 : ℝ) ^ j) := by
          simp only [θ, h]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * (2 : ℝ) ^ j)),
            ← natAbs_cast_eq_abs]
          field_simp [h2j.ne']; ring
        rw [hθ_abs]
        have hlo : (2 : ℝ) ^ j ≤ (n.natAbs : ℝ) := by exact_mod_cast hn.2.1
        have hhi : (n.natAbs : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
          have : n.natAbs ≤ 2 ^ (j + 1) := hn.2.2.le
          have hcast : (n.natAbs : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast this
          simpa [pow_succ, mul_comm] using hcast
        constructor
        · have hge1 : 1 ≤ (n.natAbs : ℝ) / (2 : ℝ) ^ j := (one_le_div h2j).mpr hlo
          nlinarith [Real.pi_pos]
        · have hle2 : (n.natAbs : ℝ) / (2 : ℝ) ^ j ≤ 2 := (div_le_iff₀ h2j).mpr hhi
          nlinarith [Real.pi_pos]
      have hcos_le : Real.cos θ ≤ 0 := by
        rw [← Real.cos_abs θ]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le habs_θ.1 (by linarith [Real.pi_pos, habs_θ.2])
      linarith
    -- Upper bound `∫_0^1 |g x|^2 ≤ M^2 * (2^(-2γ))^j`
    have hint_g : (∫ x in (0 : ℝ)..1, |g x| ^ 2) ≤ M ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j := by
      have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ^ 2 ≤ M ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j := by
        intro x _
        have hgx : |g x| ≤ M * h ^ γ := by
          have := hH.2 (x + h) x
          simpa only [g, add_sub_cancel_left, abs_of_pos hh_pos] using this
        have hh_le : h ≤ ((2 : ℝ) ^ j)⁻¹ := by
          simp only [h]; rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
          linarith
        have hh_pow : h ^ γ ≤ ((2 : ℝ) ^ j)⁻¹ ^ γ := Real.rpow_le_rpow hh_pos.le hh_le (by linarith)
        have hsq : |g x| ^ 2 ≤ (M * ((2 : ℝ) ^ j)⁻¹ ^ γ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hgx.trans (mul_le_mul_of_nonneg_left hh_pow hM)) 2
        refine hsq.trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ j)⁻¹ ^ γ) 2, ← Real.rpow_mul (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * γ))) j, ← Real.rpow_mul (by norm_num)]
        congr 2; push_cast; ring
      calc ∫ x in (0 : ℝ)..1, |g x| ^ 2
          ≤ ∫ _ in (0 : ℝ)..1, (M ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j) :=
            intervalIntegral.integral_mono_on (by norm_num)
              ((hg_cont.abs.pow 2).intervalIntegrable _ _) (intervalIntegrable_const) hpt
        _ = M ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j := by simp
    -- Shell L^2 sum bound
    have hsum_L2 : (shell j).sum (fun n => ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) ≤
        M ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j := by
      have h1 : 2 * (shell j).sum (fun n => ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) ≤
          (shell j).sum (fun n => ‖OMA.S_arxiv_2604_05938.spatialFourier g n‖ ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hlower
      have h2 := (parseval_finset hg_cont (shell j)).trans hint_g
      have hnn : 0 ≤ (shell j).sum (fun n => ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    -- Upper bound on `waveBracket n ^ (2 * s)` for `n ∈ shell j`
    have hbr : ∀ n ∈ shell j,
        OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) ≤
          (5 * Real.pi) ^ (2 * s) * ((2 : ℝ) ^ (2 * s)) ^ j := by
      intro n hn
      simp only [shell, Finset.mem_filter] at hn
      have hle_wb : OMA.S_arxiv_2604_05938.waveBracket n ≤ 5 * Real.pi * (2 : ℝ) ^ j := by
        unfold OMA.S_arxiv_2604_05938.waveBracket
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hhi : (n.natAbs : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
          have : (n.natAbs : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hn.2.2.le
          simpa [pow_succ, mul_comm] using this
        have hnsq : (n : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ j) ^ 2 := by
          rw [← sq_abs, ← natAbs_cast_eq_abs]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
        have h1le : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
        have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        nlinarith [sq_nonneg (2 * Real.pi * (2 : ℝ) ^ j), sq_nonneg ((2 : ℝ) ^ j)]
      calc OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s)
          ≤ (5 * Real.pi * (2 : ℝ) ^ j) ^ (2 * s) :=
            Real.rpow_le_rpow (Real.sqrt_nonneg _) hle_wb (by positivity)
        _ = (5 * Real.pi) ^ (2 * s) * ((2 : ℝ) ^ j) ^ (2 * s) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (5 * Real.pi) ^ (2 * s) * ((2 : ℝ) ^ (2 * s)) ^ j := by
            congr 1
            rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (2 * s)) j, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
    calc (shell j).sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
            ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2)
        ≤ (shell j).sum (fun n => ((5 * Real.pi) ^ (2 * s) * ((2 : ℝ) ^ (2 * s)) ^ j) *
            ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hbr n hn) (sq_nonneg _)
      _ = ((5 * Real.pi) ^ (2 * s) * ((2 : ℝ) ^ (2 * s)) ^ j) *
            (shell j).sum (fun n => ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ ((5 * Real.pi) ^ (2 * s) * ((2 : ℝ) ^ (2 * s)) ^ j) *
            (M ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j) :=
          mul_le_mul_of_nonneg_left hsum_L2 (by positivity)
      _ = (5 * Real.pi) ^ (2 * s) * M ^ 2 * ((2 : ℝ) ^ (2 * (s - γ))) ^ j := by
          have hrp : ((2 : ℝ) ^ (2 * s)) ^ j * ((2 : ℝ) ^ (-(2 * γ))) ^ j = ((2 : ℝ) ^ (2 * (s - γ))) ^ j := by
            rw [← mul_pow, ← Real.rpow_add (by norm_num)]
            congr 2; ring
          calc (5 * Real.pi) ^ (2 * s) * ((2 : ℝ) ^ (2 * s)) ^ j * (M ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j)
              = (5 * Real.pi) ^ (2 * s) * M ^ 2 * (((2 : ℝ) ^ (2 * s)) ^ j * ((2 : ℝ) ^ (-(2 * γ))) ^ j) := by ring
            _ = (5 * Real.pi) ^ (2 * s) * M ^ 2 * ((2 : ℝ) ^ (2 * (s - γ))) ^ j := by rw [hrp]
  -- Cover `F` by `{0} ∪ ⋃_{j < J} shell j`
  have hcover : F ⊆ ({0} : Finset ℤ) ∪ (Finset.range J).biUnion shell := by
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_range, shell,
        Finset.mem_filter]
      right
      have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr h0
      refine ⟨Nat.log 2 n.natAbs, ?_, hn, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
      have hle_sup : n.natAbs ≤ F.sup (fun k => k.natAbs) := Finset.le_sup (f := fun k => k.natAbs) hn
      have hlog_le : Nat.log 2 n.natAbs ≤ n.natAbs := Nat.log_le_self 2 _
      omega
  have hterm_nn : ∀ n : ℤ, 0 ≤ OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
      ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2 := fun n =>
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _)
  have hzero_term : OMA.S_arxiv_2604_05938.waveBracket 0 ^ (2 * s) *
      ‖OMA.S_arxiv_2604_05938.spatialFourier f 0‖ ^ 2 ≤ M ^ 2 := by
    have hwb0 : OMA.S_arxiv_2604_05938.waveBracket 0 = 1 := by simp [OMA.S_arxiv_2604_05938.waveBracket]
    rw [hwb0, Real.one_rpow, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_spatialFourier_le_bound hf hM hH.1 0) 2
  have hunion_le : ∀ (A B : Finset ℤ), (A ∪ B).sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
      ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) ≤
      A.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
        ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) +
      B.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
        ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) := by
    intro A B
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun n =>
      OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) * ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2)
    have hnn : 0 ≤ (A ∩ B).sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
        ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) := Finset.sum_nonneg fun _ _ => hterm_nn _
    linarith
  have hbiUnion_le : ∀ (S : Finset ℕ), (S.biUnion shell).sum (fun n =>
      OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) * ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) ≤
      ∑ j ∈ S, (shell j).sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
        ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact (hunion_le (shell a) (s.biUnion shell)).trans (add_le_add le_rfl ih)
  calc F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
          ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2)
      ≤ (({0} : Finset ℤ) ∪ (Finset.range J).biUnion shell).sum
          (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
            ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => hterm_nn _
    _ ≤ ({0} : Finset ℤ).sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
            ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) +
        ((Finset.range J).biUnion shell).sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
            ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) :=
        hunion_le _ _
    _ ≤ M ^ 2 + ∑ j ∈ Finset.range J, (shell j).sum
          (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
            ‖OMA.S_arxiv_2604_05938.spatialFourier f n‖ ^ 2) := by
        refine add_le_add (by simpa using hzero_term) ?_
        exact hbiUnion_le (Finset.range J)
    _ ≤ M ^ 2 + ∑ j ∈ Finset.range J, ((5 * Real.pi) ^ (2 * s) * M ^ 2 * ((2 : ℝ) ^ (2 * (s - γ))) ^ j) :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ => hshell_bound j)
    _ = M ^ 2 + ((5 * Real.pi) ^ (2 * s) * M ^ 2) * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (2 * (s - γ))) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ M ^ 2 + ((5 * Real.pi) ^ (2 * s) * M ^ 2) * (1 / (1 - (2 : ℝ) ^ (2 * (s - γ)))) := by
        gcongr
        have hgeom := summable_geometric_of_lt_one hq_nn hq_lt
        rw [one_div]
        exact (hgeom.sum_le_tsum (Finset.range J) fun _ _ => pow_nonneg hq_nn _).trans_eq
          (tsum_geometric_of_lt_one hq_nn hq_lt)
    _ = C * M ^ 2 := by simp only [C]; ring

set_option maxHeartbeats 800000 in
/-- Main theorem proving `OMA.R_arxiv_2604_05938_R1.H2`. -/
theorem H2_proof : OMA.R_arxiv_2604_05938_R1.H2 := by
  intro β α s hβ0 hβ1 hα0 hα1 hs0 hs1 sample z hz hfree hdata
  set γ : ℝ := (s + α - 1 / 2) / 2
  have hγ_gt_s : s < γ := by dsimp [γ]; linarith
  have hγ0 : 0 < γ := hs0.trans hγ_gt_s
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  obtain ⟨Mz, hMz, hz_H⟩ := freeWave_uniform_holder hβ0 hγ0 hγ1 sample z hz hfree
  set T₀ : ℝ := min 1 (1 / (24 * (kernelConst β * 3) * (Mz + 1) ^ 3))
  obtain ⟨hT0, hT1, hb1, hb2⟩ := contrTime_spec hβ0 hMz
  change 0 < T₀ at hT0
  change T₀ ≤ 1 at hT1
  change T₀ * (kernelConst β * (1 + 2 * T₀)) * (4 * (Mz + 1) ^ 3) ≤ 1 at hb1
  change T₀ * (kernelConst β * (1 + 2 * T₀)) * (12 * (Mz + 1) ^ 2) ≤ 1 / 2 at hb2
  set T : ℝ := T₀ / 2 with hT_eq
  have hT_pos : 0 < T := by positivity
  let v : ℕ → ℝ → ℝ → ℝ := fun N => solV β (z N)
  let u : ℕ → ℝ → ℝ → ℝ := fun N t x => z N t x + v N t x
  -- Common facts for each `z N` and `v N`
  have hz_prop := fun N => freeWave_properties hβ0 sample z hz N
  have hz_sm := fun N => freeWave_smooth_bounds hβ0 hT0 sample z hz N
  have hz_cont : ∀ N, ContinuousOn (Function.uncurry (z N)) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ) :=
    fun N => (hz_prop N).2.1.continuous.continuousOn
  have hz_per : ∀ N, ∀ t ∈ Set.Icc (-1 : ℝ) 1, Function.Periodic (z N t) 1 :=
    fun N t _ => (hz_prop N).2.2.1 t
  have hv_prop := fun N => solV_properties hβ0 hβ1 hMz hT0 hT1 hb1 hb2 (hz_cont N) (hz_per N) (hz_H N)
  have hv_pde := fun N => solV_joint_smooth_and_pde hβ0 hβ1 hMz hT0 hT1 hb1 hb2
    (hz_cont N) (hz_per N) (hz_H N) (hz_sm N).1 (hz_sm N).2
  refine ⟨T, hT_pos, u, ?_, ?_⟩
  · -- Part A: `SolvesTruncations sample α β (Set.Icc 0 T) u`
    intro N _
    have hI_sub_half : Set.Icc (0 : ℝ) T ⊆ Set.Icc (-(T₀ / 2)) (T₀ / 2) := fun t ht =>
      ⟨by linarith [ht.1, hT0], by linarith [ht.2, hT_eq]⟩
    have hI_sub_open : Set.Icc (0 : ℝ) T ⊆ Set.Ioo (-T₀) T₀ := fun t ht =>
      ⟨by linarith [ht.1, hT0], by linarith [ht.2, hT0, hT_eq]⟩
    have hI_sub_T0 : Set.Icc (0 : ℝ) T ⊆ Set.Icc (-T₀) T₀ := fun t ht =>
      ⟨by linarith [ht.1, hT0], by linarith [ht.2, hT0, hT_eq]⟩
    -- Linearity of spatialFourier on continuous functions
    have hsf_add : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g → ∀ n : ℤ,
        OMA.S_arxiv_2604_05938.spatialFourier (fun x => f x + g x) n =
          OMA.S_arxiv_2604_05938.spatialFourier f n + OMA.S_arxiv_2604_05938.spatialFourier g n := by
      intro f g hf hg n
      rw [spatialFourier_eq_expMode, spatialFourier_eq_expMode, spatialFourier_eq_expMode]
      have hi1 : IntervalIntegrable (fun x => (f x : ℂ) * expMode (-n) x) volume 0 1 :=
        ((Complex.continuous_ofReal.comp hf).mul (continuous_expMode (-n))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => (g x : ℂ) * expMode (-n) x) volume 0 1 :=
        ((Complex.continuous_ofReal.comp hg).mul (continuous_expMode (-n))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun x _ => by push_cast; ring
    have hcd_u : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : ℝ, ContDiffAt ℝ ∞ (Function.uncurry (u N)) (t, x) := by
      intro t ht x
      have hfun : Function.uncurry (u N) = fun q => Function.uncurry (z N) q + Function.uncurry (v N) q := rfl
      rw [hfun]
      exact (hz_prop N).2.1.contDiffAt.add ((hv_pde N).1 t (hI_sub_half ht) x)
    have hcd_t_z : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ContDiffAt ℝ 2 (fun τ => z N τ x) t := fun t _ x =>
      (((hz_prop N).2.1.comp (contDiff_id.prodMk contDiff_const)).of_le (natCast_le_infty 2)).contDiffAt
    have hcd_t_v : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ContDiffAt ℝ 2 (fun τ => v N τ x) t := fun t ht x => by
      have h1 : ContDiffAt ℝ ∞ (Function.uncurry (v N) ∘ fun τ : ℝ => (τ, x)) t :=
        ((hv_pde N).1 t (hI_sub_half ht) x).comp t (contDiffAt_id.prodMk contDiffAt_const)
      exact h1.of_le (natCast_le_infty 2)
    refine ⟨hcd_u, ?_, ?_, ?_, ?_⟩
    · intro t ht x
      dsimp only [u, v]
      rw [(hz_prop N).2.2.1 t x, (hv_prop N).2.1 t (hI_sub_T0 ht) x]
    · intro t ht n
      have hiter2_add : (fun x => iteratedDeriv 2 (fun τ => u N τ x) t) =
          fun x => iteratedDeriv 2 (fun τ => z N τ x) t + iteratedDeriv 2 (fun τ => v N τ x) t := by
        ext x
        exact iteratedDeriv_fun_add (hcd_t_z t ht x) (hcd_t_v t ht x)
      have hcont_z2 : Continuous (fun x => iteratedDeriv 2 (fun τ => z N τ x) t) :=
        ((hz_sm N).2 2 0).2.1 t (hI_sub_open ht) |>.continuous
      have hcont_v2 : Continuous (fun x => iteratedDeriv 2 (fun τ => v N τ x) t) :=
        (hv_pde N).2.2.2.2.2.2 t (hI_sub_open ht)
      have hcont_zt : Continuous (z N t) := ((hz_prop N).2.1.continuous).comp (continuous_const.prodMk continuous_id)
      have hcont_vt : Continuous (v N t) :=
        show Continuous (Function.uncurry (v N) ∘ fun x : ℝ => (t, x)) from
          (hv_prop N).1.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hI_sub_T0 ht, trivial⟩
      rw [hiter2_add, hsf_add _ _ hcont_z2 hcont_v2 n, hsf_add _ _ hcont_zt hcont_vt n]
      have hz_eq := (hz_prop N).2.2.2.2.2.1 t n
      have hv_eq := (hv_pde N).2.2.1 t (hI_sub_open ht) n
      linear_combination hz_eq + hv_eq
    · intro n
      have hcont_z0 : Continuous (z N 0) := ((hz_prop N).2.1.continuous).comp (continuous_const.prodMk continuous_id)
      have hcont_v0 : Continuous (v N 0) :=
        show Continuous (Function.uncurry (v N) ∘ fun x : ℝ => (0, x)) from
          (hv_prop N).1.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨⟨by linarith, hT0.le⟩, trivial⟩
      rw [hsf_add _ _ hcont_z0 hcont_v0 n, (hz_prop N).2.2.2.2.2.2.1 n, (hv_pde N).2.2.2.1 n, add_zero]
    · intro n
      have hvel_add : OMA.S_arxiv_2604_05938.waveVelocity (u N) 0 =
          fun x => OMA.S_arxiv_2604_05938.waveVelocity (z N) 0 x + OMA.S_arxiv_2604_05938.waveVelocity (v N) 0 x := by
        ext x
        have h1 : DifferentiableAt ℝ (fun τ => z N τ x) 0 :=
          (hcd_t_z 0 ⟨le_rfl, hT_pos.le⟩ x).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (fun τ => v N τ x) 0 :=
          (hcd_t_v 0 ⟨le_rfl, hT_pos.le⟩ x).differentiableAt (by simp)
        exact deriv_fun_add h1 h2
      have hcont_zv : Continuous (OMA.S_arxiv_2604_05938.waveVelocity (z N) 0) :=
        (((hz_sm N).2 1 0).2.1 0 ⟨by linarith, hT0⟩).continuous.congr fun x => by
          simp [OMA.S_arxiv_2604_05938.waveVelocity, iteratedDeriv_one]
      have hcont_vv : Continuous (OMA.S_arxiv_2604_05938.waveVelocity (v N) 0) :=
        (hv_pde N).2.2.2.2.2.1 0 ⟨by linarith, hT0⟩
      rw [hvel_add, hsf_add _ _ hcont_zv hcont_vv n, (hz_prop N).2.2.2.2.2.2.2 n, (hv_pde N).2.2.2.2.1 n, add_zero]
  · -- Part B: `SobolevCauchyOn s β (Set.Icc 0 T) u`
    intro ε hε
    obtain ⟨Cemb, hCemb_pos, hCemb⟩ := holder_sobolev_bound hs0 hγ_gt_s hγ1
    -- Step 1: Free wave tail bound from `hdata`
    let aData : ℤ → ℝ := fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - α)) *
      (‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ ^ 2 +
        ‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ ^ 2)
    have haData_nn : ∀ n : ℤ, 0 ≤ aData n := fun n =>
      mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by positivity)
    have htail_fin : ∃ S : Finset ℤ, ∀ F' : Finset ℤ, Disjoint F' S → F'.sum aData ≤ ε / 40 := by
      have hhs := Metric.tendsto_nhds.mp hdata.hasSum (ε / 40) (by positivity)
      obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp hhs
      refine ⟨S, fun F' hdisj => ?_⟩
      have h1 := hS S le_rfl
      rw [Real.dist_eq] at h1
      have h2 : (∑' n, aData n) - S.sum aData < ε / 40 := by linarith [(abs_lt.mp h1).1]
      have h3 : (S ∪ F').sum aData ≤ ∑' n, aData n :=
        hdata.sum_le_tsum (S ∪ F') fun n _ => haData_nn n
      rw [Finset.sum_union hdisj.symm] at h3
      linarith
    obtain ⟨S_tail, hS_tail⟩ := htail_fin
    let N₁ : ℕ := max 1 (S_tail.sup (fun n => n.natAbs) + 1)
    -- Step 2: Nonlinear Hölder Cauchy threshold from `hfree`
    let K_nl : ℝ := 24 * (Mz + 1) ^ 2
    have hK_nl_pos : 0 < K_nl := by positivity
    let δ : ℝ := min (Real.sqrt (ε / (16 * Cemb))) (Real.sqrt (ε / (16 * Cemb)) / K_nl)
    have hδ_pos : 0 < δ := by
      refine lt_min (Real.sqrt_pos.mpr (by positivity)) (div_pos (Real.sqrt_pos.mpr (by positivity)) hK_nl_pos)
    obtain ⟨N₂, hN₂⟩ := hfree 1 δ zero_lt_one hδ_pos
    refine ⟨max N₁ N₂, fun M hM K hK t ht F => ?_⟩
    have hM1 : N₁ ≤ M := (le_max_left _ _).trans hM
    have hK1 : N₁ ≤ K := (le_max_left _ _).trans hK
    have hM2 : N₂ ≤ M := (le_max_right _ _).trans hM
    have hK2 : N₂ ≤ K := (le_max_right _ _).trans hK
    have ht_T0 : t ∈ Set.Icc (-T₀) T₀ := ⟨by linarith [ht.1, hT0], by linarith [ht.2, hT0, hT_eq]⟩
    have ht_open : t ∈ Set.Ioo (-T₀) T₀ := ⟨by linarith [ht.1, hT0], by linarith [ht.2, hT0, hT_eq]⟩
    -- Linearity of spatialFourier for u = z + v and waveVelocity u = waveVelocity z + waveVelocity v
    have hsf_add : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g → ∀ n : ℤ,
        OMA.S_arxiv_2604_05938.spatialFourier (fun x => f x + g x) n =
          OMA.S_arxiv_2604_05938.spatialFourier f n + OMA.S_arxiv_2604_05938.spatialFourier g n := by
      intro f g hf hg n
      rw [spatialFourier_eq_expMode, spatialFourier_eq_expMode, spatialFourier_eq_expMode]
      have hi1 : IntervalIntegrable (fun x => (f x : ℂ) * expMode (-n) x) volume 0 1 :=
        ((Complex.continuous_ofReal.comp hf).mul (continuous_expMode (-n))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => (g x : ℂ) * expMode (-n) x) volume 0 1 :=
        ((Complex.continuous_ofReal.comp hg).mul (continuous_expMode (-n))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun x _ => by push_cast; ring
    have hsf_sub : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g → ∀ n : ℤ,
        OMA.S_arxiv_2604_05938.spatialFourier (fun x => f x - g x) n =
          OMA.S_arxiv_2604_05938.spatialFourier f n - OMA.S_arxiv_2604_05938.spatialFourier g n := by
      intro f g hf hg n
      rw [spatialFourier_eq_expMode, spatialFourier_eq_expMode, spatialFourier_eq_expMode]
      have hi1 : IntervalIntegrable (fun x => (f x : ℂ) * expMode (-n) x) volume 0 1 :=
        ((Complex.continuous_ofReal.comp hf).mul (continuous_expMode (-n))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => (g x : ℂ) * expMode (-n) x) volume 0 1 :=
        ((Complex.continuous_ofReal.comp hg).mul (continuous_expMode (-n))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun x _ => by push_cast; ring
    have hcont_z : ∀ L τ, Continuous (z L τ) := fun L τ =>
      ((hz_prop L).2.1.continuous).comp (continuous_const.prodMk continuous_id)
    have hcont_v : ∀ L, ∀ τ ∈ Set.Icc (-T₀) T₀, Continuous (v L τ) := fun L τ hτ =>
      show Continuous (Function.uncurry (v L) ∘ fun x : ℝ => (τ, x)) from
        (hv_prop L).1.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hτ, trivial⟩
    have hvel_u : ∀ L n, OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (u L) t) n =
        OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z L) t) n +
        OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v L) t) n := by
      intro L n
      have hcd_v := fun x => (hv_pde L).1 t ⟨by linarith [ht.1, hT0], by linarith [ht.2, hT_eq]⟩ x
      have hvel_eq : OMA.S_arxiv_2604_05938.waveVelocity (u L) t =
          fun x => OMA.S_arxiv_2604_05938.waveVelocity (z L) t x + OMA.S_arxiv_2604_05938.waveVelocity (v L) t x := by
        ext x
        have h1 : DifferentiableAt ℝ (fun τ => z L τ x) t :=
          ((((hz_prop L).2.1.comp (contDiff_id.prodMk contDiff_const)).of_le (natCast_le_infty 1)).differentiable (by simp)).differentiableAt
        have h2 : DifferentiableAt ℝ (fun τ => v L τ x) t :=
          ((((hcd_v x).comp t (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty 1)).differentiableAt (by simp))
        exact deriv_fun_add h1 h2
      have hcont_zv : Continuous (OMA.S_arxiv_2604_05938.waveVelocity (z L) t) :=
        (((hz_sm L).2 1 0).2.1 t ht_open).continuous.congr fun x => by
          simp [OMA.S_arxiv_2604_05938.waveVelocity, iteratedDeriv_one]
      have hcont_vv : Continuous (OMA.S_arxiv_2604_05938.waveVelocity (v L) t) :=
        (hv_pde L).2.2.2.2.2.1 t ht_open
      rw [hvel_eq, hsf_add _ _ hcont_zv hcont_vv n]
    -- Split `‖(a₁ - a₂) + (b₁ - b₂)‖^2 ≤ 2 ‖a₁ - a₂‖^2 + 2 ‖b₁ - b₂‖^2`
    have hsplit_norm : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
      have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    -- Free wave Sobolev difference bound (displacement + velocity)
    have hZ_sum : F.sum (fun n =>
        OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
          ‖OMA.S_arxiv_2604_05938.spatialFourier (z M t) n - OMA.S_arxiv_2604_05938.spatialFourier (z K t) n‖ ^ 2 +
        OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
          ‖OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z M) t) n -
            OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z K) t) n‖ ^ 2) ≤ ε / 4 := by
      have hterm : ∀ n : ℤ,
          OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
            ‖OMA.S_arxiv_2604_05938.spatialFourier (z M t) n - OMA.S_arxiv_2604_05938.spatialFourier (z K t) n‖ ^ 2 +
          OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
            ‖OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z M) t) n -
              OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z K) t) n‖ ^ 2 ≤
          if n ∈ S_tail then 0 else 10 * aData n := by
        intro n
        rw [(hz_prop M).2.2.2.1 t n, (hz_prop K).2.2.2.1 t n,
          (hz_prop M).2.2.2.2.1 t n, (hz_prop K).2.2.2.2.1 t n]
        by_cases hmem : n ∈ S_tail
        · have hle_M : n.natAbs ≤ M := by
            have : n.natAbs ≤ S_tail.sup (fun k => k.natAbs) := Finset.le_sup (f := fun k => k.natAbs) hmem
            have : S_tail.sup (fun k => k.natAbs) + 1 ≤ N₁ := le_max_right _ _
            omega
          have hle_K : n.natAbs ≤ K := by
            have : n.natAbs ≤ S_tail.sup (fun k => k.natAbs) := Finset.le_sup (f := fun k => k.natAbs) hmem
            have : S_tail.sup (fun k => k.natAbs) + 1 ≤ N₁ := le_max_right _ _
            omega
          have htd0 : OMA.S_arxiv_2604_05938.truncatedData sample 0 α M n =
              OMA.S_arxiv_2604_05938.truncatedData sample 0 α K n := by
            simp [OMA.S_arxiv_2604_05938.truncatedData, hle_M, hle_K]
          have htd1 : OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) M n =
              OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) K n := by
            simp [OMA.S_arxiv_2604_05938.truncatedData, hle_M, hle_K]
          simp [freeMode, freeMode', htd0, htd1, hmem]
        · rw [if_neg hmem]
          by_cases hn0 : n = 0
          · subst hn0
            have hle_M : (0 : ℤ).natAbs ≤ M := by omega
            have hle_K : (0 : ℤ).natAbs ≤ K := by omega
            have htd0 : OMA.S_arxiv_2604_05938.truncatedData sample 0 α M 0 =
                OMA.S_arxiv_2604_05938.truncatedData sample 0 α K 0 := by
              simp [OMA.S_arxiv_2604_05938.truncatedData, hle_M, hle_K]
            have htd1 : OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) M 0 =
                OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) K 0 := by
              simp [OMA.S_arxiv_2604_05938.truncatedData, hle_M, hle_K]
            simp only [freeMode, freeMode', htd0, htd1, sub_self, norm_zero, sq, mul_zero, add_zero]
            exact mul_nonneg (by norm_num) (haData_nn 0)
          · -- For `n ≠ 0`, `|truncatedData M - truncatedData K| ≤ |fourierNoise| / ⟨n⟩^e`
            have hwb_pos : 0 < OMA.S_arxiv_2604_05938.waveBracket n :=
              Real.sqrt_pos.mpr (by positivity)
            have htd_diff : ∀ (i : Fin 2) (e : ℝ),
                ‖OMA.S_arxiv_2604_05938.truncatedData sample i e M n -
                  OMA.S_arxiv_2604_05938.truncatedData sample i e K n‖ ≤
                  ‖OMA.S_arxiv_2604_05938.fourierNoise sample i n‖ /
                    OMA.S_arxiv_2604_05938.waveBracket n ^ e := by
              intro i e
              unfold OMA.S_arxiv_2604_05938.truncatedData
              split_ifs
              · simp [div_nonneg (norm_nonneg _) (Real.rpow_nonneg hwb_pos.le _)]
              · simp only [sub_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos (Real.rpow_pos_of_pos hwb_pos _)]; exact le_rfl
              · simp only [zero_sub, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos (Real.rpow_pos_of_pos hwb_pos _)]; exact le_rfl
              · simp [div_nonneg (norm_nonneg _) (Real.rpow_nonneg hwb_pos.le _)]
            -- Compare `freq β n` and `waveBracket n ^ β` for `n ≠ 0`
            have h2pin_ge1 : (1 : ℝ) ≤ |2 * Real.pi * (n : ℝ)| := by
              have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
                exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn0)
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← natAbs_cast_eq_abs]
              nlinarith [Real.pi_gt_three]
            have hfreq_le_wb : freq β n ≤ OMA.S_arxiv_2604_05938.waveBracket n ^ β := by
              unfold freq OMA.S_arxiv_2604_05938.waveBracket
              refine Real.rpow_le_rpow (abs_nonneg _) ?_ hβ0.le
              rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
              linarith
            have hwb_le_2freq : OMA.S_arxiv_2604_05938.waveBracket n ^ β ≤ 2 * freq β n := by
              have hwb_le : OMA.S_arxiv_2604_05938.waveBracket n ≤ 2 * |2 * Real.pi * (n : ℝ)| := by
                unfold OMA.S_arxiv_2604_05938.waveBracket
                rw [Real.sqrt_le_iff]
                refine ⟨by positivity, ?_⟩
                have hsq_rhs : (2 * |2 * Real.pi * (n : ℝ)|) ^ 2 = 4 * (2 * Real.pi * (n : ℝ)) ^ 2 := by
                  rw [mul_pow, sq_abs]; ring
                rw [hsq_rhs]
                have : (1 : ℝ) ≤ (2 * Real.pi * (n : ℝ)) ^ 2 := by
                  rw [← sq_abs]; exact one_le_pow₀ h2pin_ge1
                linarith
              calc OMA.S_arxiv_2604_05938.waveBracket n ^ β
                  ≤ (2 * |2 * Real.pi * (n : ℝ)|) ^ β :=
                    Real.rpow_le_rpow hwb_pos.le hwb_le hβ0.le
                _ = (2 : ℝ) ^ β * freq β n := Real.mul_rpow (by norm_num) (abs_nonneg _)
                _ ≤ 2 * freq β n := by
                    refine mul_le_mul_of_nonneg_right ?_ (freq_pos hn0).le
                    calc (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                      _ = 2 := Real.rpow_one 2
            have hfreq_pos : 0 < freq β n := freq_pos hn0
            -- Bound displacement mode
            have hdisp_mode : OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
                ‖freeMode sample α β M n t - freeMode sample α β K n t‖ ^ 2 ≤ 8 * aData n := by
              have hdiff_eq : freeMode sample α β M n t - freeMode sample α β K n t =
                  (OMA.S_arxiv_2604_05938.truncatedData sample 0 α M n -
                    OMA.S_arxiv_2604_05938.truncatedData sample 0 α K n) * (Real.cos (t * freq β n) : ℂ) +
                  (OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) M n -
                    OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) K n) * ((sinMult β t n : ℝ) : ℂ) := by
                simp [freeMode]; ring
              rw [hdiff_eq]
              have h1 := hsplit_norm
                ((OMA.S_arxiv_2604_05938.truncatedData sample 0 α M n -
                  OMA.S_arxiv_2604_05938.truncatedData sample 0 α K n) * (Real.cos (t * freq β n) : ℂ))
                ((OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) M n -
                  OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) K n) * ((sinMult β t n : ℝ) : ℂ))
              have ht1 : ‖(OMA.S_arxiv_2604_05938.truncatedData sample 0 α M n -
                    OMA.S_arxiv_2604_05938.truncatedData sample 0 α K n) * (Real.cos (t * freq β n) : ℂ)‖ ≤
                  ‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ / OMA.S_arxiv_2604_05938.waveBracket n ^ α := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                calc _ ≤ (‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ /
                          OMA.S_arxiv_2604_05938.waveBracket n ^ α) * 1 :=
                        mul_le_mul (htd_diff 0 α) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
                  _ = _ := mul_one _
              have hsm_le : |sinMult β t n| ≤ 1 / freq β n := by
                simp only [sinMult, if_neg hn0, abs_div, abs_of_pos hfreq_pos]
                exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hfreq_pos.le
              have ht2 : ‖(OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) M n -
                    OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) K n) * ((sinMult β t n : ℝ) : ℂ)‖ ≤
                  2 * (‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ / OMA.S_arxiv_2604_05938.waveBracket n ^ α) := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have hdiv : OMA.S_arxiv_2604_05938.waveBracket n ^ α =
                    OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β) * OMA.S_arxiv_2604_05938.waveBracket n ^ β := by
                  rw [← Real.rpow_add hwb_pos]; congr 1; ring
                calc _ ≤ (‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ /
                          OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β)) * (1 / freq β n) :=
                        mul_le_mul (htd_diff 1 (α - β)) hsm_le (abs_nonneg _) (by positivity)
                  _ ≤ (‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ /
                          OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β)) *
                        (2 / OMA.S_arxiv_2604_05938.waveBracket n ^ β) := by
                        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                        rw [div_le_div_iff₀ hfreq_pos (Real.rpow_pos_of_pos hwb_pos _)]
                        linarith [hwb_le_2freq]
                  _ = 2 * (‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ /
                        OMA.S_arxiv_2604_05938.waveBracket n ^ α) := by
                        rw [hdiv]; ring
              have hsq1 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
              have hsq2 := pow_le_pow_left₀ (norm_nonneg _) ht2 2
              have hrpow_id : OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) /
                  (OMA.S_arxiv_2604_05938.waveBracket n ^ α) ^ 2 =
                  OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - α)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hwb_pos.le, ← Real.rpow_sub hwb_pos]
                congr 1; push_cast; ring
              have hwb_s_nn : 0 ≤ OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) :=
                Real.rpow_nonneg hwb_pos.le _
              calc OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) * _
                  ≤ OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
                      (2 * (‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ /
                          OMA.S_arxiv_2604_05938.waveBracket n ^ α) ^ 2 +
                       2 * (2 * (‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ /
                          OMA.S_arxiv_2604_05938.waveBracket n ^ α)) ^ 2) :=
                    mul_le_mul_of_nonneg_left (h1.trans (add_le_add
                      (mul_le_mul_of_nonneg_left hsq1 (by norm_num))
                      (mul_le_mul_of_nonneg_left hsq2 (by norm_num)))) hwb_s_nn
                _ = (OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) /
                      (OMA.S_arxiv_2604_05938.waveBracket n ^ α) ^ 2) *
                    (2 * ‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ ^ 2 +
                     8 * ‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ ^ 2) := by ring
                _ = OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - α)) *
                    (2 * ‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ ^ 2 +
                     8 * ‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ ^ 2) := by rw [hrpow_id]
                _ ≤ 8 * aData n := by
                    simp only [aData]
                    have hnn := Real.rpow_nonneg hwb_pos.le (2 * (s - α))
                    nlinarith [sq_nonneg ‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖,
                      sq_nonneg ‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖]
            -- Wait: let's adjust the total coefficient to 10 (8 for disp + 2 for vel) ≤ 10 * aData n!
            -- Even better: `hwb_le_2freq` actually gives `2^{β} ≤ √2`, so `2 * (√2)^2 = 4`, so `4 + 2 = 6 ≤ 8`!
            -- Let's check velocity mode:
            have hvel_mode : OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
                ‖freeMode' sample α β M n t - freeMode' sample α β K n t‖ ^ 2 ≤ 2 * aData n := by
              have hdiff_eq : freeMode' sample α β M n t - freeMode' sample α β K n t =
                  -((freq β n : ℝ) : ℂ) * (OMA.S_arxiv_2604_05938.truncatedData sample 0 α M n -
                    OMA.S_arxiv_2604_05938.truncatedData sample 0 α K n) * (Real.sin (t * freq β n) : ℂ) +
                  (OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) M n -
                    OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) K n) * (Real.cos (t * freq β n) : ℂ) := by
                simp [freeMode']; ring
              rw [hdiff_eq]
              have h1 := hsplit_norm
                (-((freq β n : ℝ) : ℂ) * (OMA.S_arxiv_2604_05938.truncatedData sample 0 α M n -
                  OMA.S_arxiv_2604_05938.truncatedData sample 0 α K n) * (Real.sin (t * freq β n) : ℂ))
                ((OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) M n -
                  OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) K n) * (Real.cos (t * freq β n) : ℂ))
              have ht1 : ‖-((freq β n : ℝ) : ℂ) * (OMA.S_arxiv_2604_05938.truncatedData sample 0 α M n -
                    OMA.S_arxiv_2604_05938.truncatedData sample 0 α K n) * (Real.sin (t * freq β n) : ℂ)‖ ≤
                  ‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ / OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β) := by
                rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos hfreq_pos]
                have hdiv : OMA.S_arxiv_2604_05938.waveBracket n ^ α =
                    OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β) * OMA.S_arxiv_2604_05938.waveBracket n ^ β := by
                  rw [← Real.rpow_add hwb_pos]; congr 1; ring
                calc freq β n * ‖OMA.S_arxiv_2604_05938.truncatedData sample 0 α M n -
                        OMA.S_arxiv_2604_05938.truncatedData sample 0 α K n‖ * |Real.sin (t * freq β n)|
                    ≤ OMA.S_arxiv_2604_05938.waveBracket n ^ β *
                        (‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ /
                          OMA.S_arxiv_2604_05938.waveBracket n ^ α) * 1 :=
                      mul_le_mul (mul_le_mul hfreq_le_wb (htd_diff 0 α) (norm_nonneg _) (by positivity))
                        (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
                  _ = ‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ /
                        OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β) := by
                      have hne : OMA.S_arxiv_2604_05938.waveBracket n ^ β ≠ 0 :=
                        (Real.rpow_pos_of_pos hwb_pos _).ne'
                      rw [hdiv, mul_one]; field_simp [hne]
              have ht2 : ‖(OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) M n -
                    OMA.S_arxiv_2604_05938.truncatedData sample 1 (α - β) K n) * (Real.cos (t * freq β n) : ℂ)‖ ≤
                  ‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ / OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β) := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                calc _ ≤ (‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ /
                          OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β)) * 1 :=
                        mul_le_mul (htd_diff 1 (α - β)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
                  _ = _ := mul_one _
              have hsq1 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
              have hsq2 := pow_le_pow_left₀ (norm_nonneg _) ht2 2
              have hrpow_id : OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) /
                  (OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β)) ^ 2 =
                  OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - α)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hwb_pos.le, ← Real.rpow_sub hwb_pos]
                congr 1; push_cast; ring
              have hwb_sb_nn : 0 ≤ OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) :=
                Real.rpow_nonneg hwb_pos.le _
              calc OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) * _
                  ≤ OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
                      (2 * (‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ /
                          OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β)) ^ 2 +
                       2 * (‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ /
                          OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β)) ^ 2) :=
                    mul_le_mul_of_nonneg_left (h1.trans (add_le_add
                      (mul_le_mul_of_nonneg_left hsq1 (by norm_num))
                      (mul_le_mul_of_nonneg_left hsq2 (by norm_num)))) hwb_sb_nn
                _ = (OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) /
                      (OMA.S_arxiv_2604_05938.waveBracket n ^ (α - β)) ^ 2) *
                    (2 * (‖OMA.S_arxiv_2604_05938.fourierNoise sample 0 n‖ ^ 2 +
                          ‖OMA.S_arxiv_2604_05938.fourierNoise sample 1 n‖ ^ 2)) := by ring
                _ = 2 * aData n := by rw [hrpow_id]; simp only [aData]; ring
            linarith [hdisp_mode, hvel_mode]
      calc F.sum _ ≤ F.sum (fun n => if n ∈ S_tail then 0 else 10 * aData n) :=
            Finset.sum_le_sum fun n _ => hterm n
        _ = (F \ S_tail).sum (fun n => 10 * aData n) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext n; simp [Finset.mem_filter, Finset.mem_sdiff]
        _ = 10 * (F \ S_tail).sum aData := by rw [← Finset.mul_sum]
        _ ≤ 10 * (ε / 40) := mul_le_mul_of_nonneg_left (hS_tail (F \ S_tail) Finset.sdiff_disjoint) (by norm_num)
        _ = ε / 4 := by ring
    -- Nonlinear difference bounds for `v M - v K` and `waveVelocity (v M) - waveVelocity (v K)`
    have hz_diff_H : ∀ τ ∈ Set.Icc (-T₀) T₀, IsHolderBound γ δ (fun x => z M τ x - z K τ x) :=
      fun τ hτ => ⟨fun x => (hN₂ M hM2 K hK2 τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x 0).1,
        fun x y => (hN₂ M hM2 K hK2 τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ x y).2⟩
    have hv_diff_H : ∀ τ ∈ Set.Icc (-T₀) T₀, IsHolderBound γ δ (fun x => v M τ x - v K τ x) :=
      solV_diff_holder hβ0 hβ1 hMz hT0 hT1 hδ_pos.le hb1 hb2
        (hz_cont M) (hz_cont K) (hz_per M) (hz_per K) (hz_H M) (hz_H K) hz_diff_H
    have hV_disp : F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
        ‖OMA.S_arxiv_2604_05938.spatialFourier (v M t) n - OMA.S_arxiv_2604_05938.spatialFourier (v K t) n‖ ^ 2) ≤
        ε / 16 := by
      have hcongr : ∀ n ∈ F, OMA.S_arxiv_2604_05938.spatialFourier (v M t) n -
          OMA.S_arxiv_2604_05938.spatialFourier (v K t) n =
          OMA.S_arxiv_2604_05938.spatialFourier (fun x => v M t x - v K t x) n := fun n _ =>
        (hsf_sub (v M t) (v K t) (hcont_v M t ht_T0) (hcont_v K t ht_T0) n).symm
      rw [Finset.sum_congr rfl fun n hn => by rw [hcongr n hn]]
      have hper_d : Function.Periodic (fun x => v M t x - v K t x) 1 := fun x => by
        dsimp only [v]; rw [(hv_prop M).2.1 t ht_T0 x, (hv_prop K).2.1 t ht_T0 x]
      have hemb := hCemb hδ_pos.le ((hcont_v M t ht_T0).sub (hcont_v K t ht_T0)) hper_d (hv_diff_H t ht_T0) F
      have hδ2 : Cemb * δ ^ 2 ≤ ε / 16 := by
        have h1 : δ ≤ Real.sqrt (ε / (16 * Cemb)) := min_le_left _ _
        have h2 : δ ^ 2 ≤ ε / (16 * Cemb) := by
          calc δ ^ 2 ≤ (Real.sqrt (ε / (16 * Cemb))) ^ 2 := pow_le_pow_left₀ hδ_pos.le h1 2
            _ = ε / (16 * Cemb) := Real.sq_sqrt (by positivity)
        calc Cemb * δ ^ 2 ≤ Cemb * (ε / (16 * Cemb)) := mul_le_mul_of_nonneg_left h2 hCemb_pos.le
          _ = ε / 16 := by field_simp [hCemb_pos.ne']
      exact hemb.trans hδ2
    have hV_vel : F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
        ‖OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v M) t) n -
          OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v K) t) n‖ ^ 2) ≤
        ε / 16 := by
      let ΔH : ℝ → ℝ → ℝ := fun τ x => (z M τ x + v M τ x) ^ 3 - (z K τ x + v K τ x) ^ 3
      have hΔH_cont : ContinuousOn (Function.uncurry ΔH) (Set.Icc (-T₀) T₀ ×ˢ Set.univ) := by
        have hsub : Set.Icc (-T₀) T₀ ⊆ Set.Icc (-1 : ℝ) 1 := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have h1 := ((hz_cont M).mono (Set.prod_mono hsub Set.Subset.rfl)).add (hv_prop M).1 |>.pow 3
        have h2 := ((hz_cont K).mono (Set.prod_mono hsub Set.Subset.rfl)).add (hv_prop K).1 |>.pow 3
        exact h1.sub h2
      have hhatΔ_cont : ∀ n : ℤ, ContinuousOn (fun τ => OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n)
          (Set.Icc (-T₀) T₀) := by
        intro n
        rw [continuousOn_iff_continuous_domRestrict]
        let g : (Set.Icc (-T₀) T₀) → ℝ → ℂ := fun τ x => (ΔH τ.1 x : ℂ) * expMode (-n) x
        have hg : Continuous (Function.uncurry g) :=
          (Complex.continuous_ofReal.comp
            (hΔH_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
              fun p => ⟨p.1.2, trivial⟩)).mul ((continuous_expMode (-n)).comp continuous_snd)
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 1).congr
          fun τ => (spatialFourier_eq_expMode (ΔH τ.1) n).symm
      have hmode_vel : ∀ n : ℤ,
          ‖OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v M) t) n -
            OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v K) t) n‖ ^ 2 ≤
            ∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2 := by
        intro n
        rw [(hv_pde M).2.1 t ht_open n, (hv_pde K).2.1 t ht_open n]
        have hsub_Icc : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (-T₀) T₀ := by
          rw [Set.uIcc_of_le ht.1]; exact fun τ hτ => ⟨by linarith [hτ.1, hT0], by linarith [hτ.2, ht.2, hT0, hT_eq]⟩
        have hcont_H : ∀ L, ContinuousOn (fun τ => OMA.S_arxiv_2604_05938.spatialFourier
            (fun x => (z L τ x + v L τ x) ^ 3) n) (Set.Icc (-T₀) T₀) := by
          intro L
          have hsub : Set.Icc (-T₀) T₀ ⊆ Set.Icc (-1 : ℝ) 1 := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          have hFc := (((hz_cont L).mono (Set.prod_mono hsub Set.Subset.rfl)).add (hv_prop L).1).pow 3
          rw [continuousOn_iff_continuous_domRestrict]
          let g : (Set.Icc (-T₀) T₀) → ℝ → ℂ := fun τ x => (((z L τ.1 x + v L τ.1 x) ^ 3 : ℝ) : ℂ) * expMode (-n) x
          have hg : Continuous (Function.uncurry g) :=
            (Complex.continuous_ofReal.comp
              (hFc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
                fun p => ⟨p.1.2, trivial⟩)).mul ((continuous_expMode (-n)).comp continuous_snd)
          exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg 0 1).congr
            fun τ => (spatialFourier_eq_expMode _ n).symm
        have hcos_c : Continuous (fun τ : ℝ => ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_cos.comp ((continuous_const.sub continuous_id).mul continuous_const))
        have hiM : IntervalIntegrable (fun τ => ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) *
            OMA.S_arxiv_2604_05938.spatialFourier (fun x => (z M τ x + v M τ x) ^ 3) n) volume 0 t :=
          ((hcos_c.continuousOn.mul (hcont_H M)).mono hsub_Icc).intervalIntegrable
        have hiK : IntervalIntegrable (fun τ => ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) *
            OMA.S_arxiv_2604_05938.spatialFourier (fun x => (z K τ x + v K τ x) ^ 3) n) volume 0 t :=
          ((hcos_c.continuousOn.mul (hcont_H K)).mono hsub_Icc).intervalIntegrable
        have hdiff_int : -(∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) *
              OMA.S_arxiv_2604_05938.spatialFourier (fun x => (z M τ x + v M τ x) ^ 3) n) -
            -(∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) *
              OMA.S_arxiv_2604_05938.spatialFourier (fun x => (z K τ x + v K τ x) ^ 3) n) =
            -(∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) *
              OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n) := by
          rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub, ← intervalIntegral.integral_sub hiM hiK]
          congr 1
          refine intervalIntegral.integral_congr fun τ hτ => ?_
          have hτm := hsub_Icc hτ
          have hcM : Continuous (fun x => (z M τ x + v M τ x) ^ 3) := ((hcont_z M τ).add (hcont_v M τ hτm)).pow 3
          have hcK : Continuous (fun x => (z K τ x + v K τ x) ^ 3) := ((hcont_z K τ).add (hcont_v K τ hτm)).pow 3
          rw [← mul_sub, ← hsf_sub _ _ hcM hcK n]
        rw [hdiff_int, norm_neg]
        have hnorm_le : ‖∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) *
              OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ≤
            ∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ := by
          refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
            (intervalIntegral.integral_mono_on ht.1
              (((hcos_c.continuousOn.mul (hhatΔ_cont n)).norm).mono hsub_Icc).intervalIntegrable
              (((hhatΔ_cont n).norm).mono hsub_Icc).intervalIntegrable fun τ _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |Real.cos ((t - τ) * freq β n)| * ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖
              ≤ 1 * ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ :=
                mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
            _ = _ := one_mul _
        have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt ht.1
          (f := fun _ => (1 : ℝ)) (g := fun τ => ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖)
          continuousOn_const ((hhatΔ_cont n).norm.mono hsub_Icc)
        simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hcs
        have hcs_sq : (∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖) ^ 2 ≤
            t * ∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2 := by
          have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2 :=
            intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
          have h1 := pow_le_pow_left₀ (intervalIntegral.integral_nonneg ht.1 fun _ _ => norm_nonneg _) hcs 2
          rwa [mul_pow, Real.sq_sqrt ht.1, Real.sq_sqrt hint_nn] at h1
        have ht_le1 : t ≤ 1 := by linarith [ht.2, hT1, hT0, hT_eq]
        have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2 :=
          intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
        calc ‖∫ τ in (0 : ℝ)..t, ((Real.cos ((t - τ) * freq β n) : ℝ) : ℂ) *
                OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2
            ≤ (∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          _ ≤ t * ∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2 := hcs_sq
          _ ≤ 1 * ∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2 :=
              mul_le_mul_of_nonneg_right ht_le1 hint_nn
          _ = ∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2 := one_mul _
      have hwb_mono : ∀ n : ℤ,
          OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) ≤
            OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) := fun n =>
        Real.rpow_le_rpow_of_exponent_le
          (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (2 * Real.pi * (n : ℝ))])) (by linarith)
      have hΔH_H : ∀ τ ∈ Set.Icc (-T₀) T₀, IsHolderBound γ (K_nl * δ) (ΔH τ) := by
        intro τ hτ
        have hτ1 : τ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1, hT1], by linarith [hτ.2, hT1]⟩
        have ha := (hz_H M τ hτ1).add ((hv_prop M).2.2.1 τ hτ)
        have hb := (hz_H K τ hτ1).add ((hv_prop K).2.2.1 τ hτ)
        have hab : IsHolderBound γ (2 * δ) (fun x => (z M τ x + v M τ x) - (z K τ x + v K τ x)) := by
          have heq : (fun x => (z M τ x + v M τ x) - (z K τ x + v K τ x)) =
              fun x => (z M τ x - z K τ x) + (v M τ x - v K τ x) := by ext x; ring
          rw [heq]
          have := (hz_diff_H τ hτ).add (hv_diff_H τ hτ)
          rwa [show δ + δ = 2 * δ by ring] at this
        have hc := IsHolderBound.cube_sub (by linarith) (by positivity) ha hb hab
        have hconst : 12 * (Mz + 1) ^ 2 * (2 * δ) = K_nl * δ := by simp only [K_nl]; ring
        rwa [hconst] at hc
      have hsub_Icc : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (-T₀) T₀ := by
        rw [Set.uIcc_of_le ht.1]; exact fun τ hτ => ⟨by linarith [hτ.1, hT0], by linarith [hτ.2, ht.2, hT0, hT_eq]⟩
      have hKδ2 : Cemb * (K_nl * δ) ^ 2 ≤ ε / 16 := by
        have h1 : K_nl * δ ≤ Real.sqrt (ε / (16 * Cemb)) := by
          have hle := min_le_right (Real.sqrt (ε / (16 * Cemb))) (Real.sqrt (ε / (16 * Cemb)) / K_nl)
          exact (mul_le_mul_of_nonneg_left hle hK_nl_pos.le).trans_eq (mul_div_cancel₀ _ hK_nl_pos.ne')
        have h2 : (K_nl * δ) ^ 2 ≤ ε / (16 * Cemb) := by
          calc (K_nl * δ) ^ 2 ≤ (Real.sqrt (ε / (16 * Cemb))) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = ε / (16 * Cemb) := Real.sq_sqrt (by positivity)
        calc Cemb * (K_nl * δ) ^ 2 ≤ Cemb * (ε / (16 * Cemb)) := mul_le_mul_of_nonneg_left h2 hCemb_pos.le
          _ = ε / 16 := by field_simp [hCemb_pos.ne']
      calc F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v M) t) n -
                OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v K) t) n‖ ^ 2)
          ≤ F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
              ∫ τ in (0 : ℝ)..t, ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2) :=
            Finset.sum_le_sum fun n _ =>
              mul_le_mul (hwb_mono n) (hmode_vel n) (sq_nonneg _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        _ = F.sum (fun n => ∫ τ in (0 : ℝ)..t, OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2) := by
            refine Finset.sum_congr rfl fun n _ => (intervalIntegral.integral_const_mul _ _).symm
        _ = ∫ τ in (0 : ℝ)..t, F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (ΔH τ) n‖ ^ 2) :=
            (intervalIntegral.integral_finsetSum fun n _ =>
              ((continuousOn_const.mul ((hhatΔ_cont n).norm.pow 2)).mono hsub_Icc).intervalIntegrable).symm
        _ ≤ ∫ _ in (0 : ℝ)..t, (Cemb * (K_nl * δ) ^ 2) := by
            refine intervalIntegral.integral_mono_on ht.1
              ((continuousOn_finset_sum F fun n _ => continuousOn_const.mul ((hhatΔ_cont n).norm.pow 2)).mono
                hsub_Icc).intervalIntegrable intervalIntegrable_const fun τ hτ => ?_
            have hτm : τ ∈ Set.Icc (-T₀) T₀ := ⟨by linarith [hτ.1, hT0], by linarith [hτ.2, ht.2, hT0, hT_eq]⟩
            have hper_Δ : Function.Periodic (ΔH τ) 1 := fun x => by
              dsimp only [ΔH, v]
              rw [(hz_prop M).2.2.1 τ x, (hv_prop M).2.1 τ hτm x,
                (hz_prop K).2.2.1 τ x, (hv_prop K).2.1 τ hτm x]
            exact hCemb (by positivity)
              ((((hcont_z M τ).add (hcont_v M τ hτm)).pow 3).sub (((hcont_z K τ).add (hcont_v K τ hτm)).pow 3))
              hper_Δ (hΔH_H τ hτm) F
        _ = t * (Cemb * (K_nl * δ) ^ 2) := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ 1 * (Cemb * (K_nl * δ) ^ 2) := mul_le_mul_of_nonneg_right (by linarith [ht.2, hT1, hT0, hT_eq]) (by positivity)
        _ ≤ ε / 16 := by linarith
    -- Combine free + nonlinear sums
    calc F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
            ‖OMA.S_arxiv_2604_05938.spatialFourier (u M t) n - OMA.S_arxiv_2604_05938.spatialFourier (u K t) n‖ ^ 2 +
          OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
            ‖OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (u M) t) n -
              OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (u K) t) n‖ ^ 2)
        ≤ F.sum (fun n =>
            2 * (OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (z M t) n - OMA.S_arxiv_2604_05938.spatialFourier (z K t) n‖ ^ 2 +
            OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z M) t) n -
                OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z K) t) n‖ ^ 2) +
            2 * (OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (v M t) n - OMA.S_arxiv_2604_05938.spatialFourier (v K t) n‖ ^ 2) +
            2 * (OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v M) t) n -
                OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v K) t) n‖ ^ 2)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [hsf_add (z M t) (v M t) (hcont_z M t) (hcont_v M t ht_T0) n,
            hsf_add (z K t) (v K t) (hcont_z K t) (hcont_v K t ht_T0) n,
            hvel_u M n, hvel_u K n]
          have hre1 : OMA.S_arxiv_2604_05938.spatialFourier (z M t) n + OMA.S_arxiv_2604_05938.spatialFourier (v M t) n -
              (OMA.S_arxiv_2604_05938.spatialFourier (z K t) n + OMA.S_arxiv_2604_05938.spatialFourier (v K t) n) =
              (OMA.S_arxiv_2604_05938.spatialFourier (z M t) n - OMA.S_arxiv_2604_05938.spatialFourier (z K t) n) +
              (OMA.S_arxiv_2604_05938.spatialFourier (v M t) n - OMA.S_arxiv_2604_05938.spatialFourier (v K t) n) := by ring
          have hre2 : OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z M) t) n +
              OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v M) t) n -
              (OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z K) t) n +
                OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v K) t) n) =
              (OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z M) t) n -
                OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z K) t) n) +
              (OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v M) t) n -
                OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v K) t) n) := by ring
          rw [hre1, hre2]
          have hwb_nn : 0 ≤ OMA.S_arxiv_2604_05938.waveBracket n := Real.sqrt_nonneg _
          have hs1 := mul_le_mul_of_nonneg_left
            (hsplit_norm (OMA.S_arxiv_2604_05938.spatialFourier (z M t) n - OMA.S_arxiv_2604_05938.spatialFourier (z K t) n)
              (OMA.S_arxiv_2604_05938.spatialFourier (v M t) n - OMA.S_arxiv_2604_05938.spatialFourier (v K t) n))
            (Real.rpow_nonneg hwb_nn (2 * s))
          have hs2 := mul_le_mul_of_nonneg_left
            (hsplit_norm (OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z M) t) n -
                OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z K) t) n)
              (OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v M) t) n -
                OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v K) t) n))
            (Real.rpow_nonneg hwb_nn (2 * (s - β)))
          exact (add_le_add hs1 hs2).trans_eq (by ring)
      _ = 2 * F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (z M t) n - OMA.S_arxiv_2604_05938.spatialFourier (z K t) n‖ ^ 2 +
            OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z M) t) n -
                OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (z K) t) n‖ ^ 2) +
          2 * F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * s) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (v M t) n - OMA.S_arxiv_2604_05938.spatialFourier (v K t) n‖ ^ 2) +
          2 * F.sum (fun n => OMA.S_arxiv_2604_05938.waveBracket n ^ (2 * (s - β)) *
              ‖OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v M) t) n -
                OMA.S_arxiv_2604_05938.spatialFourier (OMA.S_arxiv_2604_05938.waveVelocity (v K) t) n‖ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (ε / 4) + 2 * (ε / 16) + 2 * (ε / 16) := by linarith
      _ ≤ ε := by linarith

end

end OMA.P_arxiv_2604_05938_R1_H2

theorem OMA.solution : OMA.R_arxiv_2604_05938_R1.H2 :=
  OMA.P_arxiv_2604_05938_R1_H2.H2_proof

