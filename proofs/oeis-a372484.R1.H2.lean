import OMAReductions.R_oeis_a372484_R1
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187184 by xor2k.

/-!
The geometric sum has a smooth interpolation in the coordinate `x = log₂ (n - 1)`.
Its limiting profile is the periodization of `2^x exp(-2^x)`. The first Fourier
harmonic controls both derivatives of the profile. A uniform error of order `2^(-x)`
in the first derivative yields a bounded location error in the original coordinate.
-/

open Filter Set Function MeasureTheory Complex TopologicalSpace
open scoped Topology FourierTransform ComplexConjugate

noncomputable section

namespace OMA.OeisA372484

private abbrev logTwo : ℝ := Real.log 2

private lemma log_two_pos : 0 < logTwo := Real.log_pos (by norm_num)
private lemma log_two_ne : logTwo ≠ 0 := log_two_pos.ne'

private def scale (x : ℝ) : ℝ := Real.exp (logTwo * x)

private lemma scale_pos (x : ℝ) : 0 < scale x := Real.exp_pos _
private lemma scale_mono : StrictMono scale :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h log_two_pos)

private lemma scale_shift (x : ℝ) (j : ℤ) : scale (x + j) = scale x * (2 : ℝ) ^ j := by
  rw [scale, mul_add, Real.exp_add]
  congr 1
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma scale_shift_nat (x : ℝ) (j : ℕ) : scale (x + j) = scale x * (2 : ℝ) ^ j := by
  simpa only [Int.cast_natCast, zpow_natCast] using scale_shift x (j : ℤ)

private lemma scale_inv (t : ℝ) (ht : 0 < t) : scale (Real.log t / logTwo) = t := by
  rw [scale, show logTwo * (Real.log t / logTwo) = Real.log t by field_simp, Real.exp_log ht]

private lemma scale_deriv (x : ℝ) : HasDerivAt scale (logTwo * scale x) x := by
  have h : HasDerivAt (fun y : ℝ => logTwo * y) logTwo x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul logTwo
  have h' : HasDerivAt scale (scale x * logTwo) x := h.exp
  simpa only [mul_comm (scale x) logTwo] using h'

/-- Exponential moments with weight `a` and rate `b` in the logarithmic coordinate. -/
private def term (a b : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  scale x * a * (scale x * b) ^ r * Real.exp (-(scale x * b))

private def moment {ι : Type*} (a b : ι → ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  ∑' j, term (a j) (b j) r x

private lemma power_exp_le (z : ℝ) (hz : 0 ≤ z) (r : ℕ) :
    z ^ r * Real.exp (-z) ≤ (r.factorial : ℝ) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← div_le_iff₀' (by positivity : 0 < (r.factorial : ℝ))]
  exact Real.pow_div_factorial_le_exp z hz r

private lemma term_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (r : ℕ) (x : ℝ) :
    ‖term a b r x‖ ≤ (r.factorial : ℝ) * (scale x * a) := by
  have hs := scale_pos x
  have hb : 0 ≤ b := ha.trans hab
  rw [term, Real.norm_of_nonneg (by positivity)]
  calc
    _ = (scale x * a) * ((scale x * b) ^ r * Real.exp (-(scale x * b))) := by ring
    _ ≤ _ := by
      rw [mul_comm (r.factorial : ℝ)]
      exact mul_le_mul_of_nonneg_left (power_exp_le _ (by positivity) r) (by positivity)

private lemma term_le_inv (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (r : ℕ) (x : ℝ) :
    ‖term a b r x‖ ≤ ((r + 2).factorial : ℝ) / (scale x * b) := by
  have hs := scale_pos x
  rw [term, Real.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ ≤ (scale x * b) * (scale x * b) ^ r * Real.exp (-(scale x * b)) *
        (scale x * b) := by gcongr
    _ = (scale x * b) ^ (r + 2) * Real.exp (-(scale x * b)) := by rw [pow_add]; ring
    _ ≤ _ := power_exp_le _ (by positivity) _

private lemma term_deriv (a b : ℝ) (r : ℕ) (x : ℝ) :
    HasDerivAt (term a b r)
      (logTwo * (((r : ℝ) + 1) * term a b r x - term a b (r + 1) x)) x := by
  have h := (((scale_deriv x).mul_const a).mul (((scale_deriv x).mul_const b).pow r)).mul
    (((scale_deriv x).mul_const b).neg.exp)
  have h' : HasDerivAt (term a b r)
      ((logTwo * scale x * a * (scale x * b) ^ r +
        scale x * a * ((r : ℝ) * (scale x * b) ^ (r - 1) * (logTwo * scale x * b))) *
        Real.exp (-(scale x * b)) +
        scale x * a * (scale x * b) ^ r * (Real.exp (-(scale x * b)) * -(logTwo * scale x * b))) x := by
    simpa only [term, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply] using! h
  convert h' using 1
  simp only [term, pow_succ]
  cases r with
  | zero => simp; ring
  | succ r =>
    push_cast
    simp only [pow_succ]
    ring

private def locallyBoundedTerms {ι : Type*} (a b : ι → ℝ) : Prop :=
  ∀ (r : ℕ) (l u : ℝ), ∃ U : ι → ℝ, Summable U ∧
    ∀ j x, x ∈ Ioo l u → ‖term (a j) (b j) r x‖ ≤ U j

private lemma summable_term {ι : Type*} {a b : ι → ℝ} (h : locallyBoundedTerms a b)
    (r : ℕ) (x : ℝ) : Summable (fun j => term (a j) (b j) r x) := by
  obtain ⟨U, hU, hle⟩ := h r (x-1) (x+1)
  exact .of_norm_bounded hU (fun j => hle j x ⟨by linarith, by linarith⟩)

private lemma moment_deriv {ι : Type*} {a b : ι → ℝ} (h : locallyBoundedTerms a b)
    (r : ℕ) (x : ℝ) :
    HasDerivAt (moment a b r)
      (logTwo * (((r : ℝ) + 1) * moment a b r x - moment a b (r + 1) x)) x := by
  obtain ⟨U, hU, U_le⟩ := h r (x-1) (x+1)
  obtain ⟨V, hV, V_le⟩ := h (r+1) (x-1) (x+1)
  have hx : x ∈ Ioo (x-1) (x+1) := ⟨by linarith, by linarith⟩
  have hd := hasDerivAt_tsum_of_isPreconnected
    (((hU.mul_left ((r : ℝ) + 1)).add hV).mul_left logTwo)
    isOpen_Ioo (convex_Ioo (x-1) (x+1)).isPreconnected
    (fun j y _ => term_deriv (a j) (b j) r y)
    (fun j y hy => by
      rw [norm_mul, Real.norm_of_nonneg log_two_pos.le]
      gcongr
      exact (norm_sub_le _ _).trans (by
        rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (r : ℝ) + 1)]
        gcongr
        · exact U_le j y hy
        · exact V_le j y hy))
    hx (summable_term h r x) hx
  rw [tsum_mul_left, ((summable_term h r x).mul_left ((r : ℝ) + 1)).tsum_sub
    (summable_term h (r+1) x), tsum_mul_left] at hd
  exact hd

private def dyadic (j : ℤ) : ℝ := (2 : ℝ) ^ j
private def weight (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)
private def rate (j : ℕ) : ℝ := -Real.log (1 - weight j)

private lemma weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity
private lemma weight_le (j : ℕ) : weight j ≤ 1 / 2 := by
  rw [weight, pow_succ]
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma rate_bounds (j : ℕ) : weight j ≤ rate j ∧ rate j ≤ weight j + 2 * weight j ^ 2 := by
  have hy := weight_pos j
  have hy' := weight_le j
  have hq : 0 < 1 - weight j := by linarith
  have h₁ := Real.log_le_sub_one_of_pos hq
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at h₂
  have he : (1 - weight j)⁻¹ - 1 = weight j + weight j ^ 2 / (1 - weight j) := by
    field_simp
    ring
  rw [he] at h₂
  have hh : weight j ^ 2 / (1 - weight j) ≤ 2 * weight j ^ 2 := by
    rw [div_le_iff₀ hq]
    nlinarith [mul_nonneg (sq_nonneg (weight j)) (show 0 ≤ 1 - 2*weight j by linarith)]
  unfold rate
  constructor <;> linarith

private lemma summable_weight : Summable weight := by
  change Summable (fun j : ℕ => (1/2 : ℝ)^(j+1))
  simpa only [pow_succ] using
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_right (1/2)

private lemma weight_rate_bound : locallyBoundedTerms weight rate := by
  intro r l u
  refine ⟨fun j => ((r.factorial : ℝ) * scale u) * weight j,
    summable_weight.mul_left _, ?_⟩
  intro j x hx
  refine (term_le _ _ (weight_pos j).le (rate_bounds j).1 r x).trans ?_
  dsimp only
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (scale_mono.monotone hx.2.le) (weight_pos j).le) (by positivity)

private lemma summable_dyadicMajorant :
    Summable (fun j : ℤ => (1 / 2 : ℝ) ^ j.natAbs) := by
  have h := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  apply Summable.of_nat_of_neg_add_one
  · simpa using h
  · change Summable (fun n : ℕ => (1/2 : ℝ)^(n+1))
    exact summable_weight

private lemma dyadic_bound : locallyBoundedTerms dyadic dyadic := by
  intro r l u
  let C := (r.factorial : ℝ) * scale u + ((r + 2).factorial : ℝ) / scale l
  have hl := scale_pos l
  have hu := scale_pos u
  refine ⟨fun j => C * (1/2 : ℝ)^j.natAbs, summable_dyadicMajorant.mul_left _, ?_⟩
  intro j x hx
  have hs := scale_pos x
  cases j with
  | ofNat n =>
    have hd : dyadic (n : ℤ) = (2 : ℝ) ^ n := by simp [dyadic]
    change ‖term (dyadic (n : ℤ)) (dyadic (n : ℤ)) r x‖ ≤ C * (1/2 : ℝ)^n
    rw [hd]
    refine (term_le_inv _ _ (by positivity) le_rfl (by positivity) r x).trans ?_
    have h₁ : ((r+2).factorial : ℝ) / scale x ≤ ((r+2).factorial : ℝ) / scale l :=
      div_le_div_of_nonneg_left (by positivity) hl (scale_mono.monotone hx.1.le)
    rw [one_div_pow, mul_one_div, ← div_div]
    exact div_le_div_of_nonneg_right (h₁.trans (le_add_of_nonneg_left (by positivity))) (by positivity)
  | negSucc n =>
    have hd : dyadic (Int.negSucc n) = (1/2 : ℝ)^(n+1) := by
      rw [dyadic, Int.negSucc_eq, zpow_neg, ← Int.natCast_succ, zpow_natCast, one_div_pow, one_div]
    change ‖term (dyadic (Int.negSucc n)) (dyadic (Int.negSucc n)) r x‖ ≤ C * (1/2 : ℝ)^(n+1)
    rw [hd]
    refine (term_le _ _ (by positivity) le_rfl r x).trans ?_
    rw [← mul_assoc]
    gcongr
    exact (mul_le_mul_of_nonneg_left (scale_mono.monotone hx.2.le) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))

private def M := moment dyadic dyadic
private def Q := moment weight rate

private lemma M_deriv (r : ℕ) (x : ℝ) :
    HasDerivAt (M r) (logTwo * (((r : ℝ) + 1) * M r x - M (r + 1) x)) x :=
  moment_deriv dyadic_bound r x

private lemma Q_deriv (r : ℕ) (x : ℝ) :
    HasDerivAt (Q r) (logTwo * (((r : ℝ) + 1) * Q r x - Q (r + 1) x)) x :=
  moment_deriv weight_rate_bound r x

/-! ### Fourier coefficients of the periodic profile -/

private abbrev twoPi : ℝ := 2 * Real.pi

private lemma omega_pos : (0 : ℝ) < twoPi := by positivity

private lemma gamma_norm_square (v : ℝ) (hv : 0 < v) :
    ‖Gamma (1 + (v : ℂ) * I)‖ ^ 2 * Real.sinh (Real.pi * v) = Real.pi * v := by
  let z : ℂ := (v : ℂ) * I
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hv.ne') I_ne_zero
  have hc : conj (1 + z) = 1 - z := by simp [z, sub_eq_add_neg]
  have hs : Complex.sin ((Real.pi : ℂ) * z) = (Real.sinh (Real.pi * v) : ℂ) * I := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi * v : ℝ) : ℂ) * I by simp [z, ofReal_mul, mul_assoc],
      sin_mul_I, ← ofReal_sinh]
  have he : Gamma (1 + z) * Gamma (1 - z) =
      z * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by
    rw [add_comm 1 z, Gamma_add_one z hz, mul_assoc, Gamma_mul_Gamma_one_sub]
  have hh := congrArg (fun w : ℂ => ‖w‖) he
  change ‖Gamma (1 + z) * Gamma (1 - z)‖ = ‖z * ((Real.pi : ℂ) / _)‖ at hh
  rw [← hc, Gamma_conj] at hh
  simp only [hs, norm_mul, norm_conj, norm_div, norm_I, mul_one] at hh
  have hz' : ‖z‖ = v := by
    rw [show z = (v : ℂ)*I from rfl, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg hv.le]
  rw [hz', Complex.norm_of_nonneg (Real.sinh_pos_iff.mpr (by positivity)).le,
    Complex.norm_of_nonneg Real.pi_pos.le] at hh
  apply (eq_div_iff (Real.sinh_pos_iff.mpr (by positivity : 0 < Real.pi * v)).ne').mp
  change ‖Gamma (1 + z)‖ ^ 2 = _
  rw [pow_two, hh, ← mul_div_assoc, mul_comm v]

private def frequency (k : ℤ) : ℝ := twoPi / logTwo * k
private def coefficient (k : ℤ) : ℂ := Gamma (1 - (frequency k : ℂ) * I) / (logTwo : ℂ)

private lemma coefficient_neg (k : ℤ) : coefficient (-k) = conj (coefficient k) := by
  unfold coefficient
  rw [map_div₀, ← Gamma_conj]
  have hf : frequency (-k) = -frequency k := by simp [frequency]
  rw [hf]
  simp only [map_sub, map_one, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]

private lemma scaled_gamma_bound (v : ℝ) (hv : 0 < v)
    (hbig : (65536 : ℝ) ≤ Real.exp (Real.pi*v)) (n : ℕ) :
    ‖Gamma (1 + (((n : ℝ) + 1) * v : ℝ) * I)‖ ≤
      ‖Gamma (1 + (v : ℂ) * I)‖ * ((n : ℝ)+1) * (1/256 : ℝ)^n := by
  let w := Real.pi*v
  have hw : 0 < w := by dsimp [w]; positivity
  have hstep (a : ℝ) (ha : 0 ≤ a) : 65536 * Real.sinh a ≤ Real.sinh (a + w) := by
    have e : Real.exp (-w) ≤ Real.exp w := Real.exp_le_exp.mpr (by linarith)
    have h := mul_le_mul_of_nonneg_left e (Real.exp_pos (-a)).le
    calc
      _ ≤ Real.exp w * Real.sinh a := mul_le_mul_of_nonneg_right hbig
        (Real.sinh_nonneg_iff.mpr ha)
      _ ≤ _ := by
        rw [Real.sinh_eq, Real.sinh_eq, Real.exp_add, neg_add, Real.exp_add]
        nlinarith
  have hs : (65536 : ℝ)^n * Real.sinh w ≤ Real.sinh (((n : ℝ)+1)*w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : (((n.succ : ℕ) : ℝ) + 1) * w = ((n : ℝ) + 1) * w + w := by push_cast; ring
      rw [e, pow_succ, mul_comm ((65536 : ℝ)^n), mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hstep _ (by positivity))
  let a := ‖Gamma (1 + (((n : ℝ) + 1) * v : ℝ) * I)‖
  let b := ‖Gamma (1 + (v : ℂ) * I)‖
  have h₀ : b^2 * Real.sinh w = w := gamma_norm_square v hv
  have h₁ : a^2 * Real.sinh (((n : ℝ)+1)*w) = ((n : ℝ)+1) * w := by
    have h := gamma_norm_square (((n : ℝ)+1)*v) (by positivity)
    rw [show ((n : ℝ)+1)*w = Real.pi * (((n : ℝ)+1)*v) by dsimp [w]; ring]
    exact h
  have h₂ : (a * (256 : ℝ)^n)^2 * Real.sinh w ≤
      (b * ((n : ℝ)+1))^2 * Real.sinh w := by
    calc
      _ = a^2 * ((65536 : ℝ)^n * Real.sinh w) := by
        rw [mul_pow, pow_right_comm]
        norm_num
        ring
      _ ≤ a^2 * Real.sinh (((n : ℝ)+1)*w) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = ((n : ℝ)+1) * (b^2 * Real.sinh w) := by rw [h₁, h₀]
      _ ≤ _ := by
        have hn : (1 : ℝ) ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hc : (n : ℝ)+1 ≤ ((n : ℝ)+1)^2 := by nlinarith
        have hp : 0 ≤ b^2 * Real.sinh w :=
          mul_nonneg (sq_nonneg _) (Real.sinh_pos_iff.mpr hw).le
        calc
          _ ≤ (((n : ℝ)+1)^2) * (b^2 * Real.sinh w) := mul_le_mul_of_nonneg_right hc hp
          _ = _ := by ring
  have hh := le_of_mul_le_mul_right h₂ (Real.sinh_pos_iff.mpr hw)
  have hh' : a * (256 : ℝ)^n ≤ b * ((n : ℝ)+1) :=
    (sq_le_sq₀ (by dsimp [a]; positivity) (by dsimp [b]; positivity)).mp hh
  rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
  exact hh'

private lemma large_frequency : (65536 : ℝ) ≤ Real.exp (Real.pi * (twoPi / logTwo)) := by
  have hl : logTwo < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    norm_num at h
    exact h
  have he : 16 * logTwo ≤ Real.pi * (twoPi / logTwo) := by
    rw [← mul_div_assoc, le_div_iff₀ log_two_pos]
    have hL : logTwo^2 ≤ 1 := by nlinarith [log_two_pos]
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  calc
    _ = Real.exp ((16 : ℕ) * logTwo) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr he

private lemma coefficient_bound (n : ℕ) :
    ‖coefficient ((n : ℤ)+1)‖ ≤ ‖coefficient 1‖ * ((n : ℝ)+1) * (1/256 : ℝ)^n := by
  have h := scaled_gamma_bound (twoPi / logTwo) (div_pos omega_pos log_two_pos) large_frequency n
  have con (v : ℝ) : ‖Gamma (1 - (v : ℂ)*I)‖ = ‖Gamma (1 + (v : ℂ)*I)‖ := by
    rw [← show conj (1 + (v : ℂ)*I) = 1 - (v : ℂ)*I by simp [sub_eq_add_neg],
      Gamma_conj, norm_conj]
  simp only [coefficient, norm_div, Complex.norm_of_nonneg log_two_pos.le, con, frequency,
    Int.cast_add, Int.cast_natCast, Int.cast_one, mul_one]
  rw [mul_comm (twoPi / logTwo) ((n : ℝ)+1), div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h log_two_pos.le

private lemma coefficient_pos : 0 < ‖coefficient 1‖ := by
  have h : 0 < twoPi / logTwo := div_pos omega_pos log_two_pos
  have hm := gamma_norm_square (twoPi/logTwo) h
  have hn : Gamma (1 + (↑(twoPi/logTwo) : ℂ) * I) ≠ 0 := by
    intro he
    rw [he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hm
    exact (mul_pos Real.pi_pos h).ne' hm.symm
  have hc : conj (1 + (↑(twoPi/logTwo) : ℂ) * I) = 1 - (↑(twoPi/logTwo) : ℂ) * I := by
    simp only [map_add, map_one, map_mul, conj_ofReal, conj_I, mul_neg, sub_eq_add_neg]
  rw [coefficient, frequency, Int.cast_one, mul_one, ← hc, Gamma_conj, norm_div, norm_conj]
  exact div_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr (ofReal_ne_zero.mpr log_two_ne))

private def kernel (x : ℝ) : ℂ := (scale x * Real.exp (-(scale x)) : ℝ)

private lemma fourier_kernel (k : ℤ) : 𝓕 kernel (k : ℝ) = coefficient k := by
  have hi : scale '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact scale_pos x
    · intro hy
      exact ⟨Real.log y / logTwo, mem_univ _, scale_inv y hy⟩
  let g (y : ℝ) : ℂ := ↑(Real.exp (-y)) * (y : ℂ) ^ (-(frequency k : ℂ) * I)
  have he : (∫ y in Ioi (0 : ℝ), g y) = ∫ x : ℝ, (logTwo * scale x) • g (scale x) := by
    rw [← hi, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (scale_deriv x).hasDerivWithinAt) scale_mono.injective.injOn, setIntegral_univ]
    simp only [abs_of_pos (mul_pos log_two_pos (scale_pos _))]
  have hg : Gamma (1 - (frequency k : ℂ)*I) = ∫ y in Ioi (0 : ℝ), g y := by
    rw [Gamma_eq_integral (by simp : 0 < (1 - (frequency k : ℂ) * I).re), GammaIntegral]
    congr 1
    ext y
    dsimp [g]
    congr 2
    ring
  rw [Real.fourier_real_eq_integral_exp_smul, coefficient, hg, he]
  apply (eq_div_iff (ofReal_ne_zero.mpr log_two_ne)).mpr
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  have hx := scale_pos x
  dsimp only [g]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, scale,
    Real.log_exp, kernel, smul_eq_mul, real_smul]
  have hphase : (↑(logTwo*x) : ℂ) * (-(frequency k : ℂ) * I) =
      (↑(-2 * Real.pi * x * (k : ℝ)) : ℂ) * I := by
    rw [← ofReal_neg, ← mul_assoc, ← ofReal_mul]
    apply congrArg (fun r : ℝ => (r : ℂ) * I)
    unfold frequency
    field_simp [log_two_ne]
  rw [hphase]
  simp only [scale, ofReal_mul]
  ring

private lemma kernel_locally_summable :
    ∀ K : Compacts ℝ,
      Summable (fun j : ℤ => ‖(((⟨kernel, by unfold kernel scale; fun_prop⟩ : C(ℝ, ℂ)).comp
        (ContinuousMap.addRight j)).restrict K)‖) := by
  intro K
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
  rw [Real.closedBall_eq_Icc, zero_add, zero_sub] at hr
  obtain ⟨U, hU, hbound⟩ := dyadic_bound 0 (-|r|-1) (|r|+1)
  apply Summable.of_norm_bounded hU
  intro j
  rw [norm_norm, ContinuousMap.norm_le _
    ((norm_nonneg _).trans (hbound j 0 ⟨by linarith [abs_nonneg r], by linarith [abs_nonneg r]⟩))]
  rintro ⟨x, hx⟩
  have h := hr hx
  have hx' : x ∈ Ioo (-|r|-1) (|r|+1) :=
    ⟨by linarith [h.1, le_abs_self r], by linarith [h.2, le_abs_self r]⟩
  change ‖kernel (x+j)‖ ≤ U j
  simpa only [kernel, scale_shift, dyadic, term, pow_zero, mul_one, Complex.norm_real] using hbound j x hx'

private def oscillation (k : ℤ) (x : ℝ) : ℂ :=
  coefficient k * Complex.exp (↑(twoPi * (k : ℝ) * x) * I)

private def harmonic (k : ℤ) (x : ℝ) : ℝ :=
  (coefficient k).re * Real.cos (twoPi * (k : ℝ) * x) -
    (coefficient k).im * Real.sin (twoPi * (k : ℝ) * x)

private def harmonicSin (k : ℤ) (x : ℝ) : ℝ :=
  -(coefficient k).re * Real.sin (twoPi * (k : ℝ) * x) -
    (coefficient k).im * Real.cos (twoPi * (k : ℝ) * x)

private lemma harmonic_re (k : ℤ) (x : ℝ) : (oscillation k x).re = harmonic k x := by
  rw [oscillation, Complex.mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  rfl

private lemma harmonic_im (k : ℤ) (x : ℝ) : -(oscillation k x).im = harmonicSin k x := by
  rw [oscillation, harmonicSin, Complex.mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  ring

private lemma harmonic_neg (k : ℤ) (x : ℝ) : harmonic (-k) x = harmonic k x := by
  simp [harmonic, coefficient_neg, mul_neg, sub_eq_add_neg]

private lemma oscillation_norm (k : ℤ) (x : ℝ) : ‖oscillation k x‖ = ‖coefficient k‖ := by
  rw [oscillation, norm_mul, norm_exp_ofReal_mul_I, mul_one]

private lemma harmonic_norm (k : ℤ) (x : ℝ) : ‖harmonic k x‖ ≤ ‖coefficient k‖ := by
  rw [← harmonic_re, Real.norm_eq_abs]
  exact (abs_re_le_norm _).trans_eq (oscillation_norm k x)

private lemma harmonicSin_norm (k : ℤ) (x : ℝ) : ‖harmonicSin k x‖ ≤ ‖coefficient k‖ := by
  rw [← harmonic_im, Real.norm_eq_abs, abs_neg]
  exact (abs_im_le_norm _).trans_eq (oscillation_norm k x)

private lemma harmonic_deriv (k : ℤ) (x : ℝ) :
    HasDerivAt (harmonic k) ((twoPi*(k:ℝ))*harmonicSin k x) x := by
  have h : HasDerivAt (fun y : ℝ => twoPi*(k:ℝ)*y) (twoPi*(k:ℝ)) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (twoPi*(k:ℝ))
  have hd := (h.cos.const_mul (coefficient k).re).sub (h.sin.const_mul (coefficient k).im)
  convert! hd using 1
  simp only [harmonicSin]
  ring

private lemma harmonicSin_deriv (k : ℤ) (x : ℝ) :
    HasDerivAt (harmonicSin k) (-(twoPi*(k:ℝ))*harmonic k x) x := by
  have h : HasDerivAt (fun y : ℝ => twoPi*(k:ℝ)*y) (twoPi*(k:ℝ)) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (twoPi*(k:ℝ))
  have hd := (h.sin.const_mul (-(coefficient k).re)).sub (h.cos.const_mul (coefficient k).im)
  convert! hd using 1
  simp only [harmonic]
  ring

private lemma coefficient_majorant (p n : ℕ) (hp : p ≤ 2) :
    (twoPi*((n : ℝ)+1))^p * ‖coefficient ((n : ℤ)+1)‖ ≤
      ‖coefficient 1‖ * twoPi^p * (1/32 : ℝ)^n := by
  have hn : (1 : ℝ) ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : ((n : ℝ)+1)^(p+1) ≤ (8 : ℝ)^n := by
    calc
      _ ≤ ((n : ℝ)+1)^3 := pow_le_pow_right₀ hn (by omega)
      _ ≤ ((2 : ℝ)^n)^3 := by
        gcongr
        exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
      _ = _ := by rw [pow_right_comm]; norm_num
  have h := coefficient_bound n
  calc
    _ ≤ (twoPi*((n : ℝ)+1))^p * (‖coefficient 1‖ * ((n : ℝ)+1) * (1/256 : ℝ)^n) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (‖coefficient 1‖ * twoPi^p) * (((n : ℝ)+1)^(p+1) * (1/256 : ℝ)^n) := by
      rw [mul_pow, pow_succ]
      ring
    _ ≤ _ := by
      rw [show (1/32 : ℝ)^n = (8 : ℝ)^n * (1/256 : ℝ)^n by rw [← mul_pow]; norm_num]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)

private def harmonics (p : ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  match p with
  | 0 => harmonic ((n : ℤ)+1) x
  | 1 => (twoPi*((n : ℝ)+1)) * harmonicSin ((n : ℤ)+1) x
  | _ + 2 => -(twoPi*((n : ℝ)+1))^2 * harmonic ((n : ℤ)+1) x

private lemma harmonics_bound (p n : ℕ) (hp : p ≤ 2) (x : ℝ) :
    ‖harmonics p n x‖ ≤ ‖coefficient 1‖ * twoPi^p * (1/32 : ℝ)^n := by
  apply le_trans _ (coefficient_majorant p n hp)
  have h : 0 ≤ twoPi*((n : ℝ)+1) := by positivity
  interval_cases p
  · simpa only [harmonics, pow_zero, one_mul] using harmonic_norm ((n : ℤ)+1) x
  · simp only [harmonics, norm_mul, Real.norm_of_nonneg h, pow_one]
    exact mul_le_mul_of_nonneg_left (harmonicSin_norm _ _) h
  · simp only [harmonics, norm_mul, norm_neg, norm_pow, Real.norm_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (harmonic_norm _ _) (sq_nonneg _)

private lemma harmonic_geometric (p : ℕ) :
    Summable (fun n : ℕ => ‖coefficient 1‖ * twoPi^p * (1/32 : ℝ)^n) :=
  (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/32:ℝ)) (by norm_num)).mul_left _

private lemma harmonics_summable (p : ℕ) (hp : p ≤ 2) (x : ℝ) :
    Summable (fun n => harmonics p n x) :=
  Summable.of_norm_bounded (harmonic_geometric _) (fun n => harmonics_bound p n hp x)

private lemma coefficient_summable : Summable coefficient := by
  have hp : Summable (fun n : ℕ => coefficient ((n : ℤ)+1)) :=
    Summable.of_norm_bounded (by simpa only [pow_zero, mul_one] using harmonic_geometric 0)
      (fun n => by simpa only [pow_zero, one_mul, mul_one] using coefficient_majorant 0 n (by decide))
  apply Summable.of_nat_of_neg_add_one
  · apply (summable_nat_add_iff (f := fun n : ℕ => coefficient (n : ℤ)) 1).mp
    simpa only [Nat.cast_add, Nat.cast_one] using hp
  · refine Summable.of_norm_bounded (hp.norm) ?_
    intro n
    rw [coefficient_neg, norm_conj]

private lemma M_fourier_int (x : ℝ) : M 0 x = ∑' k : ℤ, harmonic k x := by
  have hc : Continuous kernel := by unfold kernel scale; fun_prop
  have hs : Summable (fun j : ℤ => 𝓕 kernel (j : ℝ)) := by
    simpa only [fourier_kernel] using coefficient_summable
  have h : (∑' n : ℤ, kernel (x+n)) =
      ∑' n : ℤ, 𝓕 kernel (n : ℝ) * fourier n (x : UnitAddCircle) :=
    Real.tsum_eq_tsum_fourier (f := ⟨kernel, hc⟩) kernel_locally_summable hs x
  have he : (∑' k : ℤ, (term (dyadic k) (dyadic k) 0 x : ℂ)) =
      ∑' k : ℤ, oscillation k x := by
    calc
      _ = ∑' n : ℤ, kernel (x+n) := tsum_congr (fun k => by
        simp only [kernel, scale_shift, dyadic, term, pow_zero, mul_one])
      _ = _ := h
      _ = _ := tsum_congr fun k => by
        rw [fourier_kernel, oscillation, fourier_coe_apply]
        push_cast
        congr 2
        ring
  have hsO : Summable (fun k : ℤ => oscillation k x) := by
    refine Summable.of_norm_bounded (coefficient_summable.norm) ?_
    intro k
    exact (oscillation_norm k x).le
  have hsT : Summable (fun k : ℤ => (term (dyadic k) (dyadic k) 0 x : ℂ)) := by
    apply Summable.of_norm_bounded ((summable_term dyadic_bound 0 x).norm)
    intro k
    simp
  calc
    _ = Complex.reCLM (∑' k : ℤ, (term (dyadic k) (dyadic k) 0 x : ℂ)) :=
      (Complex.reCLM.map_tsum hsT).symm
    _ = Complex.reCLM (∑' k : ℤ, oscillation k x) := congrArg Complex.reCLM he
    _ = _ := (Complex.reCLM.map_tsum hsO).trans (tsum_congr fun k => harmonic_re k x)

private lemma M_fourier (x : ℝ) :
    M 0 x = (coefficient 0).re + 2 * (∑' n, harmonics 0 n x) := by
  have hp : Summable (fun n : ℕ => harmonic ((n : ℤ)+1) x) := harmonics_summable 0 (by decide) x
  have hn : Summable (fun n : ℕ => harmonic (n : ℤ) x) := by
    apply (summable_nat_add_iff (f := fun n : ℕ => harmonic (n : ℤ) x) 1).mp
    simpa only [Nat.cast_add, Nat.cast_one] using hp
  have hneg : Summable (fun n : ℕ => harmonic (-((n : ℤ)+1)) x) := by
    simpa only [harmonic_neg] using hp
  rw [M_fourier_int, tsum_of_nat_of_neg_add_one (f := fun k : ℤ => harmonic k x) hn hneg,
    hn.tsum_eq_zero_add]
  simp only [harmonic_neg, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  rw [show harmonic 0 x = (coefficient 0).re by simp [harmonic]]
  change _ + (∑' n, harmonics 0 n x) + (∑' n, harmonics 0 n x) = _
  ring

private def limitFirst (x : ℝ) : ℝ := logTwo * (M 0 x - M 1 x)
private def limitSecond (x : ℝ) : ℝ := logTwo^2 * (M 0 x - 3*M 1 x + M 2 x)

private lemma limitFirst_deriv (x : ℝ) : HasDerivAt limitFirst (limitSecond x) x := by
  have h := ((M_deriv 0 x).sub (M_deriv 1 x)).const_mul logTwo
  convert! h using 1
  simp only [limitSecond, Nat.cast_zero, Nat.cast_one]
  ring

private lemma harmonics_deriv (p n : ℕ) (hp : p ≤ 1) (x : ℝ) :
    HasDerivAt (harmonics p n) (harmonics (p+1) n x) x := by
  interval_cases p
  · simpa only [harmonics, Int.cast_add, Int.cast_natCast, Int.cast_one] using!
      harmonic_deriv ((n : ℤ)+1) x
  · have h := (harmonicSin_deriv ((n : ℤ)+1) x).const_mul (twoPi*((n:ℝ)+1))
    convert! h using 1
    simp only [harmonics, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring

private lemma harmonics_sum_deriv (p : ℕ) (hp : p ≤ 1) (x : ℝ) :
    HasDerivAt (fun y => ∑' n, harmonics p n y) (∑' n, harmonics (p+1) n x) x :=
  hasDerivAt_tsum (harmonic_geometric (p+1)) (fun n y => harmonics_deriv p n hp y)
    (fun n y => harmonics_bound (p+1) n (by omega) y) (harmonics_summable p (by omega) x) x

private lemma limitFirst_fourier (x : ℝ) : limitFirst x = 2 * (∑' n, harmonics 1 n x) := by
  have h : HasDerivAt (M 0) (limitFirst x) x := by simpa [limitFirst] using M_deriv 0 x
  have h' := (((harmonics_sum_deriv 0 (by decide) x).const_mul 2).const_add (coefficient 0).re)
  exact h.unique (h'.congr_of_eventuallyEq (Eventually.of_forall M_fourier))

private lemma limitSecond_fourier (x : ℝ) : limitSecond x = 2 * (∑' n, harmonics 2 n x) := by
  have h := (harmonics_sum_deriv 1 (by decide) x).const_mul 2
  exact (limitFirst_deriv x).unique (h.congr_of_eventuallyEq (Eventually.of_forall limitFirst_fourier))

private lemma harmonics_tail (p : ℕ) (hp : p ≤ 2) (x : ℝ) :
    |(∑' n, harmonics p n x) - harmonics p 0 x| ≤ ‖coefficient 1‖ * twoPi^p / 31 := by
  have hsum := harmonics_summable p hp x
  have hbound : Summable (fun n : ℕ => ‖coefficient 1‖ * twoPi^p * (1/32 : ℝ)^(n+1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖coefficient 1‖ * twoPi^p * (1/32 : ℝ)^n) 1).2
      (harmonic_geometric p)
  have hs : Summable (fun n : ℕ => ‖harmonics p (n+1) x‖) :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖harmonics p n x‖) 1).2 hsum.norm
  rw [hsum.tsum_eq_zero_add, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun n => harmonics_bound p (n+1) hp x)
    hbound).trans_eq ?_)
  simp only [pow_succ, ← mul_assoc, tsum_mul_right, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/32:ℝ)) (by norm_num : (1/32:ℝ) < 1)]
  ring

private lemma first_harmonics (x : ℝ) :
    harmonic 1 x = ‖coefficient 1‖ * Real.cos (twoPi*x + arg (coefficient 1)) ∧
    harmonicSin 1 x = -‖coefficient 1‖ * Real.sin (twoPi*x + arg (coefficient 1)) := by
  have he : oscillation 1 x =
      (‖coefficient 1‖ : ℂ) * Complex.exp (↑(twoPi*x + arg (coefficient 1)) * I) := by
    rw [oscillation, Int.cast_one, mul_one, ofReal_add, add_mul, Complex.exp_add]
    rw [mul_comm (Complex.exp (↑(twoPi*x) * I)), ← mul_assoc, norm_mul_exp_arg_mul_I]
  constructor
  · rw [← harmonic_re, he]
    rw [Complex.mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, zero_mul, sub_zero]
  · rw [← harmonic_im, he]
    rw [Complex.mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_im, zero_mul, add_zero, neg_mul]

private lemma limiting_shape :
    ∃ (A θ : ℝ), 0 < A ∧ ∀ x : ℝ,
      |limitFirst x + A*twoPi*Real.sin (twoPi*x+θ)| ≤ A*twoPi/31 ∧
      |limitSecond x + A*twoPi^2*Real.cos (twoPi*x+θ)| ≤ A*twoPi^2/31 := by
  refine ⟨2 * ‖coefficient 1‖, arg (coefficient 1), by linarith [coefficient_pos], fun x => ?_⟩
  have h₁ := harmonics_tail 1 (by decide) x
  have h₂ := harmonics_tail 2 (by decide) x
  have e₁ : harmonics 1 0 x = -‖coefficient 1‖*twoPi*Real.sin (twoPi*x+arg (coefficient 1)) := by
    simp only [harmonics, Nat.cast_zero, zero_add, mul_one, (first_harmonics x).2]
    ring
  have e₂ : harmonics 2 0 x = -‖coefficient 1‖*twoPi^2*Real.cos (twoPi*x+arg (coefficient 1)) := by
    simp only [harmonics, Nat.cast_zero, zero_add, mul_one, (first_harmonics x).1]
    ring
  rw [limitFirst_fourier, limitSecond_fourier]
  constructor
  · calc
      _ = 2 * |(∑' n, harmonics 1 n x) - harmonics 1 0 x| := by
        rw [← abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), ← abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), e₁]
        congr 1
        ring
      _ ≤ _ := by linear_combination 2 * h₁
  · calc
      _ = 2 * |(∑' n, harmonics 2 n x) - harmonics 2 0 x| := by
        rw [← abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), ← abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), e₂]
        congr 1
        ring
      _ ≤ _ := by linear_combination 2 * h₂

/-! ### Uniform approximation of the derivatives -/

private lemma M_shift (r : ℕ) (x : ℝ) (j : ℤ) : M r (x+j) = M r x := by
  change (∑' k : ℤ, term (dyadic k) (dyadic k) r (x+j)) = ∑' k : ℤ, term (dyadic k) (dyadic k) r x
  calc
    _ = ∑' k : ℤ, term (dyadic (k+j)) (dyadic (k+j)) r x := by
      apply tsum_congr
      intro k
      simp only [term, dyadic, scale_shift, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      rw [show scale x * (2:ℝ)^j * (2:ℝ)^k = scale x * ((2:ℝ)^k * (2:ℝ)^j) by ring]
    _ = _ := (Equiv.addRight j).tsum_eq (fun k : ℤ => term (dyadic k) (dyadic k) r x)

private lemma M_uniform (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x, |M r x| ≤ C := by
  obtain ⟨U, hU, hle⟩ := dyadic_bound r (-1) 2
  refine ⟨max 1 (∑' j, U j), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x
  let y := Int.fract x
  have hy : y ∈ Ioo (-1 : ℝ) 2 := by
    exact ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩
  have he : M r x = M r y := by
    calc
      _ = M r (y + (⌊x⌋ : ℝ)) := congrArg (M r) (Int.fract_add_floor x).symm
      _ = _ := M_shift r y ⌊x⌋
  rw [he, ← Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm (summable_term dyadic_bound r y).norm).trans
    ((summable_term dyadic_bound r y).norm.tsum_le_tsum (fun j => hle j y hy) hU)).trans
    (le_max_right _ _)

private lemma exp_gap {z u : ℝ} (h : z ≤ u) :
    0 ≤ Real.exp (-z) - Real.exp (-u) ∧
    Real.exp (-z) - Real.exp (-u) ≤ Real.exp (-z) * (u-z) := by
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  · have hh := Real.one_sub_le_exp_neg (u-z)
    calc
      _ = Real.exp (-z) * (1 - Real.exp (-(u-z))) := by
        rw [mul_sub, mul_one, ← Real.exp_add, show -z + -(u-z) = -u by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

private lemma abs_diff_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le a 0 b)

private lemma moment_term_error (r : ℕ) (hr : r ≤ 2) (j : ℕ) (x : ℝ) :
    ‖term (weight j) (rate j) r x - term (weight j) (weight j) r x‖ ≤
      (8 / scale x) * (term (weight j) (weight j) (r+1) x + term (weight j) (weight j) (r+2) x) := by
  let t := scale x
  let z := t * weight j
  let u := t * rate j
  have ht : 0 < t := scale_pos x
  have hz : 0 < z := mul_pos ht (weight_pos j)
  have hzu : z ≤ u := mul_le_mul_of_nonneg_left (rate_bounds j).1 ht.le
  have hbound : u-z ≤ (2/t) * z^2 := by
    have h := mul_le_mul_of_nonneg_left (rate_bounds j).2 ht.le
    have e : (2/t) * z^2 = t * (2*weight j^2) := by dsimp [z]; field_simp
    rw [e]
    dsimp [u, z]
    linarith
  have hu : u ≤ 2*z := by
    have h := mul_le_mul_of_nonneg_left (rate_bounds j).2 ht.le
    have h' : (2 : ℝ) * weight j^2 ≤ weight j := by
      nlinarith [mul_nonneg (weight_pos j).le (show 0 ≤ 1 - 2*weight j by linarith [weight_le j])]
    dsimp [u, z]
    exact h.trans (by
      have hh := mul_le_mul_of_nonneg_left (show weight j + 2 * weight j^2 ≤ 2*weight j by linarith) ht.le
      linear_combination hh)
  have hpow : 0 ≤ u^r - z^r := by
    exact sub_nonneg.mpr (pow_le_pow_left₀ hz.le hzu _)
  have hpow' : u^r - z^r ≤ (8/t) * z^(r+1) := by
    interval_cases r
    · simp only [pow_zero, sub_self, zero_add, pow_one]
      positivity
    · norm_num only [pow_one]
      exact hbound.trans (by
        gcongr
        norm_num)
    · calc
        _ = (u-z)*(u+z) := by ring
        _ ≤ ((2/t)*z^2)*(3*z) :=
          mul_le_mul hbound (by linarith) (by linarith) (by positivity)
        _ ≤ _ := by
          have h : 0 ≤ z^3/t := by positivity
          calc
            _ = 6 * (z^3/t) := by ring
            _ ≤ 8 * (z^3/t) := by linarith
            _ = _ := by ring
  have hex := exp_gap hzu
  have h' : Real.exp (-u) ≤ Real.exp (-z) := by linarith [hex.1]
  change ‖z * u^r * Real.exp (-u) - z*z^r * Real.exp (-z)‖ ≤
      (8/t) * (z*z^(r+1) * Real.exp (-z) + z*z^(r+2) * Real.exp (-z))
  rw [show z*u^r*Real.exp (-u) - z*z^r*Real.exp (-z) =
    z*((u^r-z^r)*Real.exp (-u) - z^r*(Real.exp (-z)-Real.exp (-u))) by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos hz]
  calc
    _ ≤ z * ((u^r-z^r)*Real.exp (-u) + z^r*(Real.exp (-z)-Real.exp (-u))) := by
      apply mul_le_mul_of_nonneg_left _ hz.le
      exact (abs_diff_le _ _).trans_eq (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    _ ≤ z * (((8/t)*z^(r+1))*Real.exp (-z) +
        z^r*(Real.exp (-z)*((2/t)*z^2))) := by
      apply mul_le_mul_of_nonneg_left _ hz.le
      exact add_le_add (mul_le_mul hpow' h' (Real.exp_pos _).le (by positivity))
        (mul_le_mul_of_nonneg_left
          (hex.2.trans (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le)) (by positivity))
    _ ≤ _ := by
      rw [pow_add z r 2]
      have h : 0 ≤ z*(z^r*z^2)*Real.exp (-z)/t := by positivity
      linear_combination 6 * h

private lemma dyadic_neg_weight (j : ℕ) : dyadic (-((j : ℤ)+1)) = weight j := by
  rw [dyadic, zpow_neg, ← Int.natCast_succ, zpow_natCast, weight, one_div_pow, one_div]

private lemma nonneg_term (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℕ) (x : ℝ) :
    0 ≤ term a b r x := by
  have := scale_pos x
  unfold term
  positivity

set_option maxHeartbeats 600000 in
private lemma moment_approx (r : ℕ) (hr : r ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |Q r x - M r x| ≤ C / scale x := by
  obtain ⟨A, hA, hA'⟩ := M_uniform (r+1)
  obtain ⟨B, hB, hB'⟩ := M_uniform (r+2)
  refine ⟨8*(A+B)+2*((r+2).factorial : ℝ), by positivity, ?_⟩
  intro x
  let neg (s : ℕ) (j : ℕ) := term (weight j) (weight j) s x
  let pos (s : ℕ) (j : ℕ) := term (dyadic (j : ℤ)) (dyadic (j : ℤ)) s x
  have hn (s : ℕ) : Summable (neg s) := by
    have hinj : Injective (fun n : ℕ => -((n : ℤ)+1)) := by
      intro a b h
      change -((a : ℤ)+1) = -((b : ℤ)+1) at h
      omega
    have h := (summable_term dyadic_bound s x).comp_injective hinj
    simpa only [Function.comp_def, dyadic_neg_weight] using h
  have hp (s : ℕ) : Summable (pos s) :=
    (summable_term dyadic_bound s x).comp_injective (by
      change Injective (fun n : ℕ => (n : ℤ))
      intro a b h
      change (a : ℤ) = (b : ℤ) at h
      omega)
  have he (s : ℕ) : M s x = (∑' j, pos s j) + ∑' j, neg s j := by
    change (∑' k : ℤ, term (dyadic k) (dyadic k) s x) = _
    have hs : Summable (fun n : ℕ => term (dyadic (-((n : ℤ)+1))) (dyadic (-((n : ℤ)+1))) s x) := by
      simpa only [dyadic_neg_weight] using hn s
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => term (dyadic k) (dyadic k) s x) (hp s) hs]
    simp only [dyadic_neg_weight, pos, neg]
  have hpn (s j : ℕ) : 0 ≤ pos s j := by
    apply nonneg_term <;> simp only [dyadic, zpow_natCast] <;> positivity
  have htail (s : ℕ) : (∑' j, neg s j) ≤ |M s x| := by
    exact (le_add_of_nonneg_left (tsum_nonneg (hpn s))).trans (by rw [← he]; exact le_abs_self _)
  have hsmall : |Q r x - ∑' j, neg r j| ≤ (8/scale x) * (A+B) := by
    have hsum := summable_term weight_rate_bound r x
    change |(∑' j, term (weight j) (rate j) r x) - ∑' j, neg r j| ≤ _
    rw [← hsum.tsum_sub (hn r), ← Real.norm_eq_abs]
    have hs := (hsum.sub (hn r)).norm
    have hb := ((hn (r+1)).add (hn (r+2))).mul_left (8/scale x)
    refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun j => moment_term_error r hr j x)
      hb).trans ?_)
    rw [tsum_mul_left, (hn (r+1)).tsum_add (hn (r+2))]
    exact mul_le_mul_of_nonneg_left (add_le_add ((htail _).trans (hA' x)) ((htail _).trans (hB' x)))
      (by have := scale_pos x; positivity)
  have hpos : (∑' j, pos r j) ≤ 2*((r+2).factorial : ℝ) / scale x := by
    have hb := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left
      (((r+2).factorial : ℝ) / scale x)
    calc
      _ ≤ ∑' j : ℕ, ((r+2).factorial : ℝ) / scale x * (1/2:ℝ)^j := by
        refine (hp r).tsum_le_tsum (fun j => ?_) hb
        have hd : 0 < dyadic (j : ℤ) := by simp only [dyadic, zpow_natCast]; positivity
        have hh := term_le_inv _ _ hd.le le_rfl hd r x
        rw [Real.norm_of_nonneg (hpn r j)] at hh
        refine hh.trans_eq ?_
        rw [dyadic, zpow_natCast, one_div_pow, mul_one_div, div_div]
      _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring_nf
  rw [he]
  calc
    _ = |(Q r x - ∑' j, neg r j) - ∑' j, pos r j| := by congr 1; ring
    _ ≤ |Q r x - ∑' j, neg r j| + (∑' j, pos r j) := by
      simpa only [abs_of_nonneg (tsum_nonneg (hpn r))] using abs_diff_le (Q r x - ∑' j, neg r j)
        (∑' j, pos r j)
    _ ≤ _ := by linear_combination hsmall + hpos

private def interpolation (x : ℝ) : ℝ := (1 + (scale x)⁻¹) * Q 0 x
private def interpFirst (x : ℝ) : ℝ := logTwo * (Q 0 x - (1+(scale x)⁻¹)*Q 1 x)
private def interpSecond (x : ℝ) : ℝ :=
  logTwo^2 * (Q 0 x - (3+(scale x)⁻¹)*Q 1 x + (1+(scale x)⁻¹)*Q 2 x)

private lemma scaleInv_deriv (x : ℝ) : HasDerivAt (fun y => (scale y)⁻¹) (-logTwo * (scale x)⁻¹) x := by
  have hs := (scale_pos x).ne'
  convert! (scale_deriv x).inv hs using 1
  field_simp

private lemma interp_deriv (x : ℝ) : HasDerivAt interpolation (interpFirst x) x := by
  have h := ((scaleInv_deriv x).const_add 1).mul (Q_deriv 0 x)
  convert! h using 1
  simp only [interpFirst, Nat.cast_zero]
  ring

private lemma interpFirst_deriv (x : ℝ) : HasDerivAt interpFirst (interpSecond x) x := by
  have h := ((Q_deriv 0 x).sub (((scaleInv_deriv x).const_add 1).mul (Q_deriv 1 x))).const_mul logTwo
  convert! h using 1
  simp only [interpSecond, Nat.cast_zero, Nat.cast_one]
  ring

private lemma interpolates (f : ℕ → ℝ)
    (hf : ∀ n, f n = ∑' j : ℕ, (n:ℝ)/2*(1/2:ℝ)^j*(1-(1/2:ℝ)^j)^(n-1))
    (n : ℕ) (hn : 2 ≤ n) : interpolation (Real.log ((n : ℝ)-1) / logTwo) = 2 * f n := by
  have ht : 0 < (n : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from by omega))
  let a (j : ℕ) : ℝ := (n:ℝ)/2*(1/2:ℝ)^j*(1-(1/2:ℝ)^j)^(n-1)
  have hm : (↑(n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hterm (j : ℕ) :
      term (weight j) (rate j) 0 (Real.log ((n:ℝ)-1) / logTwo) =
        ((n:ℝ)-1)*weight j*(1-weight j)^(n-1) := by
    have hq : 0 < 1-weight j := by linarith [weight_le j]
    rw [term, scale_inv _ ht, pow_zero, mul_one, rate, mul_neg, neg_neg, ← hm,
      Real.exp_nat_mul, Real.exp_log hq]
  have hs : Summable a := by
    have h := (summable_term weight_rate_bound 0 (Real.log ((n:ℝ)-1) / logTwo)).mul_left
      ((n:ℝ)/2 / ((n:ℝ)-1))
    refine (summable_nat_add_iff (f := a) 1).mp (h.congr fun j => ?_)
    rw [hterm]
    change _ = (n:ℝ)/2*weight j*(1-weight j)^(n-1)
    field_simp
  have hzero : a 0 = 0 := by simp [a, zero_pow (show n-1 ≠ 0 by omega)]
  rw [hf, show (∑' j : ℕ, (n:ℝ)/2*(1/2:ℝ)^j*(1-(1/2:ℝ)^j)^(n-1) ) =
    ∑' j, a j from rfl, hs.tsum_eq_zero_add, hzero, zero_add]
  rw [interpolation, scale_inv _ ht]
  change (1 + ((n:ℝ)-1)⁻¹) * (∑' j, term (weight j) (rate j) 0 _) = _
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [hterm]
  change _ = 2 * ((n:ℝ)/2*weight j*(1-weight j)^(n-1))
  field_simp
  ring

private lemma interpolation_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ scale x →
      |interpFirst x - limitFirst x| ≤ C / scale x ∧
      |interpSecond x - limitSecond x| ≤ C / scale x := by
  obtain ⟨C₀, hC₀, e₀⟩ := moment_approx 0 (by decide)
  obtain ⟨C₁, hC₁, e₁⟩ := moment_approx 1 (by decide)
  obtain ⟨C₂, hC₂, e₂⟩ := moment_approx 2 (by decide)
  obtain ⟨B₁, hB₁, b₁⟩ := M_uniform 1
  obtain ⟨B₂, hB₂, b₂⟩ := M_uniform 2
  refine ⟨logTwo*(C₀+2*C₁+B₁) + logTwo^2*(C₀+4*C₁+2*C₂+B₁+B₂),
    by positivity, ?_⟩
  intro x hx
  have ht := scale_pos x
  have q₁ : |Q 1 x| ≤ C₁+B₁ := calc
    _ = |(Q 1 x-M 1 x)+M 1 x| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((e₁ x).trans (by
      rw [div_le_iff₀ ht]; exact le_mul_of_one_le_right hC₁.le hx)) (b₁ x))
  have q₂ : |Q 2 x| ≤ C₂+B₂ := calc
    _ = |(Q 2 x-M 2 x)+M 2 x| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((e₂ x).trans (by
      rw [div_le_iff₀ ht]; exact le_mul_of_one_le_right hC₂.le hx)) (b₂ x))
  have q₁' : |(scale x)⁻¹ * Q 1 x| ≤ (C₁+B₁)/scale x := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left q₁ (by positivity)
  have q₂' : |(scale x)⁻¹ * Q 2 x| ≤ (C₂+B₂)/scale x := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left q₂ (by positivity)
  constructor
  · rw [show interpFirst x - limitFirst x =
      logTwo * ((Q 0 x - M 0 x) - (Q 1 x - M 1 x) - (scale x)⁻¹ * Q 1 x) by
        unfold interpFirst limitFirst; ring, abs_mul, abs_of_pos log_two_pos]
    calc
      _ ≤ logTwo * (|Q 0 x-M 0 x| + |Q 1 x-M 1 x| + |(scale x)⁻¹ * Q 1 x|) :=
        mul_le_mul_of_nonneg_left ((abs_diff_le _ _).trans (add_le_add (abs_diff_le _ _) le_rfl))
          log_two_pos.le
      _ ≤ _ := by
        have h := add_le_add (add_le_add (e₀ x) (e₁ x)) q₁'
        have hh := mul_le_mul_of_nonneg_left h log_two_pos.le
        have hpos : 0 ≤ logTwo^2*(C₀+4*C₁+2*C₂+B₁+B₂) / scale x := by positivity
        linear_combination hh + hpos
  · rw [show interpSecond x - limitSecond x =
      logTwo^2 * (((Q 0 x - M 0 x) - 3*(Q 1 x - M 1 x) + (Q 2 x - M 2 x))
        - (scale x)⁻¹ * Q 1 x + (scale x)⁻¹ * Q 2 x) by
          unfold interpSecond limitSecond; ring, abs_mul, abs_of_nonneg (sq_nonneg logTwo)]
    calc
      _ ≤ logTwo^2*(|Q 0 x-M 0 x| + |3*(Q 1 x-M 1 x)| + |Q 2 x-M 2 x| +
          |(scale x)⁻¹*Q 1 x| + |(scale x)⁻¹*Q 2 x|) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg logTwo)
        refine (abs_add_le _ _).trans (add_le_add ((abs_diff_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_diff_le _ _) le_rfl)) le_rfl)) le_rfl)
      _ ≤ _ := by
        rw [abs_mul (3:ℝ), abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
        have h := add_le_add (add_le_add (add_le_add (add_le_add (e₀ x)
          (mul_le_mul_of_nonneg_left (e₁ x) (by norm_num : 0 ≤ (3:ℝ)))) (e₂ x)) q₁') q₂'
        have hh := mul_le_mul_of_nonneg_left h (sq_nonneg logTwo)
        have hpos : 0 ≤ logTwo*(C₀+2*C₁+B₁) / scale x := by positivity
        linear_combination hh + hpos

/-! ### Continuous extrema and integer sampling -/

private lemma cos_band (u : ℝ) (hu : |u| ≤ 1/6) : (1/2 : ℝ) ≤ Real.cos (twoPi*u) := by
  have he : |twoPi*u| ≤ Real.pi/3 := by
    rw [abs_mul, abs_of_pos omega_pos]
    nlinarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) he

private lemma sin_band (u : ℝ) (hu : |u-1/4| ≤ 1/6) : (1/2 : ℝ) ≤ Real.sin (twoPi*u) := by
  rw [show twoPi*u = twoPi*(u-1/4)+Real.pi/2 by ring, Real.sin_add_pi_div_two]
  exact cos_band _ hu

private lemma cos_band_min (u : ℝ) (hu : |u-1/2| ≤ 1/6) : Real.cos (twoPi*u) ≤ -1/2 := by
  rw [show twoPi*u = twoPi*(u-1/2)+Real.pi by ring, Real.cos_add_pi]
  linarith [cos_band _ hu]

private lemma exists_zero_between {g : ℝ → ℝ} (hg : Continuous g) {l u : ℝ} (hlu : l < u)
    (hs : (g l < 0 ∧ 0 < g u) ∨ (0 < g l ∧ g u < 0)) :
    ∃ z ∈ Ioo l u, g z = 0 := by
  obtain ⟨z, hz, he⟩ : (0 : ℝ) ∈ g '' Icc l u := by
    rcases hs with h | h
    · exact intermediate_value_Icc hlu.le hg.continuousOn ⟨h.1.le, h.2.le⟩
    · exact intermediate_value_Icc' hlu.le hg.continuousOn ⟨h.2.le, h.1.le⟩
  have hnl : g l ≠ 0 := hs.elim (fun h => h.1.ne) (fun h => h.1.ne')
  have hnu : g u ≠ 0 := hs.elim (fun h => h.2.ne') (fun h => h.2.ne)
  exact ⟨z, ⟨hz.1.lt_of_ne (by rintro rfl; exact hnl he),
    hz.2.lt_of_ne (by rintro rfl; exact hnu he)⟩, he⟩

private lemma slope_distance {g h : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (h x) x)
    {l u δ x y : ℝ} (hs : ∀ z ∈ Icc l u, h z ≤ -δ)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    δ*|x-y| ≤ |g x-g y| := by
  have ord (a b : ℝ) (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) :
      δ*|a-b| ≤ |g a-g b| := by
    rcases hab.lt_or_eq with hab | rfl
    · obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope g hab
        (continuous_iff_continuousAt.mpr fun w => (hg w).continuousAt).continuousOn
        (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
      rw [(hg z).deriv] at he
      have hh := hs z ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩
      have hh' := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hab.le)
      have hd := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
      rw [abs_of_nonpos (sub_nonpos.mpr hab.le)]
      linarith [le_abs_self (g a - g b)]
    · simp
  rcases le_total x y with hxy | hyx
  · exact ord x y hx hy hxy
  · simpa only [abs_sub_comm x y, abs_sub_comm (g x) (g y)] using ord y x hy hx hyx

private lemma scale_add (x y : ℝ) : scale (x+y) = scale x * scale y := by
  simp only [scale, mul_add, Real.exp_add]

private lemma scale_distance {x y : ℝ} (h : |x-y| ≤ 1) :
    |scale x-scale y| ≤ (2*logTwo*scale x)*|x-y| := by
  have ord (u v : ℝ) (huv : u ≤ v) : scale v-scale u ≤ logTwo*scale v*(v-u) := by
    have hh : -(logTwo*v) ≤ -(logTwo*u) := by linarith [mul_le_mul_of_nonneg_left huv log_two_pos.le]
    have he := (exp_gap hh).2
    simp only [neg_neg] at he
    unfold scale
    linear_combination he
  have hx := scale_pos x
  have hL := log_two_pos
  rcases le_total y x with h' | h'
  · rw [abs_of_nonneg (sub_nonneg.mpr (scale_mono.monotone h')), abs_of_nonneg (sub_nonneg.mpr h')]
    exact (ord y x h').trans (by
      have hl := mul_nonneg (mul_nonneg hL.le hx.le) (sub_nonneg.mpr h')
      linarith)
  · have hy' : scale y ≤ 2*scale x := by
      have hh : y ≤ x+1 := by linarith [(abs_sub_le_iff.mp h).2]
      have he := scale_shift_nat x 1
      norm_num at he
      exact (scale_mono.monotone hh).trans_eq (he.trans (mul_comm _ _))
    rw [abs_of_nonpos (sub_nonpos.mpr (scale_mono.monotone h')), abs_of_nonpos (sub_nonpos.mpr h'),
      neg_sub, neg_sub]
    refine (ord x y h').trans ?_
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy' hL.le) (sub_nonneg.mpr h')
    linear_combination he

private lemma discrete_maxima {f : ℕ → ℝ} {F : ℝ → ℝ} (hf : ∀ n : ℕ, 2 ≤ n → F n = 2*f n)
    (hne : ∀ n : ℕ, f n ≠ f (n+1)) (R V : ℕ → ℝ)
    (hR : ∀ k, 4 ≤ R k) (hV : ∀ k, V k+3 ≤ R k ∧ R k+3 ≤ V (k+1))
    (hinc : ∀ k, StrictMonoOn F (Icc (V k) (R k)))
    (hdec : ∀ k, StrictAntiOn F (Icc (R k) (V (k+1)))) :
    let loc := fun n : ℕ => 1 ≤ n ∧ f (n-1) < f n ∧ f (n+1) < f n
    ∃ b : ℕ → ℕ, StrictMono b ∧ (∀ k, loc (b k)) ∧
      (∀ k j, b k < j → j < b (k+1) → ¬loc j) ∧
      ∀ k, |(b k:ℝ) - R k| ≤ 1 := by
  classical
  let m k := ⌊R k⌋₊
  let b k := if f (m k+1) < f (m k) then m k else m k+1
  have hm (k : ℕ) : (m k : ℝ) ≤ R k ∧ R k < (m k : ℝ)+1 :=
    ⟨Nat.floor_le (by linarith [hR k]), Nat.lt_floor_add_one (R k)⟩
  have hm₄ (k : ℕ) : 4 ≤ m k := Nat.le_floor (by exact_mod_cast hR k)
  have hbb (k : ℕ) : m k ≤ b k ∧ b k ≤ m k+1 := by
    dsimp only [b]
    split <;> omega
  have step (k : ℕ) : m k+1 < m (k+1) := by
    have hh : ((m k+1 : ℕ) : ℝ) < (m (k+1) : ℝ) := by
      push_cast
      linarith [(hm k).1, (hm (k+1)).2, (hV k).2, (hV (k+1)).1]
    exact_mod_cast hh
  have left (k : ℕ) : f (m k-1) < f (m k) := by
    have hk := hm₄ k
    have cast : (↑(m k-1) : ℝ) = (m k:ℝ)-1 := by
      rw [Nat.cast_sub (show 1 ≤ m k by omega), Nat.cast_one]
    have hh := hinc k (a := (↑(m k-1) : ℝ)) (b := (m k:ℝ))
      ⟨by rw [cast]; linarith [(hm k).2, (hV k).1], by rw [cast]; linarith [(hm k).1]⟩
      ⟨by linarith [(hm k).2, (hV k).1], (hm k).1⟩ (by rw [cast]; linarith)
    rw [hf _ (by omega), hf _ (by omega)] at hh
    linarith
  have right (k : ℕ) : f (m k+2) < f (m k+1) := by
    have hk := hm₄ k
    have hh := hdec k (a := (↑(m k+1) : ℝ)) (b := (↑(m k+2) : ℝ))
      ⟨by push_cast; linarith [(hm k).2], by push_cast; linarith [(hm k).1, (hV k).2]⟩
      ⟨by push_cast; linarith [(hm k).2], by push_cast; linarith [(hm k).1, (hV k).2]⟩
      (by push_cast; linarith)
    rw [hf _ (by omega), hf _ (by omega)] at hh
    linarith
  have hb : StrictMono b := strictMono_nat_of_lt_succ fun k => by
    have h := step k
    have h₁ := hbb k
    have h₂ := hbb (k+1)
    omega
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · intro k
    have hk := hm₄ k
    dsimp only [b]
    split_ifs with h
    · exact ⟨by omega, left k, h⟩
    · refine ⟨by omega, ?_, right k⟩
      rw [Nat.add_sub_cancel]
      exact lt_of_le_of_ne (le_of_not_gt h) (hne _)
  · intro k j hj hj' hloc
    have hj₁ : m k < j := lt_of_le_of_lt (hbb k).1 hj
    have hj₂ : j ≤ m (k+1) := by have := (hbb (k+1)).2; omega
    by_cases h₁ : j = m k+1
    · have hlt : f (m k+1) < f (m k) := by
        by_contra! h
        have hh : b k = m k+1 := if_neg (not_lt.mpr h)
        omega
      rw [h₁, Nat.add_sub_cancel] at hloc
      exact hlt.not_gt hloc.2.1
    by_cases h₂ : j = m (k+1)
    · have hle : f (m (k+1)) ≤ f (m (k+1)+1) := by
        by_contra! h
        have hh : b (k+1) = m (k+1) := if_pos h
        omega
      rw [h₂] at hloc
      exact hle.not_gt hloc.2.2
    have hjmin := hm₄ k
    by_cases hy : (j:ℝ) ≤ V (k+1)
    · have hc : ((m k:ℝ)+1) ≤ (↑(j-1) : ℝ) := by exact_mod_cast (show m k+1 ≤ j-1 by omega)
      have hlt : (↑(j-1) : ℝ) < (j:ℝ) := by exact_mod_cast (show j-1 < j by omega)
      have hh := hdec k ⟨(hm k).2.le.trans hc, hlt.le.trans hy⟩
        ⟨(hm k).2.le.trans (hc.trans hlt.le), hy⟩ hlt
      rw [hf _ (by omega), hf _ (by omega)] at hh
      exact hloc.2.1.not_gt (by linarith)
    · have hc : (↑(j+1) : ℝ) ≤ (m (k+1):ℝ) := by
        exact_mod_cast (show j+1 ≤ m (k+1) by omega)
      have hlt : (j:ℝ) < (↑(j+1) : ℝ) := by exact_mod_cast (Nat.lt_succ_self j)
      have hh := hinc (k+1) ⟨le_of_not_ge hy, hlt.le.trans (hc.trans (hm (k+1)).1)⟩
        ⟨(le_of_not_ge hy).trans hlt.le, hc.trans (hm (k+1)).1⟩ hlt
      rw [hf _ (by omega), hf _ (by omega)] at hh
      exact hloc.2.2.not_gt (by linarith)
  · intro k
    have hh₁ : (m k:ℝ) ≤ (b k:ℝ) := by exact_mod_cast (hbb k).1
    have hh₂ : (b k:ℝ) ≤ (m k:ℝ)+1 := by exact_mod_cast (hbb k).2
    exact abs_sub_le_iff.mpr ⟨by linarith [(hm k).1], by linarith [(hm k).2]⟩

private lemma sine_negative_band {u : ℝ} (hu : u ∈ Icc (-1/3 : ℝ) (-1/6)) :
    Real.sin (twoPi*u) ≤ -1/2 := by
  have hh := sin_band (-u) (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  rw [mul_neg, Real.sin_neg] at hh
  linarith

private lemma shape_negative {K p v : ℝ} (hK : 0 < K) (hp : |p+K*v| ≤ K/4)
    (hv : (1/2 : ℝ) ≤ v) : p ≤ -(K/4) := by
  have h := mul_le_mul_of_nonneg_left hv hK.le
  linarith [(abs_le.mp hp).2]

private lemma shape_positive {K p v : ℝ} (hK : 0 < K) (hp : |p+K*v| ≤ K/4)
    (hv : v ≤ -1/2) : K/4 ≤ p := by
  have h := mul_le_mul_of_nonneg_left hv hK.le
  linarith [(abs_le.mp hp).1]

private def physical (t : ℝ) : ℝ := interpolation (Real.log (t-1) / logTwo)

private lemma physical_mono {l u : ℝ} (h : StrictMonoOn interpolation (Icc l u)) :
    StrictMonoOn physical (Icc (1+scale l) (1+scale u)) := by
  intro x hx y hy hxy
  have H (s : ℝ) (hs : s ∈ Icc (1+scale l) (1+scale u)) : Real.log (s-1) / logTwo ∈ Icc l u := by
    have hz : 0 < s-1 := by linarith [hs.1, scale_pos l]
    have he := scale_inv (s-1) hz
    exact ⟨scale_mono.le_iff_le.mp (by rw [he]; linarith [hs.1]),
      scale_mono.le_iff_le.mp (by rw [he]; linarith [hs.2])⟩
  apply h (H x hx) (H y hy)
  exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith [hx.1, scale_pos l]) (by linarith))
    log_two_pos

private lemma physical_anti {l u : ℝ} (h : StrictAntiOn interpolation (Icc l u)) :
    StrictAntiOn physical (Icc (1+scale l) (1+scale u)) := by
  intro x hx y hy hxy
  have H (s : ℝ) (hs : s ∈ Icc (1+scale l) (1+scale u)) : Real.log (s-1) / logTwo ∈ Icc l u := by
    have hz : 0 < s-1 := by linarith [hs.1, scale_pos l]
    have he := scale_inv (s-1) hz
    exact ⟨scale_mono.le_iff_le.mp (by rw [he]; linarith [hs.1]),
      scale_mono.le_iff_le.mp (by rw [he]; linarith [hs.2])⟩
  apply h (H x hx) (H y hy)
  exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith [hx.1, scale_pos l]) (by linarith))
    log_two_pos

set_option maxHeartbeats 900000 in
private lemma continuous_maxima :
    ∃ (R V : ℕ → ℝ) (c D : ℝ), 0 < c ∧
      (∀ k, 4 ≤ R k) ∧ (∀ k, V k+3 ≤ R k ∧ R k+3 ≤ V (k+1)) ∧
      (∀ k, StrictMonoOn physical (Icc (V k) (R k))) ∧
      (∀ k, StrictAntiOn physical (Icc (R k) (V (k+1)))) ∧
      ∀ k : ℕ, |R k - c*2^k| ≤ D := by
  classical
  obtain ⟨A, θ, hA, shape⟩ := limiting_shape
  obtain ⟨C, hC, error⟩ := interpolation_approx
  let K := A*twoPi
  let J := A*twoPi^2
  have hK : 0 < K := mul_pos hA omega_pos
  have hJ : 0 < J := mul_pos hA (sq_pos_of_pos omega_pos)
  let a := -θ/twoPi
  have ha : twoPi*a + θ = 0 := by
    dsimp [a]
    field_simp [omega_pos.ne']
    ring
  let e := scale (1/6) - 1
  have he : 0 < e := by
    have hz : scale 0 = 1 := by simp [scale]
    have h := scale_mono (show (0:ℝ) < 1/6 by norm_num)
    rw [hz] at h
    exact sub_pos.mpr h
  let η := min (K/8) (J/8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  let T := max 4 (max (C/η) (3/e))
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let cutoff := Real.log T/logTwo
  obtain ⟨N, hN⟩ := exists_nat_gt (cutoff - a + 1/6)
  let base (k : ℕ) := a + ((N+k : ℕ) : ℝ)
  have base_succ (k : ℕ) : base (k+1) = base k+1 := by
    dsimp [base]
    push_cast
    ring
  have large (k : ℕ) {x : ℝ} (hx : base k-1/6 ≤ x) : T ≤ scale x := by
    have hk : (N : ℝ) ≤ ((N+k:ℕ):ℝ) := by exact_mod_cast (show N ≤ N+k by omega)
    have hh : cutoff ≤ x := by dsimp [base] at hx; linarith
    have hh' := scale_mono.monotone hh
    rwa [show scale cutoff = T from scale_inv T hT] at hh'
  have trig (q : ℕ) (x : ℝ) :
      twoPi*x+θ = twoPi*(x-(a+(q:ℝ)))+(q:ℝ)*twoPi := by linear_combination ha
  have lim (q : ℕ) (x : ℝ) :
      |limitFirst x + K*Real.sin (twoPi*(x-(a+(q:ℝ))))| ≤ K/4 ∧
      |limitSecond x + J*Real.cos (twoPi*(x-(a+(q:ℝ))))| ≤ J/4 := by
    have h := shape x
    rw [trig q x, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi] at h
    change _ ≤ K/31 ∧ _ ≤ J/31 at h
    exact ⟨h.1.trans (by linarith), h.2.trans (by linarith)⟩
  have approx (k : ℕ) {x : ℝ} (hx : base k-1/6 ≤ x) :
      |interpFirst x + K*Real.sin (twoPi*(x-base k))| ≤ K/4 ∧
      |interpSecond x + J*Real.cos (twoPi*(x-base k))| ≤ J/4 := by
    have hxT := large k hx
    have hx₄ : 4 ≤ scale x := (le_max_left _ _).trans hxT
    have err := error x (by linarith)
    have hs : C/scale x ≤ η := by
      have hh : C/η ≤ scale x := (le_max_right (4:ℝ) _).trans' (le_max_left _ _) |>.trans hxT
      have hh' := (div_le_iff₀ hη).mp hh
      exact (div_le_iff₀ (scale_pos x)).mpr (by simpa only [mul_comm η] using hh')
    have sh := shape x
    rw [trig (N+k) x, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi] at sh
    change
      |limitFirst x + K*Real.sin (twoPi*(x-base k))| ≤ K/31 ∧
      |limitSecond x + J*Real.cos (twoPi*(x-base k))| ≤ J/31 at sh
    constructor
    · calc
        _ = |(interpFirst x-limitFirst x)+(limitFirst x+K*Real.sin (twoPi*(x-base k)))| := by
          congr 1
          ring
        _ ≤ _ := (abs_add_le _ _).trans (by
          linarith [err.1, sh.1, hs, min_le_left (K/8) (J/8)])
    · calc
        _ = |(interpSecond x-limitSecond x)+(limitSecond x+J*Real.cos (twoPi*(x-base k)))| := by
          congr 1
          ring
        _ ≤ _ := (abs_add_le _ _).trans (by
          linarith [err.2, sh.2, hs, min_le_right (K/8) (J/8)])
  have nearMax (k : ℕ) {x : ℝ} (hx : x ∈ Icc (base k-1/6) (base k+1/6)) :
      interpSecond x ≤ -(J/4) :=
    shape_negative hJ (approx k hx.1).2 (cos_band _ (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have nearMin (k : ℕ) {x : ℝ} (hx : x ∈ Icc (base k+1/3) (base k+2/3)) :
      J/4 ≤ interpSecond x :=
    shape_positive hJ (approx k (by linarith [hx.1])).2
      (cos_band_min _ (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have negGap (k : ℕ) {x : ℝ} (hx : x ∈ Icc (base k+1/6) (base k+1/3)) :
      interpFirst x < 0 := by
    have hs := sin_band (x-base k) (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hh := shape_negative hK (approx k (by linarith [hx.1])).1 hs
    linarith
  have posGap (k : ℕ) {x : ℝ} (hx : x ∈ Icc (base k+2/3) (base (k+1)-1/6)) :
      0 < interpFirst x := by
    have hb := base_succ k
    have hs : Real.sin (twoPi*(x-base k)) ≤ -1/2 := by
      have h := sine_negative_band (u := x-base k-1)
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [show twoPi*(x-base k) = twoPi*(x-base k-1) + twoPi by ring]
      simpa only [Real.sin_add_two_pi] using h
    have hh := shape_positive hK (approx k (by linarith [hx.1])).1 hs
    linarith
  have posLeft (k : ℕ) : 0 < interpFirst (base k-1/6) := by
    have hs := sine_negative_band (u := (base k-1/6)-base k) ⟨by linarith, by linarith⟩
    have hh := shape_positive hK (approx k (x := base k-1/6) le_rfl).1 hs
    linarith
  have hCont : Continuous interpFirst := continuous_iff_continuousAt.mpr fun x =>
    (interpFirst_deriv x).continuousAt
  have hContP : Continuous interpolation := continuous_iff_continuousAt.mpr fun x =>
    (interp_deriv x).continuousAt
  have hasMax (k : ℕ) : ∃ x ∈ Ioo (base k-1/6) (base k+1/6), interpFirst x = 0 := by
    refine exists_zero_between hCont (by linarith) (.inr ⟨posLeft k, negGap k ⟨le_rfl, ?_⟩⟩)
    linarith
  have hasMin (k : ℕ) : ∃ x ∈ Ioo (base k+1/3) (base k+2/3), interpFirst x = 0 := by
    refine exists_zero_between hCont (by linarith) (.inl ⟨negGap k ⟨by linarith, le_rfl⟩, ?_⟩)
    exact posGap k ⟨le_rfl, by linarith [base_succ k]⟩
  choose X hX hXzero using hasMax
  choose Y hY hYzero using hasMin
  have negMono (k : ℕ) : StrictAntiOn interpFirst (Icc (base k-1/6) (base k+1/6)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hCont.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(interpFirst_deriv x).deriv]
    linarith [nearMax k (Ioo_subset_Icc_self hx)]
  have posMono (k : ℕ) : StrictMonoOn interpFirst (Icc (base k+1/3) (base k+2/3)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hCont.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(interpFirst_deriv x).deriv]
    linarith [nearMin k (Ioo_subset_Icc_self hx)]
  have dec (k : ℕ) : StrictAntiOn interpolation (Icc (X k) (Y k)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hContP.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(interp_deriv x).deriv]
    by_cases h : x ≤ base k+1/6
    · rw [← hXzero k]
      exact negMono k (Ioo_subset_Icc_self (hX k)) ⟨(hX k).1.le.trans hx.1.le, h⟩ hx.1
    by_cases h' : x ≤ base k+1/3
    · exact negGap k ⟨le_of_not_ge h, h'⟩
    · rw [← hYzero k]
      exact posMono k ⟨le_of_not_ge h', hx.2.le.trans (hY k).2.le⟩
        (Ioo_subset_Icc_self (hY k)) hx.2
  have inc (k : ℕ) : StrictMonoOn interpolation (Icc (Y k) (X (k+1))) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hContP.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(interp_deriv x).deriv]
    by_cases h : x ≤ base k+2/3
    · rw [← hYzero k]
      exact posMono k (Ioo_subset_Icc_self (hY k)) ⟨(hY k).1.le.trans hx.1.le, h⟩ hx.1
    by_cases h' : x ≤ base (k+1)-1/6
    · exact posGap k ⟨le_of_not_ge h, h'⟩
    · rw [← hXzero (k+1)]
      exact negMono (k+1) ⟨le_of_not_ge h', hx.2.le.trans (hX (k+1)).2.le⟩
        (Ioo_subset_Icc_self (hX (k+1))) hx.2
  have gap (k : ℕ) {x y : ℝ} (hx : base k-1/6 ≤ x) (hxy : x+1/6 ≤ y) :
      scale x+3 ≤ scale y := by
    have h1 := (scale_mono.monotone hxy)
    rw [scale_add] at h1
    have h2 : 3/e ≤ scale x := (le_max_right (C/η) _).trans
      ((le_max_right (4:ℝ) _).trans (large k hx))
    have h3 := (div_le_iff₀ he).mp h2
    dsimp [e] at h3
    linarith
  have gxy (k : ℕ) : scale (X k)+3 ≤ scale (Y k) := by
    exact gap k (hX k).1.le (by linarith [(hX k).2, (hY k).1])
  have gyx (k : ℕ) : scale (Y k)+3 ≤ scale (X (k+1)) := by
    exact gap k (by linarith [(hY k).1])
      (by linarith [(hY k).2, (hX (k+1)).1, base_succ k])
  obtain ⟨s, hs, hsz⟩ : ∃ s ∈ Ioo (a-1/6) (a+1/6), limitFirst s = 0 := by
    apply exists_zero_between (continuous_iff_continuousAt.mpr fun x => (limitFirst_deriv x).continuousAt)
      (by linarith)
    right
    have h₁ := (lim 0 (a-1/6)).1
    have h₂ := (lim 0 (a+1/6)).1
    simp only [Nat.cast_zero, add_zero] at h₁ h₂
    have h₃ := sine_negative_band (u := (a-1/6)-a) ⟨by linarith, by linarith⟩
    have h₄ := sin_band ((a+1/6)-a) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hl := shape_positive hK h₁ h₃
    have hu := shape_negative hK h₂ h₄
    exact ⟨by linarith, by linarith⟩
  have errX (k : ℕ) : |scale (X k) - scale (s + ((N+k:ℕ):ℝ))| ≤ 2*logTwo*C/(J/4) := by
    let y := s + ((N+k:ℕ):ℝ)
    have hy : y ∈ Icc (base k-1/6) (base k+1/6) := by
      dsimp [y, base]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hyz : limitFirst y = 0 := by
      change logTwo*(M 0 y-M 1 y) = 0
      have h (r : ℕ) : M r y = M r s := by
        simpa only [y, Int.cast_natCast] using M_shift r s (N+k : ℕ)
      rw [h, h]
      exact hsz
    have curv (x : ℝ) (hx : x ∈ Icc (base k-1/6) (base k+1/6)) :
        limitSecond x ≤ -(J/4) :=
      shape_negative hJ (lim (N+k) x).2
        (cos_band _ (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have hh := slope_distance limitFirst_deriv curv (Ioo_subset_Icc_self (hX k)) hy
    rw [hyz, sub_zero] at hh
    have hscale : 1 ≤ scale (X k) := by
      have h := (le_max_left (4:ℝ) (max (C/η) (3/e))).trans (large k (hX k).1.le)
      linarith
    have herr := (error (X k) hscale).1
    rw [hXzero k, zero_sub, abs_neg] at herr
    have hd := hh.trans herr
    have hdist : |X k-y| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [(hX k).2, hy.1], by linarith [(hX k).1, hy.2]⟩
    have hcalc := scale_distance hdist
    have hpositive : 0 < J/4 := by positivity
    have h' := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*logTwo*scale (X k)/(J/4) by
      have := scale_pos (X k); positivity)
    have hfactor : (2*logTwo*scale (X k)/(J/4))*(J/4*|X k-y|) =
        (2*logTwo*scale (X k))*|X k-y| := by field_simp
    have hfactor' : (2*logTwo*scale (X k)/(J/4))*(C/scale (X k)) = 2*logTwo*C/(J/4) := by
      field_simp [(scale_pos (X k)).ne']
    rw [hfactor, hfactor'] at h'
    exact hcalc.trans h'
  let R (k : ℕ) := 1+scale (X (k+1))
  let V (k : ℕ) := 1+scale (Y k)
  let c := scale (s+((N+1:ℕ):ℝ))
  refine ⟨R, V, c, 1 + 2*logTwo*C/(J/4), scale_pos _, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have h := (le_max_left (4:ℝ) (max (C/η) (3/e))).trans (large (k+1) (hX (k+1)).1.le)
    dsimp [R]
    linarith
  · intro k
    dsimp only [R, V]
    exact ⟨by linarith [gyx k], by linarith [gxy (k+1)]⟩
  · exact fun k => physical_mono (inc k)
  · exact fun k => physical_anti (dec (k+1))
  · intro k
    have hc : scale (s+((N+(k+1):ℕ):ℝ)) = c*2^k := by
      rw [show s+((N+(k+1):ℕ):ℝ) = s+((N+1:ℕ):ℝ)+(k:ℝ) by push_cast; ring, scale_shift_nat]
    have hh := errX (k+1)
    rw [hc] at hh
    dsimp only [R]
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans (by simpa only [abs_one] using add_le_add (le_refl (1:ℝ)) hh)

end OMA.OeisA372484

open OMA.OeisA372484 in
theorem OMA.solution : OMA.R_oeis_a372484_R1.H2 := by
  intro f hf hne
  dsimp only
  obtain ⟨R, V, c, D, hc, hr, hv, hi, hd, he⟩ := continuous_maxima
  obtain ⟨b, hb, hloc, hgap, hbound⟩ :=
    discrete_maxima (F := physical) (interpolates f hf) hne R V hr hv hi hd
  refine ⟨b, c, 1+D, hc, hb, hloc, hgap, fun k => ?_⟩
  exact (abs_sub_le (b k : ℝ) (R k) (c*2^k)).trans (add_le_add (hbound k) (he k))
