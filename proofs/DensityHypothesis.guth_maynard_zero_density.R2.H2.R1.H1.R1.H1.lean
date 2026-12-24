import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H1.R1.H1`

Unconditional proof of the discrete critical-line Montgomery `L²` mean-value estimate for the
truncated Möbius mollifier `M_X(1/2 + it) = ∑_{1 ≤ n ≤ X} μ(n) n^{-1/2 - it}` on `1`-separated
sets `W ⊆ [0, 4T]`:
`∑_{t ∈ W} ‖M_X(1/2 + it)‖² ≤ CM * (T + X) * (log(X + 2))²`.

Decomposes `Icc 1 X` into `{1}` plus `K = Nat.log 2 X + 1` dyadic blocks `(2^j, 2^(j+1)]`,
applies the Fourier-sawtooth Montgomery discrete `L²` bound on each dyadic block, and sums the
critical-line harmonic weights `∑_{n ≤ X} 1 / n ≤ 1 + log X`.
(Dyadic Hilbert-form & Sobolev sampling lemmas adapted from MIT-0 components by S. McColm.)
-/

section
open Complex Set Finset
open scoped BigOperators Interval ComplexConjugate

private lemma sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h_CS := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => 1)
  have h_sum_one : ∑ _i ∈ s, (1 : ℝ) ^ 2 = (s.card : ℝ) := by
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
  have h_sum_f : ∑ i ∈ s, f i * 1 = ∑ i ∈ s, f i := by
    apply Finset.sum_congr rfl
    intro x _; rw [mul_one]
  rw [h_sum_f, h_sum_one, mul_comm] at h_CS
  exact h_CS

private lemma integral_cexp_int (k : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then (2 * Real.pi : ℝ) else 0 := by
  by_cases hk : k = 0
  · subst k; simp
  · simp only [hk, if_false]
    have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc]
    have hcexp :
        Complex.exp (Complex.I * (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ))) = 1 := by
      rw [show Complex.I * (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ)) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hcexp]; simp

private lemma integral_conj_fourier_term_mul_fourier_term (a b : ℂ) (n m : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
        (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) =
      if n = m then (2 * Real.pi : ℝ) * (conj a * b) else 0 := by
  have hfun : ∀ x : ℝ,
      conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, conj_I, map_intCast, conj_ofReal, neg_mul]
    rw [show (conj a * Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * (Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) by ring, ← Complex.exp_add]
    congr 1; push_cast; ring_nf
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul (conj a * b), integral_cexp_int (m - n)]
  by_cases hnm : n = m
  · subst m; simp; ring
  · have hsub : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
    simp [hnm, hsub]

private lemma integral_norm_sq_trigPoly (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ‖∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2) =
      2 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpoint : ∀ x : ℝ,
      ((‖∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s,
          conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            (a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      (∑ m ∈ s, ∫ x : ℝ in 0..2 * Real.pi, ∑ n ∈ s,
          conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            (a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) =
          ∑ m ∈ s, ∑ n ∈ s, ∫ x : ℝ in 0..2 * Real.pi,
            conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
              (a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) := by
        apply Finset.sum_congr rfl; intro m _hm
        exact intervalIntegral.integral_finsetSum (fun n _hn => by
          apply Continuous.intervalIntegrable; fun_prop)
      _ = (2 * Real.pi : ℝ) * ∑ n ∈ s, conj (a n) * a n := by
        simp_rw [integral_conj_fourier_term_mul_fourier_term]; simp [Finset.mul_sum]
      _ = ↑(2 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2) := by
        push_cast; congr 1; apply Finset.sum_congr rfl; intro n _hn
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  · intro m _hm; apply Continuous.intervalIntegrable; fun_prop

private lemma integral_sawtooth_cexp (k : ℤ) (hk : k ≠ 0) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      2 * Real.pi * Complex.I / (k : ℂ) := by
  let c : ℂ := Complex.I * (k : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  let v : ℝ → ℂ := fun x => Complex.exp (c * (x : ℂ)) / c
  have hv : ∀ x : ℝ, HasDerivAt v (Complex.exp (c * (x : ℂ))) x := by
    intro x; dsimp [v]
    have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x :=
      ((hasDerivAt_id x).ofReal_comp).const_mul c
    have h2 := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
    exact (h2.div_const c).congr_deriv (by field_simp [hc])
  have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ((Real.pi - y : ℝ) : ℂ)) (-1) x := fun x =>
    (((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x)).ofReal_comp).congr_deriv (by norm_num)
  have hu' : IntervalIntegrable (fun _ : ℝ => (-1 : ℂ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun y : ℝ => Complex.exp (c * (y : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable; fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (u := fun y : ℝ => ((Real.pi - y : ℝ) : ℂ))
    (u' := fun _ => (-1 : ℂ)) (v := v) (v' := fun y => Complex.exp (c * (y : ℂ)))
    (fun x _ => hu x) (fun x _ => hv x) hu' hv'
  change (∫ x : ℝ in 0..2 * Real.pi, ((Real.pi - x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ))) = _
  rw [show (∫ x : ℝ in 0..2 * Real.pi, ((Real.pi - x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ))) = _ by
        simpa only using hparts]
  have hcexp : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    dsimp [c]
    rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hv0 : v 0 = 1 / c := by simp [v]
  have hv2 : v (2 * Real.pi) = 1 / c := by
    change Complex.exp (c * (((2 * Real.pi : ℝ) : ℂ))) / c = 1 / c; rw [hcexp]
  have hvint : (∫ x : ℝ in 0..2 * Real.pi, v x) = 0 := by
    simp only [v, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const c⁻¹
      (fun x : ℝ => Complex.exp (c * (x : ℂ))), integral_exp_mul_complex hc, hcexp]; simp
  have hterm : (∫ x : ℝ in 0..2 * Real.pi, (-1 : ℂ) * v x) = 0 := by
    rw [intervalIntegral.integral_const_mul (-1 : ℂ) v, hvint, mul_zero]
  rw [hv0, hv2, hterm, sub_zero]; dsimp [c]; field_simp; rw [Complex.I_sq]; push_cast; ring_nf

private lemma integral_sawtooth_cexp_all (k : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then 0 else 2 * Real.pi * Complex.I / (k : ℂ) := by
  by_cases hk : k = 0
  · subst k; simp; simp_rw [← Complex.ofReal_sub]; rw [intervalIntegral.integral_ofReal]; norm_cast
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => Real.pi) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable 0 (2 * Real.pi))
      (continuous_id.intervalIntegrable 0 (2 * Real.pi))]; simp; ring_nf
  · simpa only [hk, if_false] using integral_sawtooth_cexp k hk

private lemma integral_sawtooth_conj_fourier_mul_fourier (a b : ℂ) (n m : ℤ) :
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) *
        (conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))))) =
      if n = m then 0 else
        2 * Real.pi * Complex.I * (conj a * b / ((m - n : ℤ) : ℂ)) := by
  have hfourier : ∀ x : ℝ,
      conj (a * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) := by
    intro x; rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, conj_I, map_intCast, conj_ofReal, neg_mul]
    rw [show (conj a * Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))) *
          (b * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (conj a * b) * (Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) by ring, ← Complex.exp_add]
    congr 1; push_cast; ring_nf
  simp_rw [hfourier]
  calc
    (∫ x : ℝ in 0..2 * Real.pi,
      ((Real.pi - x : ℝ) : ℂ) * ((conj a * b) *
        Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)))) =
        ∫ x : ℝ in 0..2 * Real.pi, (conj a * b) *
          (((Real.pi - x : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ))) := by
      apply intervalIntegral.integral_congr; intro x _hx; ring
    _ = (conj a * b) * (∫ x : ℝ in 0..2 * Real.pi,
        ((Real.pi - x : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ))) :=
      intervalIntegral.integral_const_mul (conj a * b) _
    _ = _ := by
      rw [integral_sawtooth_cexp_all]
      by_cases hnm : n = m
      · simp [hnm]
      · have hsub : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
        simp only [hnm, if_false, hsub]; ring

private theorem hilbertForm_norm_le (s : Finset ℤ) (a b : ℤ → ℂ) :
    ‖∑ m ∈ s, ∑ n ∈ s,
      if n = m then (0 : ℂ) else conj (a n) * b m / ((m - n : ℤ) : ℂ)‖ ≤
      Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
  let trigA : ℝ → ℂ := fun x => ∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))
  let trigB : ℝ → ℂ := fun x => ∑ n ∈ s, b n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))
  let H : ℂ := ∑ m ∈ s, ∑ n ∈ s,
    if n = m then (0 : ℂ) else conj (a n) * b m / ((m - n : ℤ) : ℂ)
  let F : ℝ → ℂ := fun x => ((Real.pi - x : ℝ) : ℂ) * (conj (trigA x) * trigB x)
  let G : ℝ → ℝ := fun x => Real.pi * (‖trigA x‖ ^ 2 + ‖trigB x‖ ^ 2)
  have htwoPi : 0 ≤ 2 * Real.pi := by positivity
  have haCont : Continuous trigA := by dsimp [trigA]; fun_prop
  have hbCont : Continuous trigB := by dsimp [trigB]; fun_prop
  have hFcont : Continuous F := by dsimp [F]; fun_prop (disch := aesop)
  have hGcont : Continuous G := by dsimp [G]; fun_prop (disch := aesop)
  have hIdent : (∫ x : ℝ in 0..2 * Real.pi, F x) = 2 * Real.pi * Complex.I * H := by
    have hexpand : ∀ x : ℝ, F x = ∑ m ∈ s, ∑ n ∈ s,
        ((Real.pi - x : ℝ) : ℂ) *
          (conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            (b m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) := by
      intro x; dsimp [F, trigA, trigB]; simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hexpand]; rw [intervalIntegral.integral_finsetSum]
    · calc
        (∑ m ∈ s, ∫ x : ℝ in 0..2 * Real.pi, ∑ n ∈ s,
            ((Real.pi - x : ℝ) : ℂ) *
              (conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
                (b m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))))) =
            ∑ m ∈ s, ∑ n ∈ s, ∫ x : ℝ in 0..2 * Real.pi,
              ((Real.pi - x : ℝ) : ℂ) *
                (conj (a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
                  (b m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) := by
          apply Finset.sum_congr rfl; intro m _hm
          exact intervalIntegral.integral_finsetSum (fun n _hn => by
            apply Continuous.intervalIntegrable; fun_prop)
        _ = 2 * Real.pi * Complex.I * H := by
          simp_rw [integral_sawtooth_conj_fourier_mul_fourier]
          dsimp [H]; simp only [Finset.mul_sum, mul_ite, mul_zero]
    · intro m _hm; apply Continuous.intervalIntegrable; fun_prop
  have hNormIntegral : ‖∫ x : ℝ in 0..2 * Real.pi, F x‖ ≤ ∫ x : ℝ in 0..2 * Real.pi, ‖F x‖ :=
    intervalIntegral.norm_integral_le_integral_norm htwoPi
  have hPointwiseIntegral : (∫ x : ℝ in 0..2 * Real.pi, ‖F x‖) ≤ ∫ x : ℝ in 0..2 * Real.pi, G x := by
    apply intervalIntegral.integral_mono_on htwoPi
      (hFcont.norm.intervalIntegrable 0 (2 * Real.pi))
      (hGcont.intervalIntegrable 0 (2 * Real.pi))
    intro x hx
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hw : |Real.pi - x| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have huv : ‖trigA x‖ * ‖trigB x‖ ≤ ‖trigA x‖ ^ 2 + ‖trigB x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖trigA x‖ - ‖trigB x‖)]
    dsimp [F, G]
    calc
      ‖((Real.pi - x : ℝ) : ℂ) * (conj (trigA x) * trigB x)‖ =
          |Real.pi - x| * (‖trigA x‖ * ‖trigB x‖) := by
        simp only [norm_mul, norm_conj, norm_real, Real.norm_eq_abs]
      _ ≤ Real.pi * (‖trigA x‖ * ‖trigB x‖) :=
        mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ Real.pi * (‖trigA x‖ ^ 2 + ‖trigB x‖ ^ 2) := mul_le_mul_of_nonneg_left huv hpi
  have hGIntegral : (∫ x : ℝ in 0..2 * Real.pi, G x) =
      2 * Real.pi * Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
    dsimp [G]
    have haInt : IntervalIntegrable (fun x : ℝ => ‖trigA x‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.pow haCont.norm 2).intervalIntegrable 0 (2 * Real.pi)
    have hbInt : IntervalIntegrable (fun x : ℝ => ‖trigB x‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.pow hbCont.norm 2).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add haInt hbInt]
    dsimp [trigA, trigB]; rw [integral_norm_sq_trigPoly, integral_norm_sq_trigPoly]; ring
  have hScaled : 2 * Real.pi * ‖H‖ ≤
      2 * Real.pi * Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
    calc
      2 * Real.pi * ‖H‖ = ‖∫ x : ℝ in 0..2 * Real.pi, F x‖ := by
        rw [hIdent]; simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_I]
        have hnormTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [hnormTwo, abs_of_pos Real.pi_pos]; ring
      _ ≤ ∫ x : ℝ in 0..2 * Real.pi, ‖F x‖ := hNormIntegral
      _ ≤ ∫ x : ℝ in 0..2 * Real.pi, G x := hPointwiseIntegral
      _ = _ := hGIntegral
  have hpiPos : 0 < Real.pi := Real.pi_pos
  dsimp [H] at hScaled; nlinarith

private theorem nat_hilbertForm_norm_le (s : Finset ℕ) (a b : ℕ → ℂ) :
    ‖∑ m ∈ s, ∑ n ∈ s, if n = m then (0 : ℂ) else
        conj (a n) * b m / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)‖ ≤
      Real.pi * ((∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖b n‖ ^ 2) := by
  let sz : Finset ℤ := s.image (fun n : ℕ => (n : ℤ))
  let az : ℤ → ℂ := fun z => if 0 ≤ z then a z.toNat else 0
  let bz : ℤ → ℂ := fun z => if 0 ≤ z then b z.toNat else 0
  simpa [sz, az, bz] using hilbertForm_norm_le sz az bz

private lemma abs_inv_log_sub_sub_div_le_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    |(Real.log y - Real.log x)⁻¹ - x / (y - x)| ≤ 1 := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · let d := y - x
    have hd : 0 < d := sub_pos.mpr hlt
    have hr : 0 < y / x := div_pos hy hx
    have hlog : Real.log y - Real.log x = Real.log (y / x) := by rw [Real.log_div hy.ne' hx.ne']
    have hLpos : 0 < Real.log (y / x) := Real.log_pos ((one_lt_div hx).2 hlt)
    have hLower : d / y ≤ Real.log (y / x) := by
      have := Real.one_sub_inv_le_log_of_pos hr; dsimp [d]; convert this using 1; field_simp
    have hUpper : Real.log (y / x) ≤ d / x := by
      have := Real.log_le_sub_one_of_pos hr; dsimp [d]; convert this using 1; field_simp
    have hInvLower : x / d ≤ (Real.log (y / x))⁻¹ := by
      rw [← inv_div]; exact inv_anti₀ hLpos hUpper
    have hInvUpper : (Real.log (y / x))⁻¹ ≤ y / d := by
      exact (inv_anti₀ (div_pos hd hy) hLower).trans_eq (inv_div d y)
    rw [hlog, abs_le]
    have hyd : y / d = x / d + 1 := by
      rw [show (1 : ℝ) = d / d from (div_self hd.ne').symm, ← add_div]; dsimp [d]; ring
    constructor <;> linarith
  · let d := x - y
    have hd : 0 < d := sub_pos.mpr hgt
    have hr : 0 < x / y := div_pos hx hy
    have hlog : Real.log y - Real.log x = -Real.log (x / y) := by
      rw [Real.log_div hx.ne' hy.ne']; ring
    have hLpos : 0 < Real.log (x / y) := Real.log_pos ((one_lt_div hy).2 hgt)
    have hLower : d / x ≤ Real.log (x / y) := by
      have := Real.one_sub_inv_le_log_of_pos hr; dsimp [d]; convert this using 1; field_simp
    have hUpper : Real.log (x / y) ≤ d / y := by
      have := Real.log_le_sub_one_of_pos hr; dsimp [d]; convert this using 1; field_simp
    have hInvLower : y / d ≤ (Real.log (x / y))⁻¹ := by
      rw [← inv_div]; exact inv_anti₀ hLpos hUpper
    have hInvUpper : (Real.log (x / y))⁻¹ ≤ x / d :=
      (inv_anti₀ (div_pos hd hx) hLower).trans_eq (inv_div d x)
    have hyx : y - x = -d := by dsimp [d]; ring
    have hxd : x / d = y / d + 1 := by
      rw [show (1 : ℝ) = d / d from (div_self hd.ne').symm, ← add_div]; dsimp [d]; ring
    rw [hlog, inv_neg, hyx, div_neg, abs_le]
    constructor <;> linarith

private lemma norm_complex_log_kernel_error_le_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≠ m) :
    ‖(((Real.log m - Real.log n)⁻¹ : ℝ) : ℂ) -
        (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)‖ ≤ 1 := by
  have hreal := abs_inv_log_sub_sub_div_le_one
    (show (0 : ℝ) < n by exact_mod_cast hn)
    (show (0 : ℝ) < m by exact_mod_cast hm) (by exact_mod_cast hnm)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_intCast, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  norm_cast at hreal ⊢

private theorem logHilbertQuad_norm_le (N : ℕ) (a : ℕ → ℂ) (hN : 0 < N) :
    ‖∑ m ∈ Finset.Ioc N (2 * N), ∑ n ∈ Finset.Ioc N (2 * N),
      if n = m then (0 : ℂ) else
        conj (a n) * a m / (((Real.log m - Real.log n : ℝ) : ℂ))‖ ≤
      (5 * Real.pi + 1) * (N : ℝ) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  let s := Finset.Ioc N (2 * N)
  let mainQ : ℂ := ∑ m ∈ s, ∑ n ∈ s,
    if n = m then 0 else conj (a n) * a m * (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)
  let errQ : ℂ := ∑ m ∈ s, ∑ n ∈ s,
    if n = m then 0 else conj (a n) * a m *
      (((((Real.log m - Real.log n)⁻¹ : ℝ) : ℂ)) - (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ))
  have hSplit :
      (∑ m ∈ s, ∑ n ∈ s, if n = m then (0 : ℂ) else
        conj (a n) * a m / (((Real.log m - Real.log n : ℝ) : ℂ))) = mainQ + errQ := by
    dsimp [mainQ, errQ]; simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _hm; apply Finset.sum_congr rfl; intro n _hn
    by_cases hnm : n = m
    · simp [hnm]
    · simp only [hnm, if_false, div_eq_mul_inv, ← Complex.ofReal_inv]; ring
  have hErr : ‖errQ‖ ≤ (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    have hterm : ∀ m ∈ s, ∀ n ∈ s,
        ‖if n = m then (0 : ℂ) else conj (a n) * a m *
          (((((Real.log m - Real.log n)⁻¹ : ℝ) : ℂ)) - (n : ℂ) / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ))‖ ≤
          ‖a n‖ * ‖a m‖ := by
      intro m hm n hn
      by_cases hnm : n = m
      · simp [hnm, mul_nonneg]
      · simp only [hnm, if_false, norm_mul, norm_conj]
        have hk := norm_complex_log_kernel_error_le_one
          (lt_trans hN (Finset.mem_Ioc.mp hn).1) (lt_trans hN (Finset.mem_Ioc.mp hm).1) hnm
        exact (mul_le_mul_of_nonneg_left hk
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_one _)
    calc
      ‖errQ‖ ≤ ∑ m ∈ s, ∑ n ∈ s, ‖a n‖ * ‖a m‖ :=
        norm_sum_le_of_le s (fun m hm => norm_sum_le_of_le s (fun n hn => hterm m hm n hn))
      _ = (∑ n ∈ s, ‖a n‖) ^ 2 := by rw [pow_two]; simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (s.card : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := sum_sq_le_card_mul_sum_sq s (fun n => ‖a n‖)
      _ = (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
        have hcard : s.card = N := by dsimp [s]; simp; omega
        rw [hcard]
  let sc : ℕ → ℂ := fun n => (n : ℂ) / (N : ℂ) * a n
  have hMain : ‖mainQ‖ ≤ (5 * Real.pi) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    let H : ℂ := ∑ m ∈ s, ∑ n ∈ s,
      if n = m then 0 else conj (sc n) * a m / (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)
    have hEq : mainQ = (N : ℂ) * H := by
      dsimp [mainQ, H, sc]; simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _hm; apply Finset.sum_congr rfl; intro n _hn
      by_cases hnm : n = m
      · simp [hnm]
      · simp only [hnm, if_false, map_mul, map_div₀, map_natCast]
        have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
    have hHilbert := nat_hilbertForm_norm_le s sc a
    have hScL2 : (∑ n ∈ s, ‖sc n‖ ^ 2) ≤ 4 * ∑ n ∈ s, ‖a n‖ ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro n hn
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      have hnUpper : (n : ℝ) ≤ 2 * N := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
      have hratio : (n : ℝ) / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ hNR]; nlinarith
      have hratioNonneg : 0 ≤ (n : ℝ) / (N : ℝ) := by positivity
      have hnormRatio : ‖(n : ℂ) / (N : ℂ)‖ = (n : ℝ) / (N : ℝ) := by
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      dsimp [sc]; rw [norm_mul, hnormRatio]
      have hrsq : ((n : ℝ) / (N : ℝ)) ^ 2 ≤ 4 := by nlinarith
      calc
        ((n : ℝ) / (N : ℝ) * ‖a n‖) ^ 2 = ((n : ℝ) / (N : ℝ)) ^ 2 * ‖a n‖ ^ 2 := by ring
        _ ≤ 4 * ‖a n‖ ^ 2 := mul_le_mul_of_nonneg_right hrsq (sq_nonneg _)
    have hH : ‖H‖ ≤ 5 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2 := by
      calc
        ‖H‖ ≤ Real.pi * ((∑ n ∈ s, ‖sc n‖ ^ 2) + ∑ n ∈ s, ‖a n‖ ^ 2) := hHilbert
        _ ≤ Real.pi * (4 * (∑ n ∈ s, ‖a n‖ ^ 2) + ∑ n ∈ s, ‖a n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hScL2 le_rfl) Real.pi_pos.le
        _ = 5 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2 := by ring
    rw [hEq, norm_mul, Complex.norm_natCast]
    calc
      (N : ℝ) * ‖H‖ ≤ (N : ℝ) * (5 * Real.pi * ∑ n ∈ s, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg N)
      _ = (5 * Real.pi) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by ring
  change ‖∑ m ∈ s, ∑ n ∈ s, _‖ ≤ _
  rw [hSplit]
  calc
    ‖mainQ + errQ‖ ≤ ‖mainQ‖ + ‖errQ‖ := norm_add_le _ _
    _ ≤ (5 * Real.pi) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 + (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 :=
      add_le_add hMain hErr
    _ = (5 * Real.pi + 1) * (N : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by ring

private lemma integral_conj_dirichlet_term_mul_dirichlet_term
    (T : ℝ) (a : ℕ → ℂ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∫ t : ℝ in 0..T,
      conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
        (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ))))) =
      if n = m then (T : ℂ) * (conj (a n) * a n) else
        Complex.I *
          (conj (a n * Complex.exp (-(Complex.I * (T : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (T : ℂ) * (Real.log m : ℂ)))) -
              conj (a n) * a m) /
            ((Real.log m - Real.log n : ℝ) : ℂ) := by
  by_cases hnm : n = m
  · subst m; simp only [if_pos]
    have hpoint : ∀ t : ℝ,
        conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
          (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) =
        conj (a n) * a n := by
      intro t; rw [map_mul, ← Complex.exp_conj]
      simp only [map_neg, map_mul, conj_I, conj_ofReal]
      rw [show -(-Complex.I * (t : ℂ) * (Real.log n : ℂ)) =
          Complex.I * (t : ℂ) * (Real.log n : ℂ) by ring,
        show conj (a n) * Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
          (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) =
          (conj (a n) * a n) * (Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) by ring,
        show Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) = 1 by
          rw [← Complex.exp_add]; simp]; simp
    simp_rw [hpoint]; rw [intervalIntegral.integral_const, sub_zero]; exact Complex.real_smul
  · simp only [if_neg hnm]
    have hlogne : Real.log n - Real.log m ≠ 0 := by
      rw [sub_ne_zero]; exact ne_of_apply_ne Real.exp (by
        simpa [Real.exp_log (show (0 : ℝ) < n by exact_mod_cast hn),
          Real.exp_log (show (0 : ℝ) < m by exact_mod_cast hm)] using hnm)
    let c : ℂ := Complex.I * ((Real.log n - Real.log m : ℝ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hlogne)
    have hpoint : ∀ t : ℝ,
        conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
          (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) =
        (conj (a n) * a m) * Complex.exp (c * (t : ℂ)) := by
      intro t; rw [map_mul, ← Complex.exp_conj]
      simp only [map_neg, map_mul, conj_I, conj_ofReal]
      rw [show -(-Complex.I * (t : ℂ) * (Real.log n : ℂ)) =
          Complex.I * (t : ℂ) * (Real.log n : ℂ) by ring,
        show conj (a n) * Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
          (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) =
          (conj (a n) * a m) * (Complex.exp (Complex.I * (t : ℂ) * (Real.log n : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) by ring, ← Complex.exp_add]
      congr 1; dsimp [c]; push_cast; ring_nf
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const_mul (conj (a n) * a m), integral_exp_mul_complex hc]
    dsimp [c]; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show (((Real.log m - Real.log n : ℝ) : ℂ)) =
        -(((Real.log n - Real.log m : ℝ) : ℂ)) by push_cast; ring, div_neg]
    have hdC : (((Real.log n - Real.log m : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hlogne
    field_simp [hdC, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

private theorem integral_norm_sq_dirichletTime_le (N : ℕ) (T : ℝ) (a : ℕ → ℂ)
    (hN : 0 < N) (hT : 0 ≤ T) :
    (∫ t : ℝ in 0..T,
      ‖∑ n ∈ Finset.Ioc N (2 * N),
        a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))‖ ^ 2) ≤
      (T + 2 * (5 * Real.pi + 1) * (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  let s := Finset.Ioc N (2 * N)
  let dirT : ℝ → ℂ := fun t =>
    ∑ n ∈ s, a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))
  let tw : ℕ → ℂ := fun n =>
    a n * Complex.exp (-(Complex.I * (T : ℂ) * (Real.log n : ℂ)))
  let quad : (ℕ → ℂ) → ℂ := fun c =>
    ∑ m ∈ s, ∑ n ∈ s, if n = m then 0 else conj (c n) * c m / (((Real.log m - Real.log n : ℝ) : ℂ))
  let S : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hcast : (((∫ t : ℝ in 0..T, ‖dirT t‖ ^ 2) : ℝ) : ℂ) =
      (T : ℂ) * (∑ n ∈ s, conj (a n) * a n) + Complex.I * (quad tw - quad a) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpoint : ∀ t : ℝ, ((‖dirT t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s,
          conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) := by
      intro t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      dsimp [dirT]; simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hpoint]; rw [intervalIntegral.integral_finsetSum]
    · rw [show (∑ m ∈ s, ∫ t : ℝ in 0..T, ∑ n ∈ s,
          conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ))))) =
          ∑ m ∈ s, ∑ n ∈ s, ∫ t : ℝ in 0..T,
            conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
              (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ)))) by
        apply Finset.sum_congr rfl; intro m _hm
        exact intervalIntegral.integral_finsetSum (fun n _hn => by
          apply Continuous.intervalIntegrable; fun_prop)]
      rw [show (∑ m ∈ s, ∑ n ∈ s, ∫ t : ℝ in 0..T,
          conj (a n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) *
            (a m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log m : ℂ))))) =
          ∑ m ∈ s, ∑ n ∈ s, (
            (if n = m then (T : ℂ) * (conj (a n) * a n) else 0) +
            (if n = m then 0 else Complex.I * (conj (tw n) * tw m) /
              ((Real.log m - Real.log n : ℝ) : ℂ)) -
            (if n = m then 0 else Complex.I * (conj (a n) * a m) /
              ((Real.log m - Real.log n : ℝ) : ℂ))) by
        apply Finset.sum_congr rfl; intro m hm; apply Finset.sum_congr rfl; intro n hn
        rw [integral_conj_dirichlet_term_mul_dirichlet_term T a
          (lt_trans hN (Finset.mem_Ioc.mp hn).1) (lt_trans hN (Finset.mem_Ioc.mp hm).1)]
        dsimp [tw]
        by_cases hnm : n = m
        · simp [hnm]
        · simp [hnm]; ring]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, quad, Finset.mul_sum, mul_sub]
      have hdiag : (∑ m ∈ s, ∑ n ∈ s, if n = m then (T : ℂ) * (conj (a n) * a n) else 0) =
          ∑ m ∈ s, (T : ℂ) * (conj (a m) * a m) := by
        apply Finset.sum_congr rfl; intro m hm
        calc
          (∑ n ∈ s, if n = m then (T : ℂ) * (conj (a n) * a n) else 0) =
              ∑ n ∈ s, if n = m then (T : ℂ) * (conj (a m) * a m) else 0 := by
            apply Finset.sum_congr rfl; intro n _hn; by_cases hnm : n = m <;> simp [hnm]
          _ = (T : ℂ) * (conj (a m) * a m) := by simp [hm]
      rw [hdiag]; simp only [mul_ite]; ring_nf
    · intro m _hm; apply Continuous.intervalIntegrable; fun_prop
  have hdiag : ‖(T : ℂ) * ∑ n ∈ s, conj (a n) * a n‖ = T * S := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]
    have hsum : (∑ n ∈ s, conj (a n) * a n) = (S : ℂ) := by
      dsimp [S]; push_cast; apply Finset.sum_congr rfl; intro n _hn
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      exact map_pow Complex.ofRealHom ‖a n‖ 2
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS]
  have htwist : ∑ n ∈ s, ‖tw n‖ ^ 2 = S := by
    dsimp [S, tw]; apply Finset.sum_congr rfl; intro n _hn; rw [norm_mul, Complex.norm_exp]
    have hre : (-(Complex.I * (T : ℂ) * (Real.log n : ℂ))).re = 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre, Real.exp_zero, mul_one]
  have hoff : ‖Complex.I * (quad tw - quad a)‖ ≤ 2 * (5 * Real.pi + 1) * (N : ℝ) * S := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc
      ‖quad tw - quad a‖ ≤ ‖quad tw‖ + ‖quad a‖ := norm_sub_le _ _
      _ ≤ (5 * Real.pi + 1) * (N : ℝ) * S + (5 * Real.pi + 1) * (N : ℝ) * S :=
        add_le_add (by simpa [quad, s, htwist] using logHilbertQuad_norm_le N tw hN)
          (by simpa [quad, s, S] using logHilbertQuad_norm_le N a hN)
      _ = 2 * (5 * Real.pi + 1) * (N : ℝ) * S := by ring
  let L : ℝ := ∫ t : ℝ in 0..T, ‖dirT t‖ ^ 2
  change L ≤ (T + 2 * (5 * Real.pi + 1) * (N : ℝ)) * S
  calc
    L ≤ |L| := le_abs_self L
    _ = ‖(L : ℂ)‖ := (Complex.norm_real L).symm
    _ = ‖(T : ℂ) * (∑ n ∈ s, conj (a n) * a n) + Complex.I * (quad tw - quad a)‖ := by
      dsimp [L]; rw [hcast]
    _ ≤ ‖(T : ℂ) * ∑ n ∈ s, conj (a n) * a n‖ + ‖Complex.I * (quad tw - quad a)‖ := norm_add_le _ _
    _ ≤ T * S + 2 * (5 * Real.pi + 1) * (N : ℝ) * S := add_le_add (le_of_eq hdiag) hoff
    _ = (T + 2 * (5 * Real.pi + 1) * (N : ℝ)) * S := by ring

private lemma local_sample_le_energy (g : ℝ → ℂ) (t : ℝ)
    (hg : Differentiable ℝ g) (hgd : Continuous (deriv g)) :
    ‖g t‖ ^ 2 ≤ ∫ x : ℝ in t..t + 1, 2 * ‖g x‖ ^ 2 + ‖deriv g x‖ ^ 2 := by
  let h : ℝ → ℝ := fun x => ‖g x‖ ^ 2
  let q : ℝ → ℝ := fun x => ‖g x‖ ^ 2 + ‖deriv g x‖ ^ 2
  have hhCont : Continuous h := hg.continuous.norm.pow 2
  have hqCont : Continuous q := hg.continuous.norm.pow 2 |>.add (hgd.norm.pow 2)
  have hderivBound : ∀ y : ℝ, ‖deriv h y‖ ≤ q y := by
    intro y
    have hy := (hg y).hasDerivAt.norm_sq
    rw [hy.deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hinner : |inner ℝ (g y) (deriv g y)| ≤ ‖g y‖ * ‖deriv g y‖ := abs_real_inner_le_norm _ _
    dsimp [q]
    calc
      2 * |inner ℝ (g y) (deriv g y)| ≤ 2 * (‖g y‖ * ‖deriv g y‖) :=
        mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ ≤ ‖g y‖ ^ 2 + ‖deriv g y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖g y‖ - ‖deriv g y‖)]
  have hpoint : ∀ x ∈ Set.Icc t (t + 1), h t ≤ h x + ∫ y : ℝ in t..t + 1, q y := by
    intro x hx
    have htx : t ≤ x := hx.1
    have hdist : ‖h x - h t‖ ≤ ∫ y : ℝ in t..x, q y := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le htx hhCont.continuousOn
      · intro y _hy; exact (hg y).hasDerivAt.norm_sq.differentiableAt.differentiableWithinAt
      · exact Filter.Eventually.of_forall fun y _hy => hderivBound y
      · exact hqCont.intervalIntegrable (μ := MeasureTheory.volume) t x
    have hmono : (∫ y : ℝ in t..x, q y) ≤ ∫ y : ℝ in t..t + 1, q y := by
      apply intervalIntegral.integral_mono_interval le_rfl htx hx.2
      · exact Filter.Eventually.of_forall fun y => by change 0 ≤ q y; dsimp [q]; positivity
      · exact hqCont.intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)
    have hbasic : h t ≤ h x + ‖h x - h t‖ := by
      rw [Real.norm_eq_abs]; linarith [neg_le_abs (h x - h t)]
    exact hbasic.trans (by simpa [add_comm] using add_le_add_left (hdist.trans hmono) (h x))
  let Q : ℝ := ∫ y : ℝ in t..t + 1, q y
  have hfInt : IntervalIntegrable (fun _ : ℝ => h t) MeasureTheory.volume t (t + 1) :=
    continuous_const.intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)
  have hgInt : IntervalIntegrable (fun x => h x + Q) MeasureTheory.volume t (t + 1) :=
    (hhCont.add continuous_const).intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)
  have hmonoInt := intervalIntegral.integral_mono_on (show t ≤ t + 1 by linarith)
    hfInt hgInt (by simpa [Q] using hpoint)
  dsimp [h] at hmonoInt ⊢
  rw [intervalIntegral.integral_const] at hmonoInt
  norm_num at hmonoInt; dsimp [Q, q] at hmonoInt
  refine hmonoInt.trans_eq ?_
  have hgSqInt : IntervalIntegrable (fun x : ℝ => ‖g x‖ ^ 2) MeasureTheory.volume t (t + 1) :=
    (Continuous.pow hg.continuous.norm 2).intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)
  have hgdSqInt : IntervalIntegrable (fun x : ℝ => ‖deriv g x‖ ^ 2) MeasureTheory.volume t (t + 1) :=
    (Continuous.pow hgd.norm 2).intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)
  rw [intervalIntegral.integral_add hgSqInt
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)),
    intervalIntegral.integral_const]
  norm_num
  rw [intervalIntegral.integral_add hgSqInt hgdSqInt, ← add_assoc,
    ← intervalIntegral.integral_add hgSqInt hgSqInt,
    ← intervalIntegral.integral_add (hgSqInt.add hgSqInt) hgdSqInt]
  congr 1; funext x; ring_nf

private lemma sum_local_intervalIntegrals_le (T : ℝ) (W : Finset ℝ) (q : ℝ → ℝ)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y)
    (hBase : ∀ x ∈ W, 0 ≤ x ∧ x ≤ T)
    (hT : 0 ≤ T) (hqCont : Continuous q) (hqNonneg : ∀ x, 0 ≤ q x) :
    (∑ t ∈ W, ∫ x : ℝ in t..t + 1, q x) ≤ ∫ x : ℝ in 0..T + 1, q x := by
  let A : ℝ → Set ℝ := fun t => Set.Ioc t (t + 1)
  have hPair : Set.Pairwise (↑W : Set ℝ) (Function.onFun Disjoint A) := by
    intro x hx y hy hxy
    change Disjoint (A x) (A y); rw [Set.disjoint_left]; intro z hzx hzy
    have hdist := hSep x hx y hy hxy; rw [Real.dist_eq] at hdist
    rcases lt_or_gt_of_ne hxy with hxylt | hyxlt
    · rw [abs_of_nonpos (sub_nonpos.mpr hxylt.le)] at hdist
      linarith [hzx.2, hzy.1, hdist]
    · rw [abs_of_nonneg (sub_nonneg.mpr hyxlt.le)] at hdist
      linarith [hzy.2, hzx.1, hdist]
  have hUnionSubset : (⋃ t ∈ W, A t) ⊆ Set.Ioc 0 (T + 1) := by
    intro z hz; rw [Set.mem_iUnion] at hz; obtain ⟨t, hz⟩ := hz
    rw [Set.mem_iUnion] at hz; obtain ⟨htW, hzt⟩ := hz
    exact ⟨lt_of_le_of_lt (hBase t htW).1 hzt.1, by linarith [hzt.2, (hBase t htW).2]⟩
  have hUnionEq : (∫ x in ⋃ t ∈ W, A t, q x) = ∑ t ∈ W, ∫ x in A t, q x := by
    apply MeasureTheory.integral_biUnion_finset W
    · intro _ _; exact measurableSet_Ioc
    · exact hPair
    · intro t _; exact (hqCont.intervalIntegrable (μ := MeasureTheory.volume) t (t + 1)).1
  have hMono : (∫ x in ⋃ t ∈ W, A t, q x) ≤ ∫ x in Set.Ioc 0 (T + 1), q x := by
    apply MeasureTheory.setIntegral_mono_set
    · exact (hqCont.intervalIntegrable (μ := MeasureTheory.volume) 0 (T + 1)).1
    · exact Filter.Eventually.of_forall hqNonneg
    · exact hUnionSubset.eventuallyLE
  rw [hUnionEq] at hMono
  calc
    (∑ t ∈ W, ∫ x : ℝ in t..t + 1, q x) = ∑ t ∈ W, ∫ x in A t, q x :=
      Finset.sum_congr rfl fun t _ => intervalIntegral.integral_of_le (by linarith)
    _ ≤ ∫ x in Set.Ioc 0 (T + 1), q x := hMono
    _ = ∫ x : ℝ in 0..T + 1, q x := (intervalIntegral.integral_of_le (by linarith)).symm

private lemma abs_log_ratio_le_one (N n : ℕ) (hN : 0 < N) (hn : n ∈ Finset.Ioc N (2 * N)) :
    |Real.log N - Real.log n| ≤ 1 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_trans hN (Finset.mem_Ioc.mp hn).1)
  have hlogNn : Real.log N ≤ Real.log n :=
    Real.log_le_log hNR (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le)
  have hlogn2N : Real.log n ≤ Real.log (2 * N) :=
    Real.log_le_log hnR (by exact_mod_cast (Finset.mem_Ioc.mp hn).2)
  have hlogTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num); norm_num at h ⊢; exact h
  rw [abs_of_nonpos (sub_nonpos.mpr hlogNn)]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by exact_mod_cast hN.ne')] at hlogn2N
  linarith

private lemma nat_cpow_neg_mul_I_eq (n : ℕ) (t : ℝ) (hn : 0 < n) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.natCast_log]
  congr 1; ring

private theorem montgomery_mean_value_estimate (N : ℕ) (T : ℝ) (W : Finset ℝ) (a : ℕ → ℂ)
    (hN : 0 < N) (hT : 1 ≤ T)
    (hSep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y)
    (hBase : ∀ x ∈ W, 0 ≤ x ∧ x ≤ T) :
    (∑ t ∈ W, ‖∑ n ∈ Finset.Ioc N (2 * N),
      a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
      (3 * (2 + 2 * (5 * Real.pi + 1))) * (T + (N : ℝ)) *
        ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  let cDir : (ℕ → ℂ) → ℝ → ℂ := fun c t =>
    ∑ n ∈ Finset.Ioc N (2 * N),
      c n * Complex.exp (Complex.I * (t : ℂ) * ((Real.log N - Real.log n : ℝ) : ℂ))
  let b : ℕ → ℂ := fun n => a n * (Complex.I * ((Real.log N - Real.log n : ℝ) : ℂ))
  let g : ℝ → ℂ := cDir a
  let q : ℝ → ℝ := fun x => 2 * ‖g x‖ ^ 2 + ‖deriv g x‖ ^ 2
  let S : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2
  let K : ℝ := 2 * (5 * Real.pi + 1)
  let U : ℝ := T + 1
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hHasDeriv : ∀ (c : ℕ → ℂ) (t : ℝ),
      HasDerivAt (cDir c) (cDir (fun n => c n * (Complex.I * ((Real.log N - Real.log n : ℝ) : ℂ))) t) t := by
    intro c t; dsimp [cDir]; apply HasDerivAt.fun_sum; intro n _hn
    let α : ℂ := Complex.I * ((Real.log N - Real.log n : ℝ) : ℂ)
    have hexp := (Complex.hasDerivAt_exp (α * (t : ℂ))).comp t
      (((hasDerivAt_id t).ofReal_comp).const_mul α)
    have hfun : (fun x : ℝ => c n * Complex.exp (Complex.I * (x : ℂ) * ((Real.log N - Real.log n : ℝ) : ℂ))) =
        (fun x : ℝ => c n * Complex.exp (α * (x : ℂ))) := by funext y; dsimp [α]; ring_nf
    rw [hfun]; exact (hexp.const_mul (c n)).congr_deriv (by dsimp [α]; ring)
  have hNormCDir : ∀ (c : ℕ → ℂ) (t : ℝ),
      ‖cDir c t‖ = ‖∑ n ∈ Finset.Ioc N (2 * N),
        c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))‖ := by
    intro c t
    have hEq : cDir c t = Complex.exp (Complex.I * (t : ℂ) * (Real.log N : ℂ)) *
        ∑ n ∈ Finset.Ioc N (2 * N), c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ))) := by
      dsimp [cDir]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _hn
      rw [show Complex.exp (Complex.I * (t : ℂ) * (Real.log N : ℂ)) *
          (c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) =
        c n * (Complex.exp (Complex.I * (t : ℂ) * (Real.log N : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (Real.log n : ℂ)))) by ring, ← Complex.exp_add]
      congr 1; push_cast; ring_nf
    rw [hEq, norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (t : ℂ) * (Real.log N : ℂ)).re = 0 := by
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring_nf
    rw [hre, Real.exp_zero, one_mul]
  have hgDiff : Differentiable ℝ g := fun t => (hHasDeriv a t).differentiableAt
  have hgDerivEq : deriv g = cDir b := funext fun t => (hHasDeriv a t).deriv
  have hgdCont : Continuous (deriv g) := by
    rw [hgDerivEq]
    exact (show Differentiable ℝ (cDir b) from fun t => (hHasDeriv b t).differentiableAt).continuous
  have hqCont : Continuous q :=
    ((Continuous.pow hgDiff.continuous.norm 2).const_mul 2).add (Continuous.pow hgdCont.norm 2)
  have hqNonneg : ∀ x, 0 ≤ q x := fun x => by dsimp [q]; positivity
  have hDisjoint := sum_local_intervalIntegrals_le T W q hSep hBase (by linarith) hqCont hqNonneg
  have hMain : (∫ x : ℝ in 0..U, ‖g x‖ ^ 2) ≤ (U + K * (N : ℝ)) * S := by
    dsimp [g, U, K, S]; simp_rw [hNormCDir]
    exact integral_norm_sq_dirichletTime_le N (T + 1) a hN (by linarith)
  have hbL2 : (∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2) ≤ S := by
    dsimp [b, S]; apply Finset.sum_le_sum; intro n hn
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul : ‖a n‖ * |Real.log N - Real.log n| ≤ ‖a n‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (abs_log_ratio_le_one N n hN hn)
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hmul 2
  have hDeriv : (∫ x : ℝ in 0..U, ‖deriv g x‖ ^ 2) ≤ (U + K * (N : ℝ)) * S := by
    have hRaw : (∫ x : ℝ in 0..U, ‖deriv g x‖ ^ 2) ≤
        (U + K * (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2 := by
      rw [hgDerivEq]; dsimp [U, K]; simp_rw [hNormCDir]
      exact integral_norm_sq_dirichletTime_le N (T + 1) b hN (by linarith)
    exact hRaw.trans (mul_le_mul_of_nonneg_left hbL2 (by dsimp [U, K]; positivity))
  have hGlobal : (∫ x : ℝ in 0..U, q x) ≤ 3 * (U + K * (N : ℝ)) * S := by
    dsimp [q]
    have hg2Int : IntervalIntegrable (fun x : ℝ => 2 * ‖g x‖ ^ 2) MeasureTheory.volume 0 U :=
      ((Continuous.pow hgDiff.continuous.norm 2).const_mul 2).intervalIntegrable
        (μ := MeasureTheory.volume) 0 U
    have hgd2Int : IntervalIntegrable (fun x : ℝ => ‖deriv g x‖ ^ 2) MeasureTheory.volume 0 U :=
      (Continuous.pow hgdCont.norm 2).intervalIntegrable
        (μ := MeasureTheory.volume) 0 U
    rw [intervalIntegral.integral_add hg2Int hgd2Int, intervalIntegral.integral_const_mul]
    calc
      2 * (∫ x : ℝ in 0..U, ‖g x‖ ^ 2) + ∫ x : ℝ in 0..U, ‖deriv g x‖ ^ 2 ≤
          2 * ((U + K * (N : ℝ)) * S) + (U + K * (N : ℝ)) * S :=
        add_le_add (mul_le_mul_of_nonneg_left hMain (by norm_num)) hDeriv
      _ = 3 * (U + K * (N : ℝ)) * S := by ring
  have hScale : U + K * (N : ℝ) ≤ (2 + K) * (T + (N : ℝ)) := by
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    dsimp [U, K]; nlinarith [Real.pi_pos]
  calc
    (∑ t ∈ W, ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) =
        ∑ t ∈ W, ‖g t‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro t _ht; dsimp [g]; rw [hNormCDir]; congr 2
      apply Finset.sum_congr rfl; intro n hn
      rw [nat_cpow_neg_mul_I_eq n t (lt_trans hN (Finset.mem_Ioc.mp hn).1)]
    _ ≤ ∑ t ∈ W, ∫ x : ℝ in t..t + 1, q x :=
      Finset.sum_le_sum (fun t _ht => local_sample_le_energy g t hgDiff hgdCont)
    _ ≤ ∫ x : ℝ in 0..T + 1, q x := hDisjoint
    _ ≤ 3 * (U + K * (N : ℝ)) * S := by simpa [U] using hGlobal
    _ ≤ 3 * ((2 + K) * (T + (N : ℝ))) * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (by norm_num)) hS
    _ = (3 * (2 + 2 * (5 * Real.pi + 1))) * (T + (N : ℝ)) *
        ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by dsimp [K, S]; ring

private lemma sum_Icc_one_pow_two_eq (K : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 (2 ^ K), f n =
      f 1 + ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
    have h2 : 2 ^ K ≤ 2 ^ (K + 1) := pow_le_pow_right₀ (by omega) (Nat.le_succ K)
    have hUnion : Finset.Icc 1 (2 ^ K) ∪ Finset.Ioc (2 ^ K) (2 ^ (K + 1)) =
        Finset.Icc 1 (2 ^ (K + 1)) := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hDisj : Disjoint (Finset.Icc 1 (2 ^ K)) (Finset.Ioc (2 ^ K) (2 ^ (K + 1))) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2; omega
    rw [← hUnion, Finset.sum_union hDisj, ih, Finset.sum_range_succ, add_assoc]
    rw [show 2 ^ (K + 1) = 2 * 2 ^ K by rw [pow_succ]; ring]

private lemma harmonic_sum_le (X : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤ 4 * Real.log ((X : ℝ) + 2) := by
  have hInd : ∀ m : ℕ, 1 ≤ m → (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hU : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hNot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
      rw [hU, Finset.sum_insert hNot]
      have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hStep : 1 / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
        have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((m : ℝ) + 1) / (m : ℝ) by positivity)
        rw [inv_div] at h
        have hEq : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by field_simp; ring
        rwa [hEq] at h
      rw [Real.log_div (by positivity) hmPos.ne'] at hStep
      push_cast at ih ⊢
      linarith
  have h1 := hInd X hX
  have hlog3 : (1 : ℝ) ≤ 2 * Real.log 3 := by
    have h : (2 : ℝ) < 3 := by norm_num
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hX3 : (3 : ℝ) ≤ (X : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ X + 2)
  have hlX2 : Real.log 3 ≤ Real.log ((X : ℝ) + 2) := Real.log_le_log (by norm_num) hX3
  have hlXX2 : Real.log (X : ℝ) ≤ Real.log ((X : ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast hX) (by linarith)
  linarith

end

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1.H1 := by
  let CM0 : ℝ := 3 * (2 + 2 * (5 * Real.pi + 1))
  refine ⟨6 * (6 + 24 * CM0), by dsimp [CM0]; positivity, ?_⟩
  intro X T W hX hT hSep hBase
  let K : ℕ := Nat.log 2 X + 1
  have hXlt2K : X < 2 ^ K := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have hXle2K : X ≤ 2 ^ K := hXlt2K.le
  have h2K1_le : 2 ^ (K - 1) ≤ X := by
    dsimp [K]; exact Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hKLog : (K : ℝ) + 1 ≤ 6 * Real.log ((X : ℝ) + 2) := by
    have hKm1 : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have hpow : ((2 ^ (K - 1) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2K1_le
      have hl := Real.log_le_log (by positivity) hpow
      simpa [Real.log_pow] using hl
    have hl2 : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hKsub : (K : ℝ) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by
      have hK1 : 1 ≤ K := by dsimp [K]; omega
      rw [Nat.cast_sub hK1]; norm_num
    have hlog3 : (1 / 2 : ℝ) < Real.log ((X : ℝ) + 2) := by
      have hl2' : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact hl2'.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X + 2)))
    have hlXX2 : Real.log (X : ℝ) ≤ Real.log ((X : ℝ) + 2) :=
      Real.log_le_log (by exact_mod_cast hX) (by linarith)
    nlinarith
  let a (n : ℕ) : ℂ :=
    if n ≤ X then (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ)) else 0
  have hTermEq : ∀ (n : ℕ) (t : ℝ), 1 ≤ n → n ≤ X →
      (ArithmeticFunction.moebius n : ℂ) *
        (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ))) =
      a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    intro n t hn1 hnX
    dsimp [a]; rw [if_pos hnX]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [mul_assoc, ← Complex.cpow_add _ _ hn0]
    congr 2; ring
  have hSumEq : ∀ t : ℝ,
      (∑ n ∈ Finset.Icc 1 X,
        (ArithmeticFunction.moebius n : ℂ) *
          (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) =
      a 1 +
        ∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    intro t
    have hPow := sum_Icc_one_pow_two_eq K (fun n => a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
    simp only [Nat.cast_one, Complex.one_cpow, mul_one] at hPow
    rw [← hPow]
    have hSub : Finset.Icc 1 X ⊆ Finset.Icc 1 (2 ^ K) :=
      Finset.Icc_subset_Icc_right hXle2K
    rw [← Finset.sum_subset hSub]
    · apply Finset.sum_congr rfl; intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩
      exact hTermEq n t hn1 hnX
    · intro n hn hnot
      rcases Finset.mem_Icc.mp hn with ⟨hn1, _⟩
      have hnGt : ¬ n ≤ X := fun hle => hnot (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
      dsimp [a]; rw [if_neg hnGt, zero_mul]
  have ha1Norm : ‖a 1‖ ≤ 1 := by
    dsimp [a]; rw [if_pos hX]; simp
  have hPointCS : ∀ t : ℝ,
      ‖∑ n ∈ Finset.Icc 1 X,
        (ArithmeticFunction.moebius n : ℂ) *
          (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 ≤
      ((K : ℝ) + 1) * (1 + ∑ j ∈ Finset.range K,
        ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) := by
    intro t
    let blk (i : ℕ) : ℝ :=
      if i = K then ‖a 1‖
      else ‖∑ n ∈ Finset.Ioc (2 ^ i) (2 * 2 ^ i), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
    have hTri :
        ‖∑ n ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius n : ℂ) *
            (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ≤
        ∑ i ∈ Finset.range (K + 1), blk i := by
      rw [hSumEq t, Finset.sum_range_succ blk K]
      have h1 : ‖a 1 +
          ∑ j ∈ Finset.range K,
            ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
          ‖a 1‖ +
            ∑ j ∈ Finset.range K,
              ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      refine h1.trans_eq ?_
      have hEqR : ∑ i ∈ Finset.range K, blk i =
          ∑ j ∈ Finset.range K,
            ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
        apply Finset.sum_congr rfl; intro j hj
        dsimp [blk]; rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
      have hEqK : blk K = ‖a 1‖ := by dsimp [blk]; simp
      rw [hEqR, hEqK, add_comm]
    have hSq := (pow_le_pow_left₀ (norm_nonneg _) hTri 2).trans
      (sum_sq_le_card_mul_sum_sq (Finset.range (K + 1)) blk)
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one, Finset.sum_range_succ (fun i => (blk i) ^ 2) K] at hSq
    have hSqR : ∑ i ∈ Finset.range K, (blk i) ^ 2 =
        ∑ j ∈ Finset.range K,
          ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro j hj
      dsimp [blk]; rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
    have hSqK : (blk K) ^ 2 ≤ 1 := by
      dsimp [blk]; rw [if_pos rfl]
      exact (pow_le_pow_left₀ (norm_nonneg _) ha1Norm 2).trans_eq (one_pow 2)
    rw [hSqR] at hSq
    refine hSq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have hWCard : (W.card : ℝ) ≤ 6 * (T + (X : ℝ)) := by
    have hInt1 := sum_local_intervalIntegrals_le (4 * T) W (fun _ => (1 : ℝ)) hSep hBase
      (by linarith) continuous_const (fun _ => zero_le_one)
    have hLHS : (∑ t ∈ W, ∫ _x : ℝ in t..t + 1, (1 : ℝ)) = (W.card : ℝ) := by simp
    have hRHS : (∫ _x : ℝ in 0..4 * T + 1, (1 : ℝ)) = 4 * T + 1 := by simp
    rw [hLHS, hRHS] at hInt1
    have hXPos : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
    linarith
  have haNormSq : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ^ 2 ≤ if n ≤ X then 1 / (n : ℝ) else 0 := by
    intro n hn1
    dsimp [a]
    split_ifs with hnX
    · rw [norm_mul, mul_pow]
      have hmoeb : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      have hmoebSq : ‖(ArithmeticFunction.moebius n : ℂ)‖ ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ (norm_nonneg _) hmoeb 2).trans_eq (one_pow 2)
      have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hcpow : ‖(n : ℂ) ^ (-(1 / 2 : ℂ))‖ ^ 2 = 1 / (n : ℝ) := by
        change ‖((n : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ ^ 2 = 1 / (n : ℝ)
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hnPos]
        have hre : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
        rw [hre, ← Real.rpow_natCast, ← Real.rpow_mul hnPos.le,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, one_div]
      rw [hcpow]
      exact (mul_le_mul_of_nonneg_right hmoebSq (by positivity)).trans_eq (one_mul _)
    · simp
  have hSumBlks :
      ∑ j ∈ Finset.range K,
        ∑ t ∈ W, ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
      24 * CM0 * (T + (X : ℝ)) * Real.log ((X : ℝ) + 2) := by
    have hEach : ∀ j ∈ Finset.range K,
        (∑ t ∈ W, ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
        6 * CM0 * (T + (X : ℝ)) *
          ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (if n ≤ X then (1 : ℝ) / (n : ℝ) else 0) := by
      intro j hj
      have hjPos : 0 < 2 ^ j := pow_pos (by omega) j
      have hMV := montgomery_mean_value_estimate (2 ^ j) (4 * T) W a hjPos (by linarith) hSep hBase
      have h2jX : ((2 ^ j : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
        by_cases hj0 : j = 0
        · subst j; norm_num; have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
          linarith
        · have hjle : j ≤ K - 1 := by dsimp [K] at hj ⊢; have := Finset.mem_range.mp hj; omega
          have hpow : 2 ^ j ≤ X := (pow_le_pow_right₀ (by omega) hjle).trans h2K1_le
          have hpowR : ((2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hpow
          linarith
      have h4T2j : 4 * T + ((2 ^ j : ℕ) : ℝ) ≤ 6 * (T + (X : ℝ)) := by linarith
      have hL2Blk : ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), ‖a n‖ ^ 2 ≤
          ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (if n ≤ X then (1 : ℝ) / (n : ℝ) else 0) := by
        apply Finset.sum_le_sum; intro n hn
        exact haNormSq n (lt_of_le_of_lt (Nat.one_le_pow j 2 (by omega)) (Finset.mem_Ioc.mp hn).1).le
      calc
        _ ≤ CM0 * (4 * T + ((2 ^ j : ℕ) : ℝ)) * ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), ‖a n‖ ^ 2 := hMV
        _ ≤ CM0 * (6 * (T + (X : ℝ))) *
            ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (if n ≤ X then (1 : ℝ) / (n : ℝ) else 0) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left h4T2j (by dsimp [CM0]; positivity))
            hL2Blk (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (by dsimp [CM0]; positivity)
        _ = 6 * CM0 * (T + (X : ℝ)) *
            ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (if n ≤ X then (1 : ℝ) / (n : ℝ) else 0) := by ring
    have hCollapse :
        (∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (if n ≤ X then (1 : ℝ) / (n : ℝ) else 0)) ≤
        ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
      let fR (n : ℕ) : ℝ := if n ≤ X then (1 : ℝ) / (n : ℝ) else 0
      have hIdR : ∑ n ∈ Finset.Icc 1 (2 ^ K), fR n =
          fR 1 + ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), fR n := by
        have hC := congrArg Complex.re (sum_Icc_one_pow_two_eq K (fun n => (fR n : ℂ)))
        simpa only [Complex.add_re, Complex.re_sum, Complex.ofReal_re] using hC
      have hSubEq : ∑ n ∈ Finset.Icc 1 (2 ^ K), fR n = ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hXle2K)]
        · apply Finset.sum_congr rfl; intro n hn
          dsimp [fR]; rw [if_pos (Finset.mem_Icc.mp hn).2]
        · intro n hn hnot
          have hnGt : ¬ n ≤ X := fun hle => hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hle⟩)
          dsimp [fR]; rw [if_neg hnGt]
      have hfR1 : 0 ≤ fR 1 := by dsimp [fR]; rw [if_pos hX]; norm_num
      linarith
    calc
      ∑ j ∈ Finset.range K,
          ∑ t ∈ W, ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
        ≤ ∑ j ∈ Finset.range K, 6 * CM0 * (T + (X : ℝ)) *
            ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (if n ≤ X then (1 : ℝ) / (n : ℝ) else 0) :=
          Finset.sum_le_sum hEach
      _ = 6 * CM0 * (T + (X : ℝ)) *
          ∑ j ∈ Finset.range K,
            ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (if n ≤ X then (1 : ℝ) / (n : ℝ) else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 6 * CM0 * (T + (X : ℝ)) * (4 * Real.log ((X : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (hCollapse.trans (harmonic_sum_le X hX))
            (by dsimp [CM0]; positivity)
      _ = 24 * CM0 * (T + (X : ℝ)) * Real.log ((X : ℝ) + 2) := by ring
  have hLogGt1 : 1 ≤ Real.log ((X : ℝ) + 2) := by
    have hexp1 : Real.exp 1 ≤ (X : ℝ) + 2 := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : (3 : ℝ) ≤ (X : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ X + 2)
      linarith
    simpa using Real.log_le_log (Real.exp_pos 1) hexp1
  have hWCardTight : (W.card : ℝ) ≤ 6 * (T + (X : ℝ)) * Real.log ((X : ℝ) + 2) := by
    have h1 : 6 * (T + (X : ℝ)) ≤ 6 * (T + (X : ℝ)) * Real.log ((X : ℝ) + 2) :=
      le_mul_of_one_le_right (by positivity) hLogGt1
    exact hWCard.trans h1
  calc
    (∑ t ∈ W,
        ‖∑ n ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius n : ℂ) *
            (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2)
      ≤ ∑ t ∈ W, ((K : ℝ) + 1) * (1 + ∑ j ∈ Finset.range K,
          ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) :=
        Finset.sum_le_sum fun t _ => hPointCS t
    _ = ((K : ℝ) + 1) * ((W.card : ℝ) + ∑ j ∈ Finset.range K,
          ∑ t ∈ W, ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
        simp
    _ ≤ (6 * Real.log ((X : ℝ) + 2)) *
          (6 * (T + (X : ℝ)) * Real.log ((X : ℝ) + 2) +
            24 * CM0 * (T + (X : ℝ)) * Real.log ((X : ℝ) + 2)) := by
        refine mul_le_mul hKLog (add_le_add hWCardTight hSumBlks) ?_ (by linarith)
        exact add_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = 6 * (6 + 24 * CM0) * (T + (X : ℝ)) * (Real.log ((X : ℝ) + 2)) ^ 2 := by ring
