import OMAReductions.R_OeisA38098_conjecture1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Step OeisA38098.conjecture1.R1.H2.R1.H3.R1.H3: Schoenfeld's pi - li bound on [2657, 400000]

Claim: `|π ⌊x⌋ - li x| < √x log x / (8π)` for every real `2657 ≤ x ≤ 400000`. This is the third
finite range in Schoenfeld 1976, Corollary 1, whose bound is stated under the Riemann hypothesis;
the finite check here is unconditional, a kernel computation.

Method. `li x = li 2 + ∫₂ˣ dt / log t`.
* `li 2 ≤ 1.0804`: on `[0, 3/10]` the integrand of the principal value is at most `1 + u²`
  (series bounds for `log (1 + u) - log (1 - u)` and `-log (1 - u²)`), on `[3/10, 1]` it is bounded
  on 70 pieces of length `1/100` by monotonicity of both terms; `li 2 ≥ 0` is in the library.
* `∫₂ˣ dt / log t` is bounded on a grid of points `P/64`: `1/log` is convex on `(1, ∞)`, so the
  trapezoid rule is an upper bound and the midpoint rule a lower bound; `log (P/64)` is bounded by
  integer certificates `2^n 64^4096 ≤ P^4096 < 2^(n+1) 64^4096`.
* On each of 566 checkpoint blocks `[a, b]` both `π ⌊x⌋` and `li x` are monotone, so it suffices
  that `π b - li a < B a` and `li b - π a < B a`, with `B a` bounded below through `√a` and `log a`.
  Primality below `633^2` uses `wheel`, the product of the primes below 633 (found by trial
  division by the primes up to 23): `π 2657` is counted with a primality flag, and on the blocks
  each `n ≥ 633` contributes `1 / gcd n wheel`, which is `1` for a prime and `0` otherwise.
  The block table is checked by `decide +kernel` in eight segments, each of which returns its end
  state, so that no single kernel check holds the whole computation.
-/

namespace A38098Pi

open Real MeasureTheory

/-- `1 / log` is convex on `(1, ∞)`, in pointwise form. -/
theorem inv_log_convex {a b θ : ℝ} (ha : 1 < a) (hb : 1 < b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    1 / Real.log (θ * a + (1 - θ) * b) ≤ θ * (1 / Real.log a) + (1 - θ) * (1 / Real.log b) := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hconc : θ * Real.log a + (1 - θ) * Real.log b ≤ Real.log (θ * a + (1 - θ) * b) := by
    have := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < a))
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < b)) h0 (by linarith : 0 ≤ 1 - θ) (by ring)
    simpa [smul_eq_mul] using this
  have hm : 0 < min (Real.log a) (Real.log b) := lt_min hla hlb
  have hM : 0 < θ * Real.log a + (1 - θ) * Real.log b := by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (Real.log a) (Real.log b)) h0,
      mul_le_mul_of_nonneg_left (min_le_right (Real.log a) (Real.log b)) (by linarith : 0 ≤ 1 - θ)]
  calc 1 / Real.log (θ * a + (1 - θ) * b) ≤ 1 / (θ * Real.log a + (1 - θ) * Real.log b) :=
        one_div_le_one_div_of_le hM hconc
    _ ≤ θ * (1 / Real.log a) + (1 - θ) * (1 / Real.log b) := by
        rw [div_le_iff₀ hM]
        have e : (θ * (1 / Real.log a) + (1 - θ) * (1 / Real.log b)) *
            (θ * Real.log a + (1 - θ) * Real.log b) =
            1 + θ * (1 - θ) * (Real.log a - Real.log b) ^ 2 / (Real.log a * Real.log b) := by
          field_simp
          ring
        rw [e]
        have : 0 ≤ θ * (1 - θ) * (Real.log a - Real.log b) ^ 2 / (Real.log a * Real.log b) := by
          apply div_nonneg
          · exact mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
          · positivity
        linarith

theorem f_contOn {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc a b) := by
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
    (Real.log_pos ht1).ne').continuousWithinAt

/-- Trapezoid upper bound for the convex function `1 / log`. -/
theorem trap {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / Real.log t ≤ (b - a) * (1 / Real.log a + 1 / Real.log b) / 2 := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  have hba : 0 < b - a := by linarith
  set A := 1 / Real.log a with hA
  set B := 1 / Real.log b with hB
  have hle : ∀ t ∈ Set.Icc a b, 1 / Real.log t ≤ A + (B - A) / (b - a) * (t - a) := by
    intro t ht
    have hθ0 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith [ht.2]) hba.le
    have hθ1 : (b - t) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [ht.1])
    have key := inv_log_convex (b := b) ha (by linarith) hθ0 hθ1
    have et : (b - t) / (b - a) * a + (1 - (b - t) / (b - a)) * b = t := by
      field_simp
      ring
    rw [et] at key
    have er : (b - t) / (b - a) * A + (1 - (b - t) / (b - a)) * B =
        A + (B - A) / (b - a) * (t - a) := by
      field_simp
      ring
    linarith
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun t : ℝ => A * t + (B - A) / (b - a) * ((t - a) * (t - a) / 2))
      (A + (B - A) / (b - a) * (x - a)) x := by
    intro x _
    have h1 := (hasDerivAt_id' x).const_mul A
    have h2 : HasDerivAt (fun t : ℝ => (t - a) * (t - a) / 2) (x - a) x := by
      have := (((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).sub_const a)).div_const 2
      exact this.congr_deriv (by ring)
    exact (h1.add (h2.const_mul ((B - A) / (b - a)))).congr_deriv (by ring)
  have hcont : Continuous fun t : ℝ => A + (B - A) / (b - a) * (t - a) := by fun_prop
  calc ∫ t in a..b, 1 / Real.log t ≤ ∫ t in a..b, (A + (B - A) / (b - a) * (t - a)) := by
        apply intervalIntegral.integral_mono_on hab
        · exact (f_contOn ha hab).intervalIntegrable
        · exact hcont.intervalIntegrable a b
        · exact hle
    _ = (b - a) * (A + B) / 2 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
        field_simp
        ring

/-- Midpoint lower bound for the convex function `1 / log`. -/
theorem midp {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b - a) * (1 / Real.log ((a + b) / 2)) ≤ ∫ t in a..b, 1 / Real.log t := by
  have hI := (f_contOn ha hab).intervalIntegrable (μ := volume)
  have hrefl : ∫ t in a..b, 1 / Real.log (a + b - t) = ∫ t in a..b, 1 / Real.log t := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => 1 / Real.log t) (a + b)]
    congr 1 <;> ring
  have hc2 : ContinuousOn (fun t : ℝ => 1 / Real.log (a + b - t)) (Set.uIcc a b) := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < a + b - t := by linarith [ht.2]
    have hca : ContinuousAt (fun s : ℝ => Real.log (a + b - s)) t :=
      ContinuousAt.log (by fun_prop) (by linarith)
    exact (continuousAt_const.div hca (Real.log_pos ht1).ne').continuousWithinAt
  have hI2 := hc2.intervalIntegrable (μ := volume)
  have hsum : ∫ t in a..b, 2 * (1 / Real.log ((a + b) / 2)) ≤
      ∫ t in a..b, (1 / Real.log t + 1 / Real.log (a + b - t)) := by
    apply intervalIntegral.integral_mono_on hab (by simp) (hI.add hI2)
    intro t ht
    have := inv_log_convex (a := t) (b := a + b - t) (θ := 1 / 2) (by linarith [ht.1])
      (by linarith [ht.2]) (by norm_num) (by norm_num)
    have e : 1 / 2 * t + (1 - 1 / 2) * (a + b - t) = (a + b) / 2 := by ring
    rw [e] at this
    linarith
  rw [intervalIntegral.integral_add hI hI2, hrefl, intervalIntegral.integral_const,
    smul_eq_mul] at hsum
  linarith

/-- Integer certificates for logarithms. -/
theorem log_lo {p q m K : ℕ} (hp : 0 < p) (hq : 0 < q) (h : 2 ^ m * q ^ K ≤ p ^ K) :
    (m : ℝ) * Real.log 2 ≤ K * Real.log ((p : ℝ) / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h' : (2 : ℝ) ^ m ≤ ((p : ℝ) / q) ^ K := by
    rw [div_pow, le_div_iff₀ (pow_pos hq' K)]
    exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rwa [Real.log_pow, Real.log_pow] at this

theorem log_hi {p q m K : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p ^ K < 2 ^ (m + 1) * q ^ K) :
    (K : ℝ) * Real.log ((p : ℝ) / q) < (m + 1) * Real.log 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h' : ((p : ℝ) / q) ^ K < (2 : ℝ) ^ (m + 1) := by
    rw [div_pow, div_lt_iff₀ (pow_pos hq' K)]
    exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

theorem l2lo : (6931471803 / 10 ^ 10 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

theorem l2hi : Real.log 2 < (6931471808 / 10 ^ 10 : ℝ) := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

/-- One trapezoid step on `[Pa/64, Pb/64]`. -/
theorem stepU {Pa Pb na nb dU : ℕ} (hPa : 128 ≤ Pa) (hab : Pa ≤ Pb)
    (hna : 2 ^ na * 64 ^ 4096 ≤ Pa ^ 4096) (hnb : 2 ^ nb * 64 ^ 4096 ≤ Pb ^ 4096)
    (hna0 : 0 < na) (hnb0 : 0 < nb)
    (hc : 10 ^ 12 * (Pb - Pa) * 4096 * 10 ^ 10 * (na + nb) ≤
      dU * (128 * 6931471803 * na * nb)) :
    ∫ t in (Pa : ℝ) / 64..(Pb : ℝ) / 64, 1 / Real.log t ≤ (dU : ℝ) / 10 ^ 12 := by
  have hPa' : (128 : ℝ) ≤ Pa := by exact_mod_cast hPa
  have hab' : (Pa : ℝ) ≤ Pb := by exact_mod_cast hab
  have ha1 : 1 < (Pa : ℝ) / 64 := by rw [lt_div_iff₀ (by norm_num)]; linarith
  have hab2 : (Pa : ℝ) / 64 ≤ (Pb : ℝ) / 64 := by linarith
  have h1 := trap ha1 hab2
  have hla := log_lo (p := Pa) (q := 64) (m := na) (K := 4096) (by omega) (by norm_num) hna
  have hlb := log_lo (p := Pb) (q := 64) (m := nb) (K := 4096) (by omega) (by norm_num) hnb
  have hc' : (10 : ℝ) ^ 12 * ((Pb : ℝ) - Pa) * 4096 * 10 ^ 10 * (na + nb) ≤
      dU * (128 * 6931471803 * na * nb) := by
    have := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast [Nat.cast_sub hab] at this
    linarith
  clear hna hnb hc
  push_cast at hla hlb
  have hna' : (0 : ℝ) < na := by exact_mod_cast hna0
  have hnb' : (0 : ℝ) < nb := by exact_mod_cast hnb0
  have hL := l2lo
  have hfa : 1 / Real.log ((Pa : ℝ) / 64) ≤ 4096 / (na * (6931471803 / 10 ^ 10)) := by
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  have hfb : 1 / Real.log ((Pb : ℝ) / 64) ≤ 4096 / (nb * (6931471803 / 10 ^ 10)) := by
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  calc ∫ t in (Pa : ℝ) / 64..(Pb : ℝ) / 64, 1 / Real.log t
      ≤ ((Pb : ℝ) / 64 - Pa / 64) * (1 / Real.log ((Pa : ℝ) / 64) +
          1 / Real.log ((Pb : ℝ) / 64)) / 2 := h1
    _ ≤ ((Pb : ℝ) / 64 - Pa / 64) * (4096 / (na * (6931471803 / 10 ^ 10)) +
          4096 / (nb * (6931471803 / 10 ^ 10))) / 2 := by
        have : (0 : ℝ) ≤ (Pb : ℝ) / 64 - Pa / 64 := by linarith
        gcongr
    _ = (10 : ℝ) ^ 12 * ((Pb : ℝ) - Pa) * 4096 * 10 ^ 10 * (na + nb) /
          (128 * 6931471803 * na * nb) / 10 ^ 12 := by
        field_simp
        ring
    _ ≤ (dU : ℝ) / 10 ^ 12 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        exact hc'

/-- One midpoint step on `[Pa/64, Pb/64]`. -/
theorem stepL {Pa Pb Pm nm dL : ℕ} (hPa : 128 ≤ Pa) (hab : Pa ≤ Pb) (hm : 2 * Pm = Pa + Pb)
    (hnm : Pm ^ 4096 < 2 ^ (nm + 1) * 64 ^ 4096)
    (hc : dL * (64 * (nm + 1) * 6931471808) ≤ 10 ^ 12 * (Pb - Pa) * 4096 * 10 ^ 10) :
    (dL : ℝ) / 10 ^ 12 ≤ ∫ t in (Pa : ℝ) / 64..(Pb : ℝ) / 64, 1 / Real.log t := by
  have hPa' : (128 : ℝ) ≤ Pa := by exact_mod_cast hPa
  have hab' : (Pa : ℝ) ≤ Pb := by exact_mod_cast hab
  have hm' : (2 : ℝ) * Pm = Pa + Pb := by exact_mod_cast hm
  have ha1 : 1 < (Pa : ℝ) / 64 := by rw [lt_div_iff₀ (by norm_num)]; linarith
  have hab2 : (Pa : ℝ) / 64 ≤ (Pb : ℝ) / 64 := by linarith
  have h1 := midp ha1 hab2
  have hmid : ((Pa : ℝ) / 64 + Pb / 64) / 2 = (Pm : ℝ) / 64 := by linarith
  rw [hmid] at h1
  have hlm := log_hi (p := Pm) (q := 64) (m := nm) (K := 4096) (by omega) (by norm_num) hnm
  have hc' : (dL : ℝ) * (64 * ((nm : ℝ) + 1) * 6931471808) ≤
      10 ^ 12 * ((Pb : ℝ) - Pa) * 4096 * 10 ^ 10 := by
    have := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast [Nat.cast_sub hab] at this
    linarith
  clear hnm hc
  push_cast at hlm
  have hL := l2hi
  have hlpos : 0 < Real.log ((Pm : ℝ) / 64) := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hnm' : (0 : ℝ) < (nm : ℝ) + 1 := by positivity
  have hfm : 4096 / (((nm : ℝ) + 1) * (6931471808 / 10 ^ 10)) ≤ 1 / Real.log ((Pm : ℝ) / 64) := by
    rw [div_le_div_iff₀ (by positivity) hlpos]
    nlinarith
  calc (dL : ℝ) / 10 ^ 12 ≤ (10 : ℝ) ^ 12 * ((Pb : ℝ) - Pa) * 4096 * 10 ^ 10 /
          (64 * ((nm : ℝ) + 1) * 6931471808) / 10 ^ 12 := by
        gcongr
        rw [le_div_iff₀ (by positivity)]
        exact hc'
    _ = ((Pb : ℝ) / 64 - Pa / 64) * (4096 / (((nm : ℝ) + 1) * (6931471808 / 10 ^ 10))) := by
        field_simp
    _ ≤ ((Pb : ℝ) / 64 - Pa / 64) * (1 / Real.log ((Pm : ℝ) / 64)) := by
        have : (0 : ℝ) ≤ (Pb : ℝ) / 64 - Pa / 64 := by linarith
        gcongr
    _ ≤ _ := h1




noncomputable def gI (u : ℝ) : ℝ := 1 / Real.log (1 + u) + 1 / Real.log (1 - u)

theorem gI_ii {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    IntervalIntegrable gI volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]
  exact Real.logIntegralTwo_integrand_integrableOn.mono_set (Set.Ioo_subset_Ioo hc hd)

theorem li2_eq : Real.logIntegralTwo = ∫ u in (0 : ℝ)..1, gI u := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rfl

theorem gI_poly {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 3 / 10) : gI u ≤ 1 + u ^ 2 := by
  have hv0 : 0 < u ^ 2 := by positivity
  have hv1 : u ^ 2 ≤ 9 / 100 := by nlinarith
  have hS1 : 2 * u + 2 * u ^ 3 / 3 ≤ Real.log (1 + u) - Real.log (1 - u) := by
    have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := u)
      (by rw [abs_lt]; constructor <;> linarith)
    have := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) h
    simp [Finset.sum_range_succ] at this
    linarith
  have hS2 : -Real.log (1 - u ^ 2) ≤ u ^ 2 + (u ^ 2) ^ 2 / 2 + (u ^ 2) ^ 3 / (1 - u ^ 2) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := u ^ 2)
      (by rw [abs_of_pos hv0]; linarith) 2
    rw [abs_of_pos hv0] at h
    have := (abs_le.mp h).1
    simp [Finset.sum_range_succ] at this
    linarith
  have hsplit : Real.log (1 - u ^ 2) = Real.log (1 - u) + Real.log (1 + u) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    ring_nf
  have hS2' : 0 ≤ -Real.log (1 - u ^ 2) := by
    have : Real.log (1 - u ^ 2) ≤ 0 := Real.log_nonpos (by nlinarith) (by nlinarith)
    linarith
  have hA : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hB : 0 < -Real.log (1 - u) := by
    have := Real.log_neg (by linarith : (0 : ℝ) < 1 - u) (by linarith)
    linarith
  set A := Real.log (1 + u) with hAdef
  set Bv := -Real.log (1 - u) with hBdef
  set v := u ^ 2 with hv
  set s1 := 2 * u + 2 * u ^ 3 / 3 with hs1
  set s2 := v + v ^ 2 / 2 + v ^ 3 / (1 - v) with hs2
  have hw : 0 < 1 - v := by linarith
  have hpoly : 4 * s2 ≤ (1 + v) * (s1 ^ 2 - s2 ^ 2) := by
    have hv5 : v ^ 5 ≤ v := pow_le_of_le_one hv0.le (by linarith) (by norm_num)
    have hQ : 0 ≤ -1 / 4 * v ^ 5 + 25 / 36 * v ^ 4 + 53 / 36 * v ^ 3 + 95 / 36 * v ^ 2 -
        92 / 9 * v + 11 / 3 := by
      nlinarith [pow_nonneg hv0.le 2, pow_nonneg hv0.le 3, pow_nonneg hv0.le 4]
    have hs1sq : s1 ^ 2 = 4 * v * (1 + v / 3) ^ 2 := by
      simp only [hs1, hv]
      ring
    have key : ((1 + v) * (s1 ^ 2 - s2 ^ 2) - 4 * s2) * (1 - v) ^ 2 =
        v ^ 2 * (-1 / 4 * v ^ 5 + 25 / 36 * v ^ 4 + 53 / 36 * v ^ 3 + 95 / 36 * v ^ 2 -
          92 / 9 * v + 11 / 3) := by
      rw [hs1sq, hs2]
      field_simp
      ring
    have h0 : 0 ≤ ((1 + v) * (s1 ^ 2 - s2 ^ 2) - 4 * s2) * (1 - v) ^ 2 := by
      rw [key]
      positivity
    have h1 : 0 ≤ (1 + v) * (s1 ^ 2 - s2 ^ 2) - 4 * s2 :=
      nonneg_of_mul_nonneg_left h0 (by positivity)
    linarith
  have hsum : s1 ≤ A + Bv := by linarith
  have hdiff : Bv - A ≤ s2 := by linarith
  have hdiff0 : 0 ≤ Bv - A := by linarith
  have hs1pos : 0 ≤ s1 := by positivity
  have hprod : s1 ^ 2 - s2 ^ 2 ≤ 4 * (A * Bv) := by
    have e1 : s1 ^ 2 ≤ (A + Bv) ^ 2 := pow_le_pow_left₀ hs1pos hsum 2
    have e2 : (Bv - A) ^ 2 ≤ s2 ^ 2 := pow_le_pow_left₀ hdiff0 hdiff 2
    nlinarith
  have hmain : Bv - A ≤ (1 + v) * (A * Bv) := by nlinarith
  have hg : gI u = (Bv - A) / (A * Bv) := by
    unfold gI
    rw [← hAdef]
    have : Real.log (1 - u) = -Bv := by rw [hBdef]; ring
    rw [this]
    field_simp
    ring
  rw [hg, div_le_iff₀ (by positivity)]
  exact hmain

theorem int_poly : ∫ u in (0 : ℝ)..3 / 10, gI u ≤ 309 / 1000 := by
  have hc : Continuous fun u : ℝ => 1 + u ^ 2 := by fun_prop
  calc ∫ u in (0 : ℝ)..3 / 10, gI u ≤ ∫ u in (0 : ℝ)..3 / 10, (1 + u ^ 2) := by
        apply intervalIntegral.integral_mono_on (by norm_num) (gI_ii le_rfl (by norm_num)
          (by norm_num)) (hc.intervalIntegrable _ _)
        intro u hu
        rcases eq_or_lt_of_le hu.1 with h | h
        · subst h
          simp [gI]
        · exact gI_poly h hu.2
    _ = 309 / 1000 := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (by exact (continuous_pow 2).intervalIntegrable _ _), integral_pow]
        norm_num

/-- A step piece `[(30 + i)/100, (31 + i)/100]` with `i < 69`. -/
theorem piece {i m1 m2 : ℕ} (hi : i < 69) (hm1 : 0 < m1)
    (h1 : 2 ^ m1 * 100 ^ 4096 ≤ (130 + i) ^ 4096)
    (h2 : 100 ^ 4096 < 2 ^ (m2 + 1) * (69 - i) ^ 4096) :
    ∫ u in ((30 + i : ℕ) : ℝ) / 100..((31 + i : ℕ) : ℝ) / 100, gI u ≤
      (1 / 100) * (4096 / (m1 * (6931471803 / 10 ^ 10)) -
        4096 / ((m2 + 1) * (6931471808 / 10 ^ 10))) := by
  have hl1 := log_lo (p := 130 + i) (q := 100) (m := m1) (K := 4096) (by omega) (by norm_num) h1
  have hl2 := log_hi (p := 100) (q := 69 - i) (m := m2) (K := 4096) (by norm_num) (by omega) h2
  clear h1 h2
  have hi' : (i : ℝ) < 69 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  push_cast [Nat.cast_sub hi.le] at hl1 hl2
  have hL := l2lo
  have hL' := l2hi
  have hm1' : (0 : ℝ) < m1 := by exact_mod_cast hm1
  set ua : ℝ := ((30 + i : ℕ) : ℝ) / 100 with hua
  set ub : ℝ := ((31 + i : ℕ) : ℝ) / 100 with hub
  have hua' : ua = (30 + i) / 100 := by rw [hua]; push_cast; ring
  have hub' : ub = (31 + i) / 100 := by rw [hub]; push_cast; ring
  have hlog1 : Real.log (1 + ua) = Real.log ((130 + i) / 100) := by rw [hua']; ring_nf
  have hlog2 : Real.log (1 - ub) = -Real.log (100 / (69 - i)) := by
    rw [hub', ← Real.log_inv, inv_div]
    ring_nf
  have hA : 0 < Real.log (1 + ua) := by rw [hlog1]; nlinarith
  have hfa : 1 / Real.log (1 + ua) ≤ 4096 / (m1 * (6931471803 / 10 ^ 10)) := by
    rw [div_le_div_iff₀ hA (by positivity), hlog1]
    nlinarith
  have hpos2 : 0 < Real.log (100 / (69 - i)) := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hfb : 1 / Real.log (1 - ub) ≤ -(4096 / ((m2 + 1) * (6931471808 / 10 ^ 10))) := by
    rw [hlog2, one_div_neg_eq_neg_one_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hpos2]
    nlinarith
  have hab : ua ≤ ub := by rw [hua', hub']; linarith
  have hbound : ∀ u ∈ Set.Icc ua ub, gI u ≤
      4096 / (m1 * (6931471803 / 10 ^ 10)) - 4096 / ((m2 + 1) * (6931471808 / 10 ^ 10)) := by
    intro u hu
    have hu0 : 0 < ua := by rw [hua']; linarith
    have hub1 : ub < 1 := by rw [hub']; linarith
    have e1 : 1 / Real.log (1 + u) ≤ 1 / Real.log (1 + ua) :=
      one_div_le_one_div_of_le hA (Real.log_le_log (by linarith) (by linarith [hu.1]))
    have hneg : Real.log (1 - u) < 0 := Real.log_neg (by linarith [hu.2]) (by linarith [hu.1])
    have e2 : 1 / Real.log (1 - u) ≤ 1 / Real.log (1 - ub) :=
      one_div_le_one_div_of_neg_of_le hneg (Real.log_le_log (by linarith) (by linarith [hu.2]))
    unfold gI
    linarith
  calc ∫ u in ua..ub, gI u ≤ ∫ u in ua..ub,
        ((4096 : ℝ) / ((m1 : ℝ) * (6931471803 / 10 ^ 10)) -
          4096 / (((m2 : ℝ) + 1) * (6931471808 / 10 ^ 10))) :=
        intervalIntegral.integral_mono_on hab
          (gI_ii (by rw [hua']; linarith) hab (by rw [hub']; linarith)) intervalIntegrable_const
          hbound
    _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hua', hub']
        ring

/-- The last piece `[99/100, 1]`. -/
theorem piece_last {m1 : ℕ} (hm1 : 0 < m1) (h1 : 2 ^ m1 * 100 ^ 4096 ≤ 199 ^ 4096) :
    ∫ u in (99 / 100 : ℝ)..1, gI u ≤ (1 / 100) * (4096 / (m1 * (6931471803 / 10 ^ 10))) := by
  have hl1 := log_lo (p := 199) (q := 100) (m := m1) (K := 4096) (by norm_num) (by norm_num) h1
  clear h1
  push_cast at hl1
  have hL := l2lo
  have hm1' : (0 : ℝ) < m1 := by exact_mod_cast hm1
  have hA : 0 < Real.log (1 + 99 / 100) := by
    have : (1 : ℝ) + 99 / 100 = 199 / 100 := by norm_num
    rw [this]; nlinarith
  have hfa : 1 / Real.log (1 + 99 / 100) ≤ 4096 / (m1 * (6931471803 / 10 ^ 10)) := by
    have : (1 : ℝ) + 99 / 100 = 199 / 100 := by norm_num
    rw [div_le_div_iff₀ hA (by positivity), this]
    nlinarith
  have hbound : ∀ u ∈ Set.Icc (99 / 100 : ℝ) 1, gI u ≤ 4096 / (m1 * (6931471803 / 10 ^ 10)) := by
    intro u hu
    have e1 : 1 / Real.log (1 + u) ≤ 1 / Real.log (1 + 99 / 100) :=
      one_div_le_one_div_of_le hA (Real.log_le_log (by norm_num) (by linarith [hu.1]))
    have e2 : 1 / Real.log (1 - u) ≤ 0 := by
      apply one_div_nonpos.mpr
      exact Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1])
    unfold gI
    linarith
  calc ∫ u in (99 / 100 : ℝ)..1, gI u ≤ ∫ u in (99 / 100 : ℝ)..1,
        (4096 : ℝ) / ((m1 : ℝ) * (6931471803 / 10 ^ 10)) :=
        intervalIntegral.integral_mono_on (by norm_num) (gI_ii (by norm_num) (by norm_num) le_rfl)
          intervalIntegrable_const hbound
    _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

def dSf (m1 m2 : ℕ) : ℕ :=
  (4096 * 10 ^ 22 * (m2 + 1) * 6931471808 - 4096 * 10 ^ 22 * m1 * 6931471803 +
    100 * m1 * (m2 + 1) * 6931471803 * 6931471808 - 1) /
    (100 * m1 * (m2 + 1) * 6931471803 * 6931471808)

def li2Chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | i, (m1, m2) :: rest =>
      decide (i < 69) && decide (0 < m1) && decide (2 ^ m1 * 100 ^ 4096 ≤ (130 + i) ^ 4096) &&
        decide (100 ^ 4096 < 2 ^ (m2 + 1) * (69 - i) ^ 4096) &&
        decide (4096 * 10 ^ 22 * (m2 + 1) * 6931471808 ≤
          dSf m1 m2 * (100 * m1 * (m2 + 1) * 6931471803 * 6931471808) +
            4096 * 10 ^ 22 * m1 * 6931471803) &&
        li2Chk (i + 1) rest

def li2Sum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m1, m2) :: rest => dSf m1 m2 + li2Sum rest

theorem piece_round {m1 m2 dS : ℕ} (hm1 : 0 < m1)
    (h : 4096 * 10 ^ 22 * (m2 + 1) * 6931471808 ≤
      dS * (100 * m1 * (m2 + 1) * 6931471803 * 6931471808) + 4096 * 10 ^ 22 * m1 * 6931471803) :
    (1 / 100) * (4096 / (m1 * (6931471803 / 10 ^ 10)) -
        4096 / ((m2 + 1) * (6931471808 / 10 ^ 10))) ≤ (dS : ℝ) / 10 ^ 12 := by
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  have hm1' : (0 : ℝ) < m1 := by exact_mod_cast hm1
  have hm2' : (0 : ℝ) < (m2 : ℝ) + 1 := by positivity
  have e : (1 / 100) * (4096 / (m1 * (6931471803 / 10 ^ 10)) -
        4096 / (((m2 : ℝ) + 1) * (6931471808 / 10 ^ 10))) =
      (4096 * 10 ^ 22 * ((m2 : ℝ) + 1) * 6931471808 - 4096 * 10 ^ 22 * m1 * 6931471803) /
        (100 * m1 * ((m2 : ℝ) + 1) * 6931471803 * 6931471808) / 10 ^ 12 := by
    field_simp
  rw [e]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem li2Chk_len (L : List (ℕ × ℕ)) : ∀ i : ℕ, li2Chk i L = true →
    L = [] ∨ i + L.length ≤ 69 := by
  induction L with
  | nil => intro i _; exact Or.inl rfl
  | cons e rest ih =>
    obtain ⟨m1, m2⟩ := e
    intro i hc
    simp only [li2Chk, Bool.and_eq_true, decide_eq_true_eq] at hc
    right
    rcases ih (i + 1) hc.2 with h | h
    · subst h; simp; omega
    · simp; omega

theorem li2Chk_sound (L : List (ℕ × ℕ)) : ∀ i : ℕ, li2Chk i L = true →
    ∫ u in ((30 + i : ℕ) : ℝ) / 100..((30 + i + L.length : ℕ) : ℝ) / 100, gI u ≤
      (li2Sum L : ℝ) / 10 ^ 12 := by
  induction L with
  | nil => intro i _; simp [li2Sum]
  | cons e rest ih =>
    obtain ⟨m1, m2⟩ := e
    intro i hc
    have hlen := li2Chk_len ((m1, m2) :: rest) i hc
    simp only [li2Chk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hi, hm1⟩, h1⟩, h2⟩, h3⟩, hrest⟩ := hc
    have hp := piece hi hm1 h1 h2
    have hr := piece_round hm1 h3
    have ih' := ih (i + 1) hrest
    clear h1 h2 h3 hrest
    have hlen' : 30 + i + (rest.length + 1) ≤ 99 := by
      rcases hlen with h | h
      · simp at h
      · simp at h; omega
    have e1 : 30 + i + ((m1, m2) :: rest).length = 30 + (i + 1) + rest.length := by simp; omega
    have e2 : 31 + i = 30 + (i + 1) := by omega
    rw [e1]
    rw [e2] at hp
    have hii1 : IntervalIntegrable gI volume (((30 + i : ℕ) : ℝ) / 100)
        (((30 + (i + 1) : ℕ) : ℝ) / 100) := by
      apply gI_ii (by positivity)
      · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega :
          30 + i ≤ 30 + (i + 1))) (by norm_num)
      · rw [div_le_one (by norm_num)]; exact_mod_cast (by omega : 30 + (i + 1) ≤ 100)
    have hii2 : IntervalIntegrable gI volume (((30 + (i + 1) : ℕ) : ℝ) / 100)
        (((30 + (i + 1) + rest.length : ℕ) : ℝ) / 100) := by
      apply gI_ii (by positivity)
      · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega :
          30 + (i + 1) ≤ 30 + (i + 1) + rest.length)) (by norm_num)
      · rw [div_le_one (by norm_num)]; exact_mod_cast (by omega : 30 + (i + 1) + rest.length ≤ 100)
    rw [← intervalIntegral.integral_add_adjacent_intervals hii1 hii2]
    simp only [li2Sum]
    rw [Nat.cast_add (dSf m1 m2) (li2Sum rest), add_div (dSf m1 m2 : ℝ)]
    linarith

/- The bound `li(2) ≤ 1.080384533803`. -/

def li2Rows : List (ℕ × ℕ) := [
  (1550, 2192), (1595, 2278), (1640, 2366), (1685, 2455), (1729, 2545), (1773, 2637), (1817, 2730), (1860, 2824),
  (1903, 2920), (1945, 3018), (1988, 3117), (2030, 3218), (2072, 3321), (2113, 3426), (2154, 3532), (2195, 3641),
  (2236, 3751), (2276, 3864), (2316, 3978), (2356, 4096), (2396, 4215), (2435, 4337), (2474, 4461), (2513, 4588),
  (2551, 4718), (2589, 4851), (2627, 4987), (2665, 5126), (2703, 5268), (2740, 5414), (2777, 5564), (2814, 5717),
  (2850, 5875), (2887, 6037), (2923, 6203), (2959, 6374), (2994, 6551), (3030, 6733), (3065, 6920), (3100, 7114),
  (3135, 7314), (3170, 7522), (3204, 7737), (3239, 7960), (3273, 8192), (3306, 8433), (3340, 8684), (3374, 8947),
  (3407, 9222), (3440, 9510), (3473, 9813), (3506, 10133), (3538, 10470), (3571, 10829), (3603, 11210), (3635, 11618),
  (3667, 12056), (3698, 12529), (3730, 13043), (3761, 13606), (3792, 14229), (3823, 14925), (3854, 15714), (3885, 16625),
  (3916, 17702), (3946, 19021), (3976, 20721), (4006, 23117), (4036, 27213)]

def li2Last : ℕ := 4066

def dSlast : ℕ := (4096 * 10 ^ 22 + 100 * li2Last * 6931471803 - 1) / (100 * li2Last * 6931471803)

theorem li2_check : li2Chk 0 li2Rows = true ∧ li2Rows.length = 69 ∧ 0 < li2Last ∧
    2 ^ li2Last * 100 ^ 4096 ≤ 199 ^ 4096 ∧
    4096 * 10 ^ 22 ≤ dSlast * (100 * li2Last * 6931471803) ∧
    309 * 10 ^ 9 + li2Sum li2Rows + dSlast ≤ 1080384533803 := by
  decide +kernel

theorem piece_last_round {m1 dS : ℕ} (hm1 : 0 < m1)
    (h : 4096 * 10 ^ 22 ≤ dS * (100 * m1 * 6931471803)) :
    (1 / 100) * (4096 / (m1 * (6931471803 / 10 ^ 10))) ≤ (dS : ℝ) / 10 ^ 12 := by
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  have hm1' : (0 : ℝ) < m1 := by exact_mod_cast hm1
  have e : (1 / 100) * (4096 / (m1 * (6931471803 / 10 ^ 10))) =
      (4096 * 10 ^ 22) / (100 * (m1 : ℝ) * 6931471803) / 10 ^ 12 := by
    field_simp
  rw [e]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem li2_le : Real.logIntegralTwo ≤ 1080384533803 / 10 ^ 12 := by
  obtain ⟨h1, hlen, hm, hc, hr, hs⟩ := li2_check
  have hA := li2Chk_sound li2Rows 0 h1
  rw [hlen] at hA
  norm_num at hA
  have hB := piece_last hm hc
  have hBr := piece_last_round hm hr
  have hP := int_poly
  have hs' : ((309 * 10 ^ 9 + li2Sum li2Rows + dSlast : ℕ) : ℝ) ≤ 1080384533803 := by
    exact_mod_cast hs
  push_cast at hs'
  rw [li2_eq, ← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 10)
    (gI_ii le_rfl (by norm_num) (by norm_num)) (gI_ii (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 3 / 10) (b := 99 / 100)
    (gI_ii (by norm_num) (by norm_num) (by norm_num)) (gI_ii (by norm_num) (by norm_num) le_rfl)]
  linarith

/- Integration chain on `[2, 2657]` (points `P / 64`). -/

def dUf (Pa Pb na nb : ℕ) : ℕ :=
  (10 ^ 12 * (Pb - Pa) * 4096 * 10 ^ 10 * (na + nb) + 128 * 6931471803 * na * nb - 1) /
    (128 * 6931471803 * na * nb)

def dLf (Pa Pb nm : ℕ) : ℕ := 10 ^ 12 * (Pb - Pa) * 4096 * 10 ^ 10 / (64 * (nm + 1) * 6931471808)

def stepOk (Pa na Pb nb nm : ℕ) : Bool :=
  decide (Pa < Pb) && decide ((Pa + Pb) % 2 = 0) && decide (0 < nb) &&
    decide (2 ^ nb * 64 ^ 4096 ≤ Pb ^ 4096) &&
    decide (((Pa + Pb) / 2) ^ 4096 < 2 ^ (nm + 1) * 64 ^ 4096) &&
    decide (10 ^ 12 * (Pb - Pa) * 4096 * 10 ^ 10 * (na + nb) ≤
      dUf Pa Pb na nb * (128 * 6931471803 * na * nb)) &&
    decide (dLf Pa Pb nm * (64 * (nm + 1) * 6931471808) ≤ 10 ^ 12 * (Pb - Pa) * 4096 * 10 ^ 10)

def Inv2 (P na U Lw : ℕ) : Prop :=
  128 ≤ P ∧ 0 < na ∧ 2 ^ na * 64 ^ 4096 ≤ P ^ 4096 ∧
    (Lw : ℝ) / 10 ^ 12 ≤ ∫ t in (2 : ℝ)..(P : ℝ) / 64, 1 / Real.log t ∧
    ∫ t in (2 : ℝ)..(P : ℝ) / 64, 1 / Real.log t ≤ (U : ℝ) / 10 ^ 12

theorem inv_step {Pa na U Lw Pb nb nm : ℕ} (h : stepOk Pa na Pb nb nm = true)
    (hI : Inv2 Pa na U Lw) :
    Inv2 Pb nb (U + dUf Pa Pb na nb) (Lw + dLf Pa Pb nm) := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hab, hev⟩, hnb0⟩, hnb⟩, hnm⟩, hcU⟩, hcL⟩ := h
  obtain ⟨hPa, hna0, hna, hLo, hHi⟩ := hI
  have hU := stepU hPa hab.le hna hnb hna0 hnb0 hcU
  have hL := stepL (Pm := (Pa + Pb) / 2) hPa hab.le (by omega) hnm hcL
  clear hna hnm hcU hcL
  refine ⟨by omega, hnb0, hnb, ?_, ?_⟩ <;> clear hnb
  · have hPa' : (128 : ℝ) ≤ Pa := by exact_mod_cast hPa
    have hab' : (Pa : ℝ) ≤ Pb := by exact_mod_cast hab.le
    have e := intervalIntegral.integral_add_adjacent_intervals
      ((f_contOn (a := 2) (b := (Pa : ℝ) / 64) (by norm_num) (by linarith)).intervalIntegrable
        (μ := volume))
      ((f_contOn (a := (Pa : ℝ) / 64) (b := (Pb : ℝ) / 64) (by linarith) (by linarith)).intervalIntegrable
        (μ := volume))
    rw [← e]
    push_cast
    rw [add_div]
    linarith
  · have hPa' : (128 : ℝ) ≤ Pa := by exact_mod_cast hPa
    have hab' : (Pa : ℝ) ≤ Pb := by exact_mod_cast hab.le
    have e := intervalIntegral.integral_add_adjacent_intervals
      ((f_contOn (a := 2) (b := (Pa : ℝ) / 64) (by norm_num) (by linarith)).intervalIntegrable
        (μ := volume))
      ((f_contOn (a := (Pa : ℝ) / 64) (b := (Pb : ℝ) / 64) (by linarith) (by linarith)).intervalIntegrable
        (μ := volume))
    rw [← e]
    push_cast
    rw [add_div]
    linarith

def p2Run : ℕ × ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)
  | s, [] => some s
  | (Pa, na, U, Lw), (Pb, nb, nm) :: rest =>
      if stepOk Pa na Pb nb nm then p2Run (Pb, nb, U + dUf Pa Pb na nb, Lw + dLf Pa Pb nm) rest
      else none

theorem p2Run_sound (L : List (ℕ × ℕ × ℕ)) : ∀ (P na U Lw P' na' U' Lw' : ℕ),
    p2Run (P, na, U, Lw) L = some (P', na', U', Lw') → Inv2 P na U Lw → Inv2 P' na' U' Lw' := by
  induction L with
  | nil =>
    intro P na U Lw P' na' U' Lw' h hI
    simp only [p2Run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact hI
  | cons e rest ih =>
    obtain ⟨Pb, nb, nm⟩ := e
    intro P na U Lw P' na' U' Lw' h hI
    simp only [p2Run] at h
    split_ifs at h with hs
    exact ih _ _ _ _ _ _ _ _ h (inv_step hs hI)

def rows2 : List (ℕ × ℕ × ℕ) := [
  (130, 4187, 4141), (132, 4277, 4232), (134, 4366, 4322), (138, 4540, 4454), (142, 4709, 4625), (146, 4873, 4792),
  (150, 5033, 4953), (154, 5188, 5111), (158, 5340, 5265), (162, 5488, 5414), (166, 5632, 5560), (170, 5772, 5702),
  (174, 5910, 5841), (178, 6044, 5977), (182, 6175, 6110), (186, 6304, 6240), (190, 6430, 6367), (194, 6553, 6492),
  (198, 6673, 6613), (202, 6792, 6733), (208, 6965, 6879), (214, 7133, 7049), (220, 7296, 7215), (226, 7455, 7376),
  (232, 7610, 7533), (238, 7761, 7686), (244, 7908, 7835), (250, 8051, 7980), (256, 8192, 8122), (262, 8328, 8260),
  (268, 8462, 8396), (276, 8636, 8550), (284, 8805, 8721), (292, 8969, 8888), (300, 9129, 9049), (308, 9284, 9207),
  (316, 9436, 9361), (324, 9584, 9510), (332, 9728, 9656), (340, 9868, 9798), (350, 10040, 9955), (360, 10206, 10123),
  (370, 10368, 10288), (380, 10526, 10447), (390, 10679, 10603), (400, 10829, 10754), (412, 11003, 10917), (424, 11173, 11089),
  (436, 11338, 11256), (448, 11498, 11419), (460, 11655, 11577), (472, 11807, 11731), (486, 11980, 11894), (500, 12147, 12064),
  (514, 12311, 12230), (528, 12469, 12390), (542, 12624, 12547), (558, 12796, 12711), (574, 12963, 12880), (590, 13125, 13045),
  (606, 13284, 13205), (624, 13457, 13371), (642, 13625, 13541), (660, 13788, 13707), (678, 13947, 13868), (698, 14119, 14033),
  (718, 14286, 14203), (738, 14448, 14367), (760, 14622, 14535), (782, 14790, 14707), (804, 14954, 14873), (828, 15128, 15042),
  (852, 15297, 15213), (876, 15461, 15380), (902, 15634, 15548), (928, 15802, 15718), (954, 15965, 15884), (982, 16136, 16051),
  (1010, 16302, 16220), (1040, 16475, 16389), (1070, 16643, 16560), (1102, 16817, 16731), (1134, 16986, 16902), (1168, 17161, 17074),
  (1202, 17331, 17246), (1238, 17505, 17418), (1274, 17674, 17590), (1312, 17848, 17762), (1350, 18017, 17933), (1390, 18189, 18104),
  (1430, 18357, 18274), (1472, 18528, 18443), (1516, 18702, 18616), (1560, 18871, 18787), (1606, 19043, 18958), (1654, 19217, 19131),
  (1702, 19386, 19302), (1752, 19557, 19472), (1804, 19730, 19644), (1858, 19904, 19818), (1912, 20073, 19989), (1968, 20244, 20159),
  (2026, 20416, 20330), (2086, 20588, 20503), (2148, 20761, 20675), (2212, 20935, 20849), (2278, 21108, 21022), (2346, 21282, 21196),
  (2416, 21456, 21370), (2488, 21630, 21543), (2562, 21803, 21717), (2638, 21975, 21890), (2716, 22148, 22062), (2796, 22319, 22234),
  (2878, 22490, 22405), (2964, 22664, 22578), (3052, 22837, 22751), (3142, 23009, 22923), (3236, 23183, 23096), (3332, 23356, 23270),
  (3430, 23527, 23442), (3532, 23700, 23614), (3636, 23872, 23786), (3744, 24045, 23959), (3856, 24219, 24132), (3970, 24391, 24305),
  (4088, 24564, 24478), (4210, 24738, 24651), (4336, 24912, 24825), (4466, 25087, 25000), (4598, 25259, 25173), (4734, 25431, 25345),
  (4876, 25606, 25519), (5022, 25780, 25693), (5172, 25954, 25868), (5326, 26127, 26041), (5484, 26300, 26214), (5648, 26474, 26388),
  (5816, 26647, 26561), (5990, 26822, 26735), (6168, 26995, 26909), (6352, 27168, 27082), (6542, 27342, 27256), (6738, 27517, 27430),
  (6940, 27691, 27605), (7148, 27866, 27779), (7362, 28040, 27954), (7582, 28214, 28128), (7808, 28388, 28302), (8042, 28562, 28476),
  (8282, 28736, 28650), (8530, 28910, 28824), (8784, 29084, 28998), (9046, 29257, 29171), (9316, 29431, 29345), (9594, 29605, 29519),
  (9880, 29779, 29692), (10176, 29953, 29866), (10480, 30127, 30041), (10794, 30301, 30215), (11116, 30475, 30389), (11448, 30649, 30563),
  (11790, 30823, 30737), (12142, 30997, 30911), (12506, 31171, 31085), (12880, 31346, 31259), (13266, 31520, 31433), (13662, 31694, 31608),
  (14070, 31868, 31781), (14492, 32042, 31956), (14926, 32217, 32130), (15372, 32391, 32304), (15832, 32565, 32478), (16306, 32739, 32653),
  (16794, 32914, 32827), (17296, 33088, 33001), (17814, 33262, 33175), (18348, 33437, 33350), (18898, 33611, 33524), (19464, 33785, 33699),
  (20046, 33960, 33873), (20646, 34134, 34047), (21264, 34308, 34222), (21900, 34482, 34396), (22556, 34657, 34570), (23232, 34831, 34745),
  (23928, 35006, 34919), (24644, 35180, 35093), (25382, 35354, 35268), (26142, 35529, 35442), (26926, 35703, 35616), (27732, 35877, 35791),
  (28562, 36052, 35965), (29418, 36226, 36140), (30300, 36401, 36314), (31208, 36575, 36489), (32144, 36750, 36663), (33108, 36924, 36838),
  (34100, 37099, 37012), (35122, 37273, 37187), (36174, 37448, 37361), (37258, 37622, 37536), (38374, 37797, 37710), (39524, 37971, 37885),
  (40708, 38146, 38059), (41928, 38320, 38234), (43184, 38495, 38408), (44478, 38669, 38582), (45812, 38844, 38757), (47186, 39018, 38932),
  (48600, 39193, 39106), (50058, 39367, 39281), (51558, 39542, 39455), (53104, 39716, 39630), (54696, 39891, 39804), (56336, 40066, 39979),
  (58026, 40240, 40154), (59766, 40415, 40328), (61558, 40589, 40503), (63404, 40764, 40677), (65306, 40939, 40852), (67264, 41113, 41027),
  (69280, 41288, 41201), (71358, 41462, 41376), (73498, 41637, 41550), (75702, 41812, 41725), (77972, 41986, 41900), (80310, 42161, 42074),
  (82718, 42335, 42249), (85198, 42510, 42423), (87752, 42685, 42598), (90384, 42859, 42772), (93094, 43034, 42947), (95886, 43208, 43122),
  (98762, 43383, 43296), (101724, 43558, 43471), (104774, 43732, 43646), (107916, 43907, 43820), (111152, 44081, 43995), (114486, 44256, 44169),
  (117920, 44431, 44344), (121456, 44605, 44519), (125098, 44780, 44693), (128850, 44954, 44868), (132714, 45129, 45042), (136694, 45304, 45217),
  (140794, 45478, 45392), (145016, 45653, 45566), (149366, 45828, 45741), (153846, 46002, 45916), (158460, 46177, 46090), (163212, 46351, 46265),
  (168108, 46526, 46439), (170048, 46594, 46560)]

theorem p2_check : p2Run (128, 4096, 0, 0) rows2 = some (170048, 46594, 398563476633197, 398543054210364) := by
  decide +kernel

theorem inv_start : Inv2 128 4096 0 0 := by
  refine ⟨le_rfl, by norm_num, ?_, ?_, ?_⟩
  · decide +kernel
  · norm_num
  · norm_num

/- Primality flags and prime counting below `633 ^ 2 = 400689`. -/

def wheel : ℕ := 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587225304330

def tinyTrial : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

def smallTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && tinyTrial.all (fun p => (n == p) || !(n % p == 0))

def primeBit (n : ℕ) : Bool :=
  if n < 633 then smallTest n else Nat.gcd n wheel == 1

theorem tiny_basis : ∀ p : Fin 26, p.val.Prime → p.val ∈ tinyTrial := by
  decide +kernel

theorem tiny_prime (p : ℕ) (hp : p ∈ tinyTrial) : p.Prime := by
  simp only [tinyTrial, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

theorem smallTest_iff {n : ℕ} (hn : n < 633) : smallTest n = true ↔ n.Prime := by
  unfold smallTest
  rw [Bool.and_eq_true_iff]
  constructor
  · rintro ⟨h₂, ht⟩
    have h₂' : 2 ≤ n := of_decide_eq_true h₂
    refine Nat.prime_def_le_sqrt.mpr ⟨h₂', ?_⟩
    intro m hm hms hd
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hpn := hpm.trans hd
    have hps : p ≤ n.sqrt := (Nat.le_of_dvd (by omega : 0 < m) hpm).trans hms
    have hmem : p ∈ tinyTrial := tiny_basis ⟨p, hps.trans_lt (Nat.sqrt_lt.mpr (by omega))⟩ hp
    have hpl : p < n := hps.trans_lt (Nat.sqrt_lt_self (by omega))
    have htest := List.all_eq_true.mp ht p hmem
    have hmod : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
    simp [hpl.ne', hmod] at htest
  · intro hp
    refine ⟨by simpa using hp.two_le, List.all_eq_true.mpr ?_⟩
    intro p hmem
    by_cases he : n = p
    · simp [he]
    · have hnd : ¬ p ∣ n := fun hd =>
        ((Nat.dvd_prime hp).mp hd).elim (tiny_prime p hmem).ne_one (fun h => he h.symm)
      have hmod : n % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
      simp [he, hmod]

def wheelPrimes : List ℕ := (List.range 633).filter smallTest

set_option maxRecDepth 65536 in
theorem wheel_eq : wheel = wheelPrimes.prod := by
  decide +kernel

theorem prime_dvd_list {n : ℕ} (hn : n.Prime) (l : List ℕ) (h : n ∣ l.prod) :
    ∃ p ∈ l, n ∣ p := by
  induction l with
  | nil => exact (hn.not_dvd_one h).elim
  | cons p l ih =>
    rw [List.prod_cons] at h
    rcases hn.dvd_mul.mp h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨q, hq, hqd⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem p hq, hqd⟩

theorem primeBit_iff {n : ℕ} (hn : n < 400689) : primeBit n = true ↔ n.Prime := by
  by_cases hs : n < 633
  · simpa only [primeBit, if_pos hs] using smallTest_iff hs
  · have hlarge : 633 ≤ n := by omega
    simp only [primeBit, if_neg hs, beq_iff_eq]
    constructor
    · intro hg
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro m hm hms hmd
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hpn : p ∣ n := hpm.trans hmd
      have hsqrt : n.sqrt < 633 := Nat.sqrt_lt.mpr (by omega)
      have hpr : p < 633 := ((Nat.le_of_dvd (by omega) hpm).trans hms).trans_lt hsqrt
      have hpW : p ∣ wheel := by
        rw [wheel_eq]
        exact List.dvd_prod (List.mem_filter.mpr ⟨List.mem_range.mpr hpr, (smallTest_iff hpr).mpr hp⟩)
      exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd hpn hpW)
    · intro hp
      apply Nat.Coprime.gcd_eq_one
      apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
      rw [wheel_eq]
      intro h
      obtain ⟨q, hq, hqd⟩ := prime_dvd_list hp wheelPrimes h
      have hq' := List.mem_filter.mp hq
      have hqr := List.mem_range.mp hq'.1
      have hqn := Nat.le_of_dvd ((smallTest_iff hqr).mp hq'.2).pos hqd
      omega

/-- Number of flagged primes in `(a, a + k]`. -/
def cntFrom (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cntFrom a k + (if primeBit (a + k + 1) then 1 else 0)

theorem primeCounting_succ' (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + (if (n + 1).Prime then 1 else 0) := by
  simp only [Nat.primeCounting, Nat.primeCounting']
  rw [Nat.count_succ]

theorem cntFrom_spec (a k : ℕ) (hk : a + k < 400689) :
    Nat.primeCounting (a + k) = Nat.primeCounting a + cntFrom a k := by
  induction k with
  | zero => simp [cntFrom]
  | succ k ih =>
    rw [← Nat.add_assoc, primeCounting_succ', ih (by omega), cntFrom, Nat.add_assoc]
    by_cases hp : (a + k + 1).Prime
    · simp [hp, (primeBit_iff (by omega)).mpr hp]
    · have : primeBit (a + k + 1) ≠ true := fun h => hp ((primeBit_iff (by omega)).mp h)
      simp [hp, this]

theorem pi_2657 : Nat.primeCounting 2657 = 384 := by
  have h1 := cntFrom_spec 0 1000 (by norm_num)
  have h2 := cntFrom_spec 1000 1000 (by norm_num)
  have h3 := cntFrom_spec 2000 657 (by norm_num)
  have hc : cntFrom 0 1000 + cntFrom 1000 1000 + cntFrom 2000 657 = 384 := by decide +kernel
  have h0 : Nat.primeCounting 0 = 0 := by decide
  norm_num at h1 h2 h3
  omega

/- The checkpoints on `[2657, 400000]`. -/

def li2S : ℕ := 1080384533803

def condA (pb Lw na sn : ℕ) : Bool :=
  decide (pb * 10 ^ 12 * (1000 * 4096 * 10 ^ 10 * 8 * 31416) <
    sn * na * 6931471803 * 10 ^ 4 * 10 ^ 12 + Lw * (1000 * 4096 * 10 ^ 10 * 8 * 31416))

def condB (pa Ub na sn : ℕ) : Bool :=
  decide ((li2S + Ub) * (1000 * 4096 * 10 ^ 10 * 8 * 31416) <
    sn * na * 6931471803 * 10 ^ 4 * 10 ^ 12 + pa * 10 ^ 12 * (1000 * 4096 * 10 ^ 10 * 8 * 31416))

theorem block {a b na sn pa pb Lw Ub : ℕ} (x : ℝ) (ha : 2657 ≤ a) (hax : (a : ℝ) ≤ x)
    (hxb : x ≤ b) (hpa : Nat.primeCounting a = pa) (hpb : Nat.primeCounting b = pb)
    (hsn : sn ^ 2 ≤ a * 10 ^ 6) (hna : 2 ^ na * 64 ^ 4096 ≤ (64 * a) ^ 4096)
    (hLw : (Lw : ℝ) / 10 ^ 12 ≤ ∫ t in (2 : ℝ)..((64 * a : ℕ) : ℝ) / 64, 1 / Real.log t)
    (hUb : ∫ t in (2 : ℝ)..((64 * b : ℕ) : ℝ) / 64, 1 / Real.log t ≤ (Ub : ℝ) / 10 ^ 12)
    (hA : condA pb Lw na sn = true) (hB : condB pa Ub na sn = true) :
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Real.logIntegral x| <
      1 / (8 * Real.pi) * (Real.sqrt x * Real.log x) := by
  have hl0 := log_lo (p := 64 * a) (q := 64) (m := na) (K := 4096) (by omega) (by norm_num) hna
  clear hna
  have e64a : ((64 * a : ℕ) : ℝ) / 64 = a := by push_cast; ring
  have e64b : ((64 * b : ℕ) : ℝ) / 64 = b := by push_cast; ring
  have hl : (na : ℝ) * Real.log 2 ≤ 4096 * Real.log a := by
    push_cast at hl0
    rwa [show (64 * (a : ℝ)) / 64 = a by ring] at hl0
  clear hl0
  rw [e64a] at hLw
  rw [e64b] at hUb
  have hA0 : pb * 10 ^ 12 * (1000 * 4096 * 10 ^ 10 * 8 * 31416) <
      sn * na * 6931471803 * 10 ^ 4 * 10 ^ 12 + Lw * (1000 * 4096 * 10 ^ 10 * 8 * 31416) :=
    of_decide_eq_true hA
  have hB0 : (1080384533803 + Ub) * (1000 * 4096 * 10 ^ 10 * 8 * 31416) <
      sn * na * 6931471803 * 10 ^ 4 * 10 ^ 12 + pa * 10 ^ 12 * (1000 * 4096 * 10 ^ 10 * 8 * 31416) :=
    of_decide_eq_true hB
  have hA' : (pb : ℝ) * 10 ^ 12 * (1000 * 4096 * 10 ^ 10 * 8 * 31416) <
      sn * na * 6931471803 * 10 ^ 4 * 10 ^ 12 + Lw * (1000 * 4096 * 10 ^ 10 * 8 * 31416) := by
    exact_mod_cast hA0
  have hB' : (1080384533803 + (Ub : ℝ)) * (1000 * 4096 * 10 ^ 10 * 8 * 31416) <
      sn * na * 6931471803 * 10 ^ 4 * 10 ^ 12 + pa * 10 ^ 12 * (1000 * 4096 * 10 ^ 10 * 8 * 31416) := by
    exact_mod_cast hB0
  clear hA0 hB0
  clear hA hB
  have ha' : (2657 : ℝ) ≤ a := by exact_mod_cast ha
  have hxb' : (a : ℝ) ≤ b := le_trans hax hxb
  have hL2 := l2lo
  have hpi : Real.pi < (31416 / 10 ^ 4 : ℝ) := by
    have h := Real.pi_lt_d4
    norm_num at h ⊢
    linarith
  -- the integral at `x`
  have hcx : ∀ {c d : ℝ}, 2 ≤ c → c ≤ d →
      IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume c d := fun hc hcd =>
    (f_contOn (by linarith) hcd).intervalIntegrable
  have hnn : ∀ {c d : ℝ}, 2 ≤ c → c ≤ d → 0 ≤ ∫ t in c..d, 1 / Real.log t := by
    intro c d hc hcd
    apply intervalIntegral.integral_nonneg hcd
    intro t ht
    exact div_nonneg zero_le_one (Real.log_nonneg (by linarith [ht.1]))
  have hIa : ∫ t in (2 : ℝ)..a, 1 / Real.log t ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (a : ℝ))
      (hcx le_rfl (by linarith)) (hcx (by linarith) hax)]
    linarith [hnn (c := (a : ℝ)) (d := x) (by linarith) hax]
  have hIb : ∫ t in (2 : ℝ)..x, 1 / Real.log t ≤ ∫ t in (2 : ℝ)..b, 1 / Real.log t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (hcx le_rfl (by linarith)) (hcx (by linarith) hxb)]
    linarith [hnn (c := x) (d := (b : ℝ)) (by linarith) hxb]
  have hli : Real.logIntegral x = Real.logIntegralTwo + ∫ t in (2 : ℝ)..x, 1 / Real.log t := rfl
  have hli2lo : 0 ≤ Real.logIntegralTwo := by
    have := Real.logIntegral_two_pos
    rw [Real.logIntegral_two] at this
    exact this.le
  have hli2hi := li2_le
  -- prime counting at `x`
  have hfa : a ≤ ⌊x⌋₊ := Nat.le_floor hax
  have hfb : ⌊x⌋₊ ≤ b := Nat.floor_le_of_le hxb
  have hπa : (pa : ℝ) ≤ Nat.primeCounting ⌊x⌋₊ := by
    rw [← hpa]; exact_mod_cast Nat.monotone_primeCounting hfa
  have hπb : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ pb := by
    rw [← hpb]; exact_mod_cast Nat.monotone_primeCounting hfb
  -- the right side at `x`
  have ha0 : (0 : ℝ) < a := by linarith
  have hlogx : Real.log a ≤ Real.log x := Real.log_le_log ha0 hax
  have hlam0 : (0 : ℝ) ≤ na * (6931471803 / 10 ^ 10) / 4096 := by positivity
  have hlam : (na : ℝ) * (6931471803 / 10 ^ 10) / 4096 ≤ Real.log x := by
    have : (na : ℝ) * (6931471803 / 10 ^ 10) ≤ na * Real.log 2 :=
      mul_le_mul_of_nonneg_left hL2.le (Nat.cast_nonneg na)
    linarith
  have hs : (sn : ℝ) / 1000 ≤ Real.sqrt x := by
    have hsq : ((sn : ℝ) / 1000) ^ 2 ≤ a := by
      have h : ((sn ^ 2 : ℕ) : ℝ) ≤ ((a * 10 ^ 6 : ℕ) : ℝ) := by exact_mod_cast hsn
      push_cast at h
      nlinarith
    calc (sn : ℝ) / 1000 = Real.sqrt (((sn : ℝ) / 1000) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt a := Real.sqrt_le_sqrt hsq
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hax
  have hB : (sn : ℝ) / 1000 * (na * (6931471803 / 10 ^ 10) / 4096) / (8 * (31416 / 10 ^ 4)) ≤
      1 / (8 * Real.pi) * (Real.sqrt x * Real.log x) := by
    have hprod : (sn : ℝ) / 1000 * (na * (6931471803 / 10 ^ 10) / 4096) ≤
        Real.sqrt x * Real.log x :=
      mul_le_mul hs hlam hlam0 (Real.sqrt_nonneg x)
    have hc : 1 / (8 * (31416 / 10 ^ 4) : ℝ) ≤ 1 / (8 * Real.pi) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc (sn : ℝ) / 1000 * (na * (6931471803 / 10 ^ 10) / 4096) / (8 * (31416 / 10 ^ 4))
        = 1 / (8 * (31416 / 10 ^ 4)) * ((sn : ℝ) / 1000 * (na * (6931471803 / 10 ^ 10) / 4096)) := by
          ring
      _ ≤ 1 / (8 * Real.pi) * (Real.sqrt x * Real.log x) :=
          mul_le_mul hc hprod (by positivity) (by positivity)
  have hQ : (0 : ℝ) < 1000 * 4096 * 10 ^ 10 * 8 * 31416 := by norm_num
  set Bl := (sn : ℝ) / 1000 * (na * (6931471803 / 10 ^ 10) / 4096) / (8 * (31416 / 10 ^ 4)) with hBl
  have eBl : Bl = (sn : ℝ) * na * 6931471803 * 10 ^ 4 / (1000 * 4096 * 10 ^ 10 * 8 * 31416) := by
    rw [hBl]
    field_simp
  have hβ1 : (pb : ℝ) - Lw / 10 ^ 12 < Bl := by
    rw [eBl, lt_div_iff₀ hQ]
    linarith
  have hβ2 : (1080384533803 : ℝ) / 10 ^ 12 + Ub / 10 ^ 12 - pa < Bl := by
    rw [eBl, lt_div_iff₀ hQ]
    linarith
  rw [hli, abs_lt]
  constructor
  · linarith
  · linarith

theorem wheel_pos : 0 < wheel := by decide

theorem term_spec {n : ℕ} (h1 : 633 ≤ n) (h2 : n < 400689) :
    1 / Nat.gcd n wheel = if n.Prime then 1 else 0 := by
  have hb := primeBit_iff h2
  simp only [primeBit, if_neg (by omega : ¬ n < 633), beq_iff_eq] at hb
  by_cases hp : n.Prime
  · rw [if_pos hp, hb.mpr hp]
  · rw [if_neg hp]
    have hne : Nat.gcd n wheel ≠ 1 := fun h => hp (hb.mp h)
    have hpos : 0 < Nat.gcd n wheel := Nat.gcd_pos_of_pos_right _ wheel_pos
    exact Nat.div_eq_of_lt (by omega)

/-- Number of primes in `(a, a + k]` for `633 ≤ a`, one integer at a time. -/
def cnt1 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cnt1 a k + 1 / Nat.gcd (a + k + 1) wheel

/-- The same count, ten integers at a time. -/
def cnt10 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => cnt10 a q + (1 / Nat.gcd (a + 10 * q + 1) wheel + 1 / Nat.gcd (a + 10 * q + 2) wheel +
      1 / Nat.gcd (a + 10 * q + 3) wheel + 1 / Nat.gcd (a + 10 * q + 4) wheel +
      1 / Nat.gcd (a + 10 * q + 5) wheel + 1 / Nat.gcd (a + 10 * q + 6) wheel +
      1 / Nat.gcd (a + 10 * q + 7) wheel + 1 / Nat.gcd (a + 10 * q + 8) wheel +
      1 / Nat.gcd (a + 10 * q + 9) wheel + 1 / Nat.gcd (a + 10 * q + 10) wheel)

/-- The count used in the table: `cnt10` on whole groups of ten, then `cnt1`. -/
def cntB (a k : ℕ) : ℕ := cnt10 a (k / 10) + cnt1 (a + 10 * (k / 10)) (k % 10)

theorem cnt1_spec (a k : ℕ) (ha : 633 ≤ a) (hk : a + k < 400689) :
    Nat.primeCounting (a + k) = Nat.primeCounting a + cnt1 a k := by
  induction k with
  | zero => simp [cnt1]
  | succ k ih =>
    rw [← Nat.add_assoc, primeCounting_succ', ih (by omega), cnt1, term_spec (by omega) (by omega),
      Nat.add_assoc]

theorem cnt1_add (a m n : ℕ) : cnt1 a (m + n) = cnt1 a m + cnt1 (a + m) n := by
  induction n with
  | zero => simp [cnt1]
  | succ n ih =>
    rw [← Nat.add_assoc, cnt1, cnt1, ih, Nat.add_assoc, Nat.add_assoc a m n]

theorem cnt10_eq (a q : ℕ) : cnt10 a q = cnt1 a (10 * q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [cnt10, ih, show 10 * (q + 1) = 10 * q + 10 by ring, cnt1_add]
    congr 1
    simp only [cnt1, Nat.zero_add, Nat.add_assoc]

theorem cntB_spec (a k : ℕ) (ha : 633 ≤ a) (hk : a + k < 400689) :
    Nat.primeCounting (a + k) = Nat.primeCounting a + cntB a k := by
  rw [cntB, cnt10_eq, ← cnt1_add, Nat.div_add_mod]
  exact cnt1_spec a k ha hk

/-- One pass over a segment of checkpoint rows: it checks every block of the segment and returns
the state at its last checkpoint. -/
def p3Run : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | s, [] => some s
  | (a, na, sn, pa, U, Lw), (b, nb, nm, snb) :: rest =>
      if stepOk (64 * a) na (64 * b) nb nm && decide (b < 400689) && decide (snb ^ 2 ≤ b * 10 ^ 6) &&
          condA (pa + cntB a (b - a)) Lw na sn && condB pa (U + dUf (64 * a) (64 * b) na nb) na sn then
        p3Run (b, nb, snb, pa + cntB a (b - a), U + dUf (64 * a) (64 * b) na nb,
          Lw + dLf (64 * a) (64 * b) nm) rest
      else none

/-- The invariant at a checkpoint `a`. -/
def Good (a na sn pa U Lw : ℕ) : Prop :=
  2657 ≤ a ∧ Nat.primeCounting a = pa ∧ sn ^ 2 ≤ a * 10 ^ 6 ∧ Inv2 (64 * a) na U Lw

/-- The bound at `x`. -/
def Bd (x : ℝ) : Prop :=
  |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Real.logIntegral x| < 1 / (8 * Real.pi) * (Real.sqrt x * Real.log x)

theorem p3Run_sound (L : List (ℕ × ℕ × ℕ × ℕ)) : ∀ (a na sn pa U Lw a' na' sn' pa' U' Lw' : ℕ),
    p3Run (a, na, sn, pa, U, Lw) L = some (a', na', sn', pa', U', Lw') → Good a na sn pa U Lw →
    Good a' na' sn' pa' U' Lw' ∧ ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ a' → a < a' → Bd x := by
  induction L with
  | nil =>
    intro a na sn pa U Lw a' na' sn' pa' U' Lw' h hg
    simp only [p3Run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hg, fun _ _ _ h => absurd h (lt_irrefl a)⟩
  | cons e rest ih =>
    obtain ⟨b, nb, nm, snb⟩ := e
    intro a na sn pa U Lw a' na' sn' pa' U' Lw' h hg
    obtain ⟨ha, hpa, hsn, hI⟩ := hg
    simp only [p3Run] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hst, hb⟩, hsnb⟩, hA⟩, hB⟩ := hc
    have hI' := inv_step hst hI
    have hab : 64 * a < 64 * b := by
      simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hst
      exact hst.1.1.1.1.1.1
    have hpb : Nat.primeCounting b = pa + cntB a (b - a) := by
      rw [← hpa, ← cntB_spec a (b - a) (by omega) (by omega)]
      congr 1
      omega
    obtain ⟨hgood, hbd⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ h ⟨by omega, hpb, hsnb, hI'⟩
    refine ⟨hgood, fun x hax hxa' _ => ?_⟩
    rcases le_or_gt x b with hxb | hxb
    · exact block x ha hax hxb hpa hpb hsn hI.2.2.1 hI.2.2.2.1 hI'.2.2.2.2 hA hB
    · have hba : (b : ℝ) < a' := hxb.trans_le hxa'
      exact hbd x hxb.le hxa' (by exact_mod_cast hba)

/-- A checked segment that ends to the right of where it starts. -/
theorem seg {a na sn pa U Lw a' na' sn' pa' U' Lw' : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)}
    (h : p3Run (a, na, sn, pa, U, Lw) L = some (a', na', sn', pa', U', Lw'))
    (hg : Good a na sn pa U Lw) (hlt : a < a') :
    Good a' na' sn' pa' U' Lw' ∧ ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ a' → Bd x := by
  obtain ⟨hg', hb⟩ := p3Run_sound L _ _ _ _ _ _ _ _ _ _ _ _ h hg
  exact ⟨hg', fun x h1 h2 => hb x h1 h2 hlt⟩

theorem bd_join {a m c : ℝ} (h1 : ∀ x : ℝ, a ≤ x → x ≤ m → Bd x)
    (h2 : ∀ x : ℝ, m ≤ x → x ≤ c → Bd x) : ∀ x : ℝ, a ≤ x → x ≤ c → Bd x := fun x hax hxc =>
  (le_or_gt x m).elim (fun h => h1 x hax h) (fun h => h2 x h.le hxc)

/- The checkpoint table on `[2657, 400000]`, in segments with their end states. -/

set_option maxRecDepth 100000 in
def rows3_1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2661, 46603, 46598, 51584), (2669, 46621, 46612, 51662), (2677, 46638, 46629, 51739), (2693, 46673, 46656, 51894),
  (2725, 46743, 46708, 52201), (2765, 46829, 46786, 52583), (2806, 46916, 46873, 52971), (2863, 47035, 46976, 53507),
  (2921, 47154, 47095, 54046), (2970, 47252, 47203, 54497), (3020, 47351, 47302, 54954), (3061, 47430, 47391, 55326),
  (3103, 47511, 47471, 55704), (3136, 47573, 47542, 56000), (3161, 47620, 47597, 56222), (3170, 47637, 47629, 56302),
  (3194, 47682, 47659, 56515), (3219, 47728, 47705, 56736), (3244, 47773, 47751, 56956), (3261, 47804, 47789, 57105),
  (3294, 47864, 47834, 57393), (3303, 47880, 47872, 57471), (3320, 47910, 47895, 57619), (3344, 47953, 47932, 57827),
  (3378, 48013, 47983, 58120), (3419, 48084, 48048, 58472), (3453, 48142, 48113, 58762), (3470, 48171, 48157, 58906),
  (3511, 48241, 48206, 59253), (3537, 48284, 48263, 59472), (3570, 48339, 48312, 59749), (3612, 48408, 48374, 60099),
  (3654, 48477, 48443, 60448), (3705, 48559, 48518, 60868), (3764, 48652, 48606, 61351), (3815, 48732, 48692, 61765),
  (3866, 48810, 48771, 62177), (3925, 48900, 48855, 62649), (3993, 49001, 48950, 63190), (4045, 49077, 49039, 63600),
  (4104, 49163, 49120, 64062), (4172, 49260, 49212, 64591), (4241, 49357, 49309, 65122), (4310, 49452, 49405, 65650),
  (4387, 49557, 49505, 66234), (4448, 49639, 49598, 66693), (4508, 49718, 49678, 67141), (4569, 49797, 49758, 67594),
  (4638, 49886, 49842, 68102), (4690, 49952, 49919, 68483), (4759, 50038, 49995, 68985), (4829, 50124, 50081, 69491),
  (4898, 50208, 50166, 69985), (4943, 50262, 50235, 70306), (5003, 50334, 50298, 70731), (5082, 50426, 50380, 71288),
  (5161, 50517, 50472, 71840), (5231, 50597, 50557, 72325), (5301, 50675, 50636, 72807), (5363, 50744, 50710, 73232),
  (5416, 50802, 50773, 73593), (5469, 50860, 50831, 73952), (5531, 50926, 50893, 74370), (5627, 51028, 50977, 75013),
  (5690, 51094, 51061, 75432), (5778, 51185, 51139, 76013), (5849, 51257, 51221, 76478), (5947, 51355, 51306, 77116),
  (6053, 51459, 51407, 77801), (6143, 51547, 51503, 78377), (6241, 51640, 51593, 79000), (6331, 51725, 51683, 79567),
  (6447, 51832, 51779, 80293), (6555, 51930, 51881, 80962), (6655, 52020, 51975, 81578), (6745, 52099, 52059, 82127),
  (6853, 52193, 52146, 82782), (6962, 52286, 52240, 83438), (7079, 52385, 52336, 84136), (7215, 52497, 52441, 84941),
  (7334, 52594, 52546, 85638), (7452, 52688, 52641, 86324), (7526, 52746, 52717, 86752), (7617, 52817, 52782, 87275),
  (7744, 52915, 52867, 88000), (7882, 53020, 52968, 88780), (8010, 53115, 53067, 89498), (8121, 53196, 53156, 90116),
  (8241, 53283, 53240, 90779), (8361, 53368, 53326, 91438), (8472, 53446, 53407, 92043), (8592, 53529, 53488, 92693),
  (8685, 53593, 53561, 93193), (8796, 53668, 53630, 93786), (8926, 53755, 53711, 94477), (9056, 53840, 53797, 95163),
  (9205, 53936, 53888, 95942), (9354, 54031, 53984, 96716), (9513, 54131, 54081, 97534), (9699, 54245, 54188, 98483),
  (9878, 54353, 54300, 99388), (10075, 54470, 54412, 100374), (10245, 54569, 54520, 101217), (10424, 54671, 54620, 102097),
  (10604, 54773, 54722, 102975), (10784, 54872, 54822, 103846), (10973, 54975, 54924, 104752), (11154, 55071, 55023, 105612),
  (11325, 55161, 55116, 106418), (11506, 55255, 55208, 107266), (11688, 55348, 55301, 108111), (11822, 55415, 55381, 108729),
  (11966, 55487, 55451, 109389), (12128, 55566, 55526, 110127), (12301, 55650, 55608, 110909), (12483, 55737, 55693, 111727),
  (12657, 55818, 55778, 112503), (12877, 55920, 55869, 113476), (13071, 56009, 55965, 114328), (13302, 56112, 56061, 115334),
  (13525, 56210, 56161, 116297), (13749, 56307, 56259, 117256), (13972, 56402, 56355, 118203), (14215, 56504, 56454, 119226),
  (14421, 56589, 56547, 120087), (14606, 56665, 56627, 120855), (14802, 56743, 56704, 121663), (15036, 56836, 56790, 122621),
  (15262, 56924, 56880, 123539), (15487, 57011, 56968, 124446), (15762, 57115, 57063, 125546), (16057, 57224, 57170, 126716),
  (16334, 57325, 57275, 127804), (16610, 57424, 57375, 128879), (16878, 57519, 57472, 129915), (17116, 57602, 57561, 130828),
  (17384, 57694, 57648, 131848), (17643, 57781, 57737, 132826), (17931, 57877, 57829, 133906), (18220, 57971, 57924, 134981),
  (18530, 58071, 58021, 136124), (18879, 58181, 58126, 137400), (19151, 58266, 58224, 138387), (19383, 58337, 58301, 139222),
  (19604, 58404, 58370, 140014), (19904, 58494, 58449, 141081), (20167, 58571, 58532, 142010), (20479, 58662, 58617, 143104),
  (20792, 58751, 58707, 144194), (21095, 58837, 58794, 145241), (21389, 58919, 58878, 146249), (21683, 58999, 58959, 147251),
  (22028, 59093, 59046, 148418), (22364, 59182, 59138, 149545), (22720, 59275, 59229, 150731), (23087, 59370, 59323, 151944),
  (23505, 59476, 59423, 153313), (23854, 59563, 59520, 154447), (24253, 59661, 59613, 155733), (24734, 59777, 59720, 157270),
  (25127, 59871, 59824, 158514), (25508, 59959, 59915, 159712), (25879, 60045, 60002, 160869), (26261, 60131, 60088, 162052),
  (26664, 60221, 60177, 163291), (27037, 60303, 60263, 164429), (27472, 60398, 60351, 165746), (27857, 60480, 60439, 166904),
  (28283, 60570, 60525, 168175), (28679, 60652, 60611, 169348), (29137, 60745, 60699, 170695), (29586, 60836, 60791, 172005),
  (30046, 60927, 60882, 173337), (30434, 61003, 60965, 174453), (30843, 61082, 61042, 175621), (31242, 61158, 61120, 176754),
  (31672, 61238, 61198, 177966), (32103, 61318, 61279, 179173), (32504, 61392, 61355, 180288), (32957, 61473, 61433, 181540),
  (33421, 61556, 61515, 182814), (33918, 61643, 61600, 184168), (34468, 61738, 61691, 185655), (34988, 61827, 61783, 187050),
  (35539, 61919, 61873, 188517), (36103, 62012, 61966, 190007), (36625, 62097, 62055, 191376), (37137, 62179, 62138, 192709),
  (37702, 62268, 62224, 194170), (38321, 62365, 62317, 195757), (38879, 62450, 62407, 197177), (39426, 62533, 62491, 198559),
  (40005, 62619, 62576, 200012), (40575, 62702, 62661, 201432), (41102, 62779, 62741, 202736), (41620, 62853, 62816, 204009),
  (42190, 62933, 62893, 205402), (42805, 63018, 62976, 206893), (43518, 63116, 63067, 208609), (44158, 63202, 63159, 210138),
  (44808, 63289, 63246, 211679), (45470, 63375, 63332, 213236), (46101, 63457, 63416, 214711), (46711, 63535, 63496, 216127),
  (47332, 63613, 63574, 217559), (47910, 63684, 63649, 218883), (48522, 63759, 63722, 220277), (49112, 63831, 63795, 221612),
  (49736, 63905, 63868, 223015), (50382, 63982, 63944, 224459), (51083, 64063, 64023, 226015), (51732, 64138, 64101, 227446),
  (52446, 64219, 64178, 229010)]

set_option maxRecDepth 100000 in
theorem p3_1 : p3Run (2657, 46594, 51546, 384, 398563476633197, 398543054210364) rows3_1 =
    some (52446, 64219, 229010, 5356, 5391135777912721, 5391009774790029) := by
  decide +kernel

set_option maxRecDepth 100000 in
def rows3_2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (53128, 64295, 64257, 230495), (53834, 64373, 64334, 232021), (54540, 64450, 64412, 233538), (55257, 64527, 64489, 235068),
  (55976, 64604, 64566, 236592), (56718, 64682, 64643, 238155), (57493, 64762, 64722, 239776), (58336, 64848, 64805, 241528),
  (59202, 64935, 64891, 243314), (60092, 65023, 64979, 245136), (60994, 65111, 65067, 246969), (61876, 65196, 65154, 248748),
  (62725, 65276, 65236, 250449), (63553, 65354, 65315, 252097), (64381, 65430, 65392, 253734), (65222, 65507, 65469, 255385),
  (66041, 65581, 65544, 256984), (66905, 65658, 65619, 258660), (67715, 65729, 65693, 260221), (68581, 65804, 65766, 261879),
  (69438, 65877, 65841, 263510), (70261, 65947, 65912, 265067), (71074, 66015, 65981, 266597), (71911, 66084, 66050, 268162),
  (72815, 66158, 66121, 269842), (73721, 66231, 66195, 271516), (74650, 66305, 66268, 273221), (75570, 66377, 66341, 274899),
  (76512, 66451, 66414, 276608), (77456, 66523, 66487, 278309), (78379, 66593, 66558, 279962), (79358, 66666, 66630, 281705),
  (80306, 66737, 66702, 283383), (81287, 66808, 66773, 285108), (82287, 66881, 66845, 286857), (83287, 66952, 66916, 288594),
  (84287, 67022, 66987, 290322), (85287, 67092, 67057, 292039), (86287, 67161, 67127, 293746), (87287, 67229, 67195, 295443),
  (88287, 67296, 67263, 297131), (89287, 67363, 67330, 298809), (90286, 67429, 67396, 300476), (91286, 67494, 67461, 302135),
  (92286, 67558, 67526, 303786), (93286, 67622, 67590, 305427), (94286, 67685, 67653, 307060), (95286, 67747, 67716, 308684),
  (96286, 67809, 67778, 310299), (97286, 67870, 67840, 311907), (98286, 67930, 67900, 313505), (99286, 67990, 67960, 315096),
  (100286, 68049, 68020, 316679), (101286, 68108, 68079, 318254), (102286, 68166, 68137, 319821)]

set_option maxRecDepth 100000 in
theorem p3_2 : p3Run (52446, 64219, 229010, 5356, 5391135777912721, 5391009774790029) rows3_2 =
    some (102286, 68166, 319821, 9796, 9827236608488201, 9827035813739899) := by
  decide +kernel

set_option maxRecDepth 100000 in
def rows3_3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (103286, 68224, 68195, 321381), (104286, 68281, 68252, 322933), (105286, 68337, 68309, 324478), (106286, 68393, 68365, 326015),
  (107286, 68448, 68421, 327545), (108286, 68503, 68476, 329068), (109286, 68557, 68530, 330584), (110286, 68611, 68584, 332093),
  (111286, 68664, 68638, 333595), (112286, 68717, 68691, 335091), (113286, 68770, 68744, 336579), (114286, 68822, 68796, 338062),
  (115286, 68873, 68847, 339537), (116286, 68924, 68899, 341007), (117286, 68975, 68950, 342470), (118286, 69025, 69000, 343927),
  (119286, 69075, 69050, 345378), (120286, 69124, 69099, 346822), (121286, 69173, 69149, 348261), (122286, 69221, 69197, 349694),
  (123286, 69270, 69246, 351121), (124286, 69317, 69294, 352542), (125286, 69365, 69341, 353957), (126286, 69412, 69388, 355367),
  (127286, 69458, 69435, 356771), (128286, 69505, 69481, 358170), (129286, 69550, 69528, 359563), (130286, 69596, 69573, 360951),
  (131286, 69641, 69619, 362334), (132286, 69686, 69664, 363711), (133286, 69730, 69708, 365083), (134286, 69775, 69753, 366450),
  (135286, 69818, 69797, 367812), (136286, 69862, 69840, 369169), (137286, 69905, 69884, 370521), (138286, 69948, 69927, 371868),
  (139286, 69991, 69969, 373210), (140286, 70033, 70012, 374547), (141286, 70075, 70054, 375880), (142286, 70117, 70096, 377208),
  (143286, 70158, 70137, 378531), (144286, 70199, 70179, 379849), (145286, 70240, 70220, 381164), (146286, 70280, 70260, 382473),
  (147286, 70321, 70301, 383778), (148286, 70361, 70341, 385079), (149286, 70400, 70381, 386375), (150286, 70440, 70420, 387667),
  (151286, 70479, 70459, 388955)]

set_option maxRecDepth 100000 in
theorem p3_3 : p3Run (102286, 68166, 319821, 9796, 9827236608488201, 9827035813739899) rows3_3 =
    some (151286, 70479, 388955, 13958, 14000010097692642, 13999740691391786) := by
  decide +kernel

set_option maxRecDepth 100000 in
def rows3_4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (152286, 70518, 70499, 390238), (153286, 70557, 70537, 391517), (154286, 70595, 70576, 392792), (155286, 70633, 70614, 394063),
  (156286, 70671, 70652, 395330), (157286, 70709, 70690, 396592), (158286, 70746, 70728, 397851), (159286, 70784, 70765, 399106),
  (160286, 70821, 70802, 400357), (161286, 70857, 70839, 401604), (162286, 70894, 70876, 402847), (163286, 70930, 70912, 404086),
  (164286, 70966, 70948, 405322), (165286, 71002, 70984, 406553), (166286, 71038, 71020, 407781), (167286, 71073, 71055, 409006),
  (168286, 71108, 71091, 410226), (169286, 71143, 71126, 411443), (170286, 71178, 71161, 412657), (171286, 71213, 71195, 413867),
  (172286, 71247, 71230, 415073), (173286, 71281, 71264, 416276), (174286, 71315, 71298, 417475), (175286, 71349, 71332, 418671),
  (176286, 71383, 71366, 419864), (177286, 71416, 71400, 421053), (178286, 71449, 71433, 422239), (179286, 71482, 71466, 423421),
  (180286, 71515, 71499, 424600), (181286, 71548, 71532, 425776), (182286, 71581, 71564, 426949), (183286, 71613, 71597, 428119),
  (184286, 71645, 71629, 429285), (185286, 71677, 71661, 430448), (186286, 71709, 71693, 431608), (187286, 71740, 71725, 432765),
  (188286, 71772, 71756, 433919), (189286, 71803, 71788, 435070), (190286, 71834, 71819, 436217), (191286, 71865, 71850, 437362),
  (192286, 71896, 71881, 438504), (193286, 71927, 71912, 439643), (194286, 71957, 71942, 440778), (195286, 71988, 71972, 441911),
  (196286, 72018, 72003, 443041), (197286, 72048, 72033, 444168), (198286, 72078, 72063, 445293), (199286, 72107, 72093, 446414),
  (200286, 72137, 72122, 447533), (201286, 72166, 72152, 448649)]

set_option maxRecDepth 100000 in
theorem p3_4 : p3Run (151286, 70479, 388955, 13958, 14000010097692642, 13999740691391786) rows3_4 =
    some (201286, 72166, 448649, 18083, 18140511864737963, 18140176705348451) := by
  decide +kernel

set_option maxRecDepth 100000 in
def rows3_5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (202286, 72196, 72181, 449762), (203286, 72225, 72210, 450872), (204286, 72254, 72239, 451980), (205286, 72283, 72268, 453084),
  (206286, 72311, 72297, 454187), (207286, 72340, 72326, 455286), (208286, 72368, 72354, 456383), (209286, 72397, 72383, 457477),
  (210286, 72425, 72411, 458569), (211286, 72453, 72439, 459658), (212286, 72481, 72467, 460745), (213286, 72509, 72495, 461828),
  (214286, 72536, 72522, 462910), (215286, 72564, 72550, 463989), (216286, 72591, 72578, 465065), (217286, 72618, 72605, 466139),
  (218286, 72646, 72632, 467210), (219286, 72673, 72659, 468279), (220286, 72699, 72686, 469346), (221286, 72726, 72713, 470410),
  (222286, 72753, 72740, 471472), (223286, 72779, 72766, 472531), (224286, 72806, 72793, 473588), (225286, 72832, 72819, 474643),
  (226286, 72858, 72845, 475695), (227286, 72884, 72871, 476745), (228286, 72910, 72897, 477792), (229286, 72936, 72923, 478838),
  (230286, 72962, 72949, 479881), (231286, 72987, 72975, 480922), (232286, 73013, 73000, 481960), (233286, 73038, 73026, 482996),
  (234286, 73064, 73051, 484030), (235286, 73089, 73076, 485062), (236286, 73114, 73101, 486092), (237286, 73139, 73126, 487120),
  (238286, 73164, 73151, 488145), (239286, 73188, 73176, 489168), (240286, 73213, 73201, 490189), (241286, 73238, 73225, 491208),
  (242286, 73262, 73250, 492225), (243286, 73286, 73274, 493240), (244286, 73311, 73298, 494252), (245286, 73335, 73323, 495263),
  (246286, 73359, 73347, 496272), (247286, 73383, 73371, 497278), (248286, 73407, 73395, 498283), (249286, 73430, 73418, 499285),
  (250286, 73454, 73442, 500285), (251286, 73478, 73466, 501284)]

set_option maxRecDepth 100000 in
theorem p3_5 : p3Run (201286, 72166, 448649, 18083, 18140511864737963, 18140176705348451) rows3_5 =
    some (251286, 73478, 501284, 22143, 22196616804008472, 22196226921282851) := by
  decide +kernel

set_option maxRecDepth 100000 in
def rows3_6 : List (ℕ × ℕ × ℕ × ℕ) := [
  (252286, 73501, 73489, 502280), (253286, 73524, 73513, 503275), (254286, 73548, 73536, 504267), (255286, 73571, 73559, 505258),
  (256286, 73594, 73582, 506246), (257286, 73617, 73605, 507233), (258286, 73640, 73628, 508218), (259286, 73663, 73651, 509201),
  (260286, 73685, 73674, 510182), (261286, 73708, 73697, 511161), (262286, 73731, 73719, 512138), (263286, 73753, 73742, 513114),
  (264286, 73776, 73764, 514087), (265286, 73798, 73787, 515059), (266286, 73820, 73809, 516029), (267286, 73842, 73831, 516997),
  (268286, 73864, 73853, 517963), (269286, 73886, 73875, 518927), (270286, 73908, 73897, 519890), (271286, 73930, 73919, 520851),
  (272286, 73952, 73941, 521810), (273286, 73973, 73963, 522767), (274286, 73995, 73984, 523723), (275286, 74017, 74006, 524677),
  (276286, 74038, 74027, 525629), (277286, 74059, 74049, 526579), (278286, 74081, 74070, 527528), (279286, 74102, 74091, 528475),
  (280286, 74123, 74112, 529420), (281286, 74144, 74133, 530364), (282286, 74165, 74154, 531305), (283286, 74186, 74175, 532246),
  (284286, 74207, 74196, 533184), (285286, 74227, 74217, 534121), (286286, 74248, 74238, 535057), (287286, 74269, 74258, 535990),
  (288286, 74289, 74279, 536922), (289286, 74310, 74299, 537853), (290286, 74330, 74320, 538781), (291286, 74350, 74340, 539709),
  (292286, 74371, 74361, 540634), (293286, 74391, 74381, 541558), (294286, 74411, 74401, 542481), (295286, 74431, 74421, 543402),
  (296286, 74451, 74441, 544321), (297286, 74471, 74461, 545239), (298286, 74491, 74481, 546155), (299286, 74511, 74501, 547070),
  (300286, 74530, 74520, 547983)]

set_option maxRecDepth 100000 in
theorem p3_6 : p3Run (251286, 73478, 501284, 22143, 22196616804008472, 22196226921282851) rows3_6 =
    some (300286, 74530, 547983, 26018, 26108552238212435, 26108115906278318) := by
  decide +kernel

set_option maxRecDepth 100000 in
def rows3_7 : List (ℕ × ℕ × ℕ × ℕ) := [
  (301286, 74550, 74540, 548895), (302286, 74569, 74560, 549805), (303286, 74589, 74579, 550714), (304286, 74608, 74599, 551621),
  (305286, 74628, 74618, 552526), (306286, 74647, 74637, 553431), (307286, 74666, 74657, 554333), (308286, 74686, 74676, 555235),
  (309286, 74705, 74695, 556134), (310286, 74724, 74714, 557033), (311286, 74743, 74733, 557930), (312286, 74762, 74752, 558825),
  (313286, 74781, 74771, 559719), (314286, 74799, 74790, 560612), (315286, 74818, 74809, 561503), (316286, 74837, 74828, 562393),
  (317286, 74856, 74846, 563281), (318286, 74874, 74865, 564168), (319286, 74893, 74884, 565053), (320286, 74911, 74902, 565938),
  (321286, 74930, 74920, 566820), (322286, 74948, 74939, 567702), (323286, 74966, 74957, 568582), (324286, 74985, 74975, 569461),
  (325286, 75003, 74994, 570338), (326286, 75021, 75012, 571214), (327286, 75039, 75030, 572089), (328286, 75057, 75048, 572962),
  (329286, 75075, 75066, 573834), (330286, 75093, 75084, 574705), (331286, 75111, 75102, 575574), (332286, 75129, 75120, 576442),
  (333286, 75146, 75137, 577309), (334286, 75164, 75155, 578174), (335286, 75182, 75173, 579038), (336286, 75199, 75191, 579901),
  (337286, 75217, 75208, 580763), (338286, 75234, 75226, 581623), (339286, 75252, 75243, 582482), (340286, 75269, 75260, 583340),
  (341286, 75287, 75278, 584196), (342286, 75304, 75295, 585052), (343286, 75321, 75312, 585906), (344286, 75338, 75330, 586758),
  (345286, 75355, 75347, 587610), (346286, 75372, 75364, 588460), (347286, 75390, 75381, 589309), (348286, 75407, 75398, 590157),
  (349286, 75423, 75415, 591004), (350286, 75440, 75432, 591849)]

set_option maxRecDepth 100000 in
theorem p3_7 : p3Run (300286, 74530, 547983, 26018, 26108552238212435, 26108115906278318) rows3_7 =
    some (350286, 75440, 591849, 29996, 30048279526565062, 30047791662464947) := by
  decide +kernel

set_option maxRecDepth 100000 in
def rows3_8 : List (ℕ × ℕ × ℕ × ℕ) := [
  (351286, 75457, 75449, 592693), (352286, 75474, 75466, 593536), (353286, 75491, 75482, 594378), (354286, 75507, 75499, 595219),
  (355286, 75524, 75516, 596058), (356286, 75541, 75532, 596896), (357286, 75557, 75549, 597734), (358286, 75574, 75566, 598569),
  (359286, 75590, 75582, 599404), (360286, 75607, 75598, 600238), (361286, 75623, 75615, 601070), (362286, 75639, 75631, 601901),
  (363286, 75656, 75648, 602732), (364286, 75672, 75664, 603561), (365286, 75688, 75680, 604388), (366286, 75704, 75696, 605215),
  (367286, 75720, 75712, 606041), (368286, 75736, 75728, 606865), (369286, 75752, 75744, 607689), (370286, 75768, 75760, 608511),
  (371286, 75784, 75776, 609332), (372286, 75800, 75792, 610152), (373286, 75816, 75808, 610971), (374286, 75832, 75824, 611789),
  (375286, 75848, 75840, 612605), (376286, 75863, 75856, 613421), (377286, 75879, 75871, 614236), (378286, 75895, 75887, 615049),
  (379286, 75910, 75903, 615861), (380286, 75926, 75918, 616673), (381286, 75941, 75934, 617483), (382286, 75957, 75949, 618292),
  (383286, 75972, 75965, 619100), (384286, 75988, 75980, 619908), (385286, 76003, 75995, 620714), (386286, 76018, 76011, 621519),
  (387286, 76034, 76026, 622323), (388286, 76049, 76041, 623125), (389286, 76064, 76057, 623927), (390286, 76079, 76072, 624728),
  (391286, 76094, 76087, 625528), (392286, 76110, 76102, 626327), (393286, 76125, 76117, 627125), (394286, 76140, 76132, 627921),
  (395286, 76155, 76147, 628717), (396286, 76169, 76162, 629512), (397286, 76184, 76177, 630306), (398286, 76199, 76192, 631099),
  (399286, 76214, 76207, 631890), (400000, 76225, 76219, 632455)]

set_option maxRecDepth 100000 in
theorem p3_8 : p3Run (350286, 75440, 591849, 29996, 30048279526565062, 30047791662464947) rows3_8 =
    some (400000, 76225, 632455, 33860, 33921861548502358, 33921318822616743) := by
  decide +kernel

end A38098Pi

theorem OMA.solution : OMA.R_OeisA38098_conjecture1_R1_H2_R1_H3_R1.H3 := by
  have h2 := A38098Pi.p2Run_sound _ _ _ _ _ _ _ _ _ A38098Pi.p2_check A38098Pi.inv_start
  have g0 : A38098Pi.Good 2657 46594 51546 384 398563476633197 398543054210364 :=
    ⟨le_rfl, A38098Pi.pi_2657, by norm_num, h2⟩
  obtain ⟨g1, b1⟩ := A38098Pi.seg A38098Pi.p3_1 g0 (by norm_num)
  obtain ⟨g2, b2⟩ := A38098Pi.seg A38098Pi.p3_2 g1 (by norm_num)
  obtain ⟨g3, b3⟩ := A38098Pi.seg A38098Pi.p3_3 g2 (by norm_num)
  obtain ⟨g4, b4⟩ := A38098Pi.seg A38098Pi.p3_4 g3 (by norm_num)
  obtain ⟨g5, b5⟩ := A38098Pi.seg A38098Pi.p3_5 g4 (by norm_num)
  obtain ⟨g6, b6⟩ := A38098Pi.seg A38098Pi.p3_6 g5 (by norm_num)
  obtain ⟨g7, b7⟩ := A38098Pi.seg A38098Pi.p3_7 g6 (by norm_num)
  obtain ⟨-, b8⟩ := A38098Pi.seg A38098Pi.p3_8 g7 (by norm_num)
  intro x hx1 hx2
  have c2 := A38098Pi.bd_join b1 b2
  have c3 := A38098Pi.bd_join c2 b3
  have c4 := A38098Pi.bd_join c3 b4
  have c5 := A38098Pi.bd_join c4 b5
  have c6 := A38098Pi.bd_join c5 b6
  have c7 := A38098Pi.bd_join c6 b7
  have c8 := A38098Pi.bd_join c7 b8
  exact c8 x (by exact_mod_cast hx1) (by exact_mod_cast hx2)
