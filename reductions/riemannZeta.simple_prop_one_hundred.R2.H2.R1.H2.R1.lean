import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R2_H2_R1
import Mathlib

-- Credit: @William7743
/-
# Fejér bounds for pairs of zeta ordinates

Motivation from pair correlation and the energy of zeros
  https://arxiv.org/abs/2608.13637
  https://arxiv.org/abs/2609.02882

The hypotheses below concern the raw ordinate sum, with no horizontal
weight. They are additional analytic estimates. No theorem from those
papers is assumed to imply them.

For fixed B, the triangular integral equals a sum with a nonnegative
sinc-squared kernel. On gaps at most 1/T its argument tends uniformly to
zero. The bounded unit band costs O(1/B) after normalization. We can
choose B before T and do not need a uniform estimate as B varies with T.
All zeros carry their multiplicities and the diagonal is included.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R2_H2_R1_H2_R1

open Finset Filter

/-- Fourier transform of the triangular weight, including the diagonal. -/
lemma triangle_cosine (B d : ℝ) (hB : 0 < B) :
    2 * (∫ u in (0 : ℝ)..B, (B - u) * Real.cos (u * d)) =
      B ^ 2 * Real.sinc (B * d / 2) ^ 2 := by
  by_cases hd : d = 0
  · subst d
    simp only [mul_zero, Real.cos_zero, mul_one, zero_div, Real.sinc_zero, one_pow]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun u : ℝ => u) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  let F := fun u : ℝ => (B - u) * Real.sin (u * d) / d - Real.cos (u * d) / d ^ 2
  have hF (u : ℝ) : HasDerivAt F ((B - u) * Real.cos (u * d)) u := by
    have hu := hasDerivAt_id' u
    have hv := hu.mul_const d
    convert! ((((hu.const_sub B).mul hv.sin).div_const d).sub
      (hv.cos.div_const (d ^ 2))) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun u _ => hF u)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin : 1 - Real.cos (B * d) = 2 * Real.sin (B * d / 2) ^ 2 := by
    have hc := Real.cos_two_mul' (B * d / 2)
    rw [show 2 * (B * d / 2) = B * d by ring] at hc
    linarith [Real.sin_sq_add_cos_sq (B * d / 2)]
  simp only [F, sub_self, zero_mul, zero_div, Real.sin_zero, mul_zero, Real.cos_zero,
    Real.sinc_of_ne_zero (show B * d / 2 ≠ 0 by positivity)]
  field_simp
  linarith

/-- The square modulus of the ordinate sum is an ordered cosine sum. -/
lemma expand_energy {ι : Type*} (Z : Finset ι) (m y : ι → ℝ) (L u : ℝ) :
    (∑ z ∈ Z, m z * Real.cos (u * (L * y z))) ^ 2 +
      (∑ z ∈ Z, m z * Real.sin (u * (L * y z))) ^ 2 =
      ∑ z ∈ Z, ∑ w ∈ Z, m z * m w * Real.cos (u * (L * (y w - y z))) := by
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [mul_sub, mul_sub, Real.cos_sub]
  ring

/-- Exact Fejér identity for arbitrary finite weighted data. -/
lemma integrated_energy {ι : Type*} (Z : Finset ι) (m y : ι → ℝ) (L B : ℝ)
    (hB : 0 < B) :
    2 * (∫ u in (0 : ℝ)..B, (B - u) *
      ((∑ z ∈ Z, m z * Real.cos (u * (L * y z))) ^ 2 +
        (∑ z ∈ Z, m z * Real.sin (u * (L * y z))) ^ 2)) =
      B ^ 2 * (∑ z ∈ Z, ∑ w ∈ Z, m z * m w *
        Real.sinc (B * (L * (y w - y z)) / 2) ^ 2) := by
  let G := fun (z w : ι) (u : ℝ) =>
    m z * m w * ((B - u) * Real.cos (u * (L * (y w - y z))))
  have hg (z w : ι) : Continuous (G z w) := by unfold G; fun_prop
  have hs (z : ι) : Continuous (fun u => ∑ w ∈ Z, G z w u) :=
    continuous_finsetSum _ fun w _ => hg z w
  have he (u : ℝ) : (B - u) *
      ((∑ z ∈ Z, m z * Real.cos (u * (L * y z))) ^ 2 +
        (∑ z ∈ Z, m z * Real.sin (u * (L * y z))) ^ 2) =
      ∑ z ∈ Z, ∑ w ∈ Z, G z w u := by
    rw [expand_energy]
    simp only [mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    unfold G
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun z _ => (hs z).intervalIntegrable _ _),
    mul_sum, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [intervalIntegral.integral_finsetSum (fun w _ => (hg z w).intervalIntegrable _ _),
    mul_sum, mul_sum]
  apply sum_congr rfl
  intro w _
  unfold G
  rw [intervalIntegral.integral_const_mul, mul_left_comm, triangle_cosine _ _ hB]
  ring

/-- On any fixed bandwidth the kernel tends to one uniformly on the
closed microscopic window. This statement has no zeta hypotheses. -/
lemma close_kernel (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℝ, |d| ≤ 1 / T →
      1 - ε ≤ Real.sinc (B * (Real.log T * d) / 2) ^ 2 := by
  have hc : Continuous (fun t => Real.sinc t ^ 2) := Real.continuous_sinc.pow 2
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  have hlim := Real.isLittleO_log_id_atTop.bound (show 0 < δ / B by positivity)
  filter_upwards [hlim, eventually_ge_atTop (1 : ℝ)] with T ht hT d h
  have hpos : 0 < T := by linarith
  have hlog := Real.log_nonneg hT
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_pos hpos] at ht
  have hx : dist (B * (Real.log T * d) / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_mul, abs_of_pos hB,
      abs_of_nonneg hlog, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ B * (δ / B * T * (1 / T)) / 2 := by gcongr
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  have hh := hd hx
  simp only [Real.dist_eq, Real.sinc_zero, one_pow, abs_lt] at hh
  linarith [hh.1]

/-- Discard the nonnegative contribution of distant pairs. The data
may have repeated ordinates, and both orders of each pair count. -/
lemma pair_lower {ι : Type*} (Z : Finset ι) (m y : ι → ℝ) (hm : ∀ z, 0 ≤ m z)
    (L B r ε : ℝ) (hB : 0 < B)
    (hclose : ∀ d : ℝ, |d| ≤ r → 1 - ε ≤ Real.sinc (B * (L * d) / 2) ^ 2) :
    B ^ 2 * ((1 - ε) *
      (∑ z ∈ Z, m z * (∑ w ∈ Z.filter (fun w => |y w - y z| ≤ r), m w))) ≤
      2 * (∫ u in (0 : ℝ)..B, (B - u) *
        ((∑ z ∈ Z, m z * Real.cos (u * (L * y z))) ^ 2 +
        (∑ z ∈ Z, m z * Real.sin (u * (L * y z))) ^ 2)) := by
  rw [integrated_energy Z m y L B hB]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [sum_filter, mul_sum, mul_sum]
  apply sum_le_sum
  intro w _
  by_cases h : |y w - y z| ≤ r
  · rw [if_pos h, mul_comm (1 - ε)]
    exact mul_le_mul_of_nonneg_left (hclose _ h) (mul_nonneg (hm z) (hm w))
  · rw [if_neg h, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (hm z) (hm w)) (sq_nonneg _)

/-- A bounded amount of low-frequency energy costs only O(1/B)
after normalization by the area of the triangular kernel. -/
lemma band_upper (P : ℝ → ℝ) (hc : Continuous P) (hp : ∀ u, 0 ≤ P u)
    {B C M ε : ℝ} (hB : 1 ≤ B) (hM : 0 ≤ M) (hsize : 2 * C ≤ ε * B)
    (hl : (∫ u in (0 : ℝ)..1, P u) ≤ C * M)
    (hh : 2 * (∫ u in (1 : ℝ)..B, (B - u) * P u) ≤ B ^ 2 * ((1 + ε) * M)) :
    2 * (∫ u in (0 : ℝ)..B, (B - u) * P u) ≤ B ^ 2 * ((1 + 2 * ε) * M) := by
  have hB0 : 0 ≤ B := by linarith
  have hi : Continuous (fun u => (B - u) * P u) := by fun_prop
  have hlow : 2 * (∫ u in (0 : ℝ)..1, (B - u) * P u) ≤ B ^ 2 * (ε * M) := by
    calc
      _ ≤ 2 * (∫ u in (0 : ℝ)..1, B * P u) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact intervalIntegral.integral_mono_on zero_le_one (hi.intervalIntegrable _ _)
          ((continuous_const.mul hc).intervalIntegrable _ _)
          (fun u hu => mul_le_mul_of_nonneg_right (sub_le_self _ hu.1) (hp u))
      _ = 2 * (B * (∫ u in (0 : ℝ)..1, P u)) := by rw [intervalIntegral.integral_const_mul]
      _ ≤ 2 * (B * (C * M)) := by gcongr
      _ = B * M * (2 * C) := by ring
      _ ≤ B * M * (ε * B) := by gcongr
      _ = _ := by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 1)
    (hi.intervalIntegrable 1 B), mul_add]
  exact (add_le_add hlow hh).trans_eq (by ring)

/-- Choose the loss so the final natural-number ratio has no rounding error. -/
lemma recover_ratio {j ε B X M : ℝ} (hj : 1 ≤ j) (hB : 0 < B)
    (he : ε = 1 / (3 * j + 1))
    (h : B ^ 2 * ((1 - ε) * X) ≤ B ^ 2 * ((1 + 2 * ε) * M)) :
    j * X ≤ (j + 1) * M := by
  have hj0 : 0 < j := by linarith
  have hε : 0 < 1 - ε := by
    rw [he, sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  have heq : j * (1 + 2 * ε) = (j + 1) * (1 - ε) := by
    rw [he]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hε
  calc
    _ = j * ((1 - ε) * X) := by ring
    _ ≤ j * ((1 + 2 * ε) * M) := mul_le_mul_of_nonneg_left
      (le_of_mul_le_mul_left h (by positivity)) hj0.le
    _ = _ := by rw [← mul_assoc, heq]; ring

open ZetaZeros
open scoped Classical

/-- The integral of the raw squared modulus on the normalized unit band
is bounded by a constant times the total multiplicity. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
      let m := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ)
      let P := fun u : ℝ =>
        (∑ z ∈ Z, m z * Real.cos (u * (Real.log T * z.im))) ^ 2 +
        (∑ z ∈ Z, m z * Real.sin (u * (Real.log T * z.im))) ^ 2
      (∫ u in (0 : ℝ)..1, P u) ≤ C * ∑ z ∈ Z, m z

/-- A one-sided triangular mean on the upper band. For each accuracy it
suffices to have arbitrarily large fixed bandwidths, before taking T large. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, ∃ B : ℝ, max 1 A ≤ B ∧ ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
      let m := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ)
      let P := fun u : ℝ =>
        (∑ z ∈ Z, m z * Real.cos (u * (Real.log T * z.im))) ^ 2 +
        (∑ z ∈ Z, m z * Real.sin (u * (Real.log T * z.im))) ^ 2
      2 * (∫ u in (1 : ℝ)..B, (B - u) * P u) ≤
        B ^ 2 * ((1 + ε) * ∑ z ∈ Z, m z)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R2_H2_R1.H2 := by
  rintro ⟨C, _, low⟩ high j hj
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  let ε : ℝ := 1 / (3 * (j : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨B, hB, upper⟩ := high ε he (2 * C / ε)
  obtain ⟨hb, hsize⟩ := max_le_iff.mp hB
  have hb' : 0 < B := by linarith
  have hsmall : 2 * C ≤ ε * B := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp hsize
  apply eventually_atTop.1
  filter_upwards [low, upper, close_kernel B ε hb' he] with T hl hh hclose
  intro Z hZ
  let m := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ)
  let P := fun u : ℝ =>
    (∑ z ∈ Z, m z * Real.cos (u * (Real.log T * z.im))) ^ 2 +
    (∑ z ∈ Z, m z * Real.sin (u * (Real.log T * z.im))) ^ 2
  have hc : Continuous P := by unfold P; fun_prop
  have hp (u : ℝ) : 0 ≤ P u := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm (z : ℂ) : 0 ≤ m z := Nat.cast_nonneg _
  have hM : 0 ≤ ∑ z ∈ Z, m z := sum_nonneg fun z _ => hm z
  have lower := pair_lower Z m Complex.im hm (Real.log T) B (1 / T) ε hb' hclose
  have bound := band_upper P hc hp hb hM hsmall (hl Z hZ) (hh Z hZ)
  have result := recover_ratio hj' hb' (show ε = 1 / (3 * (j : ℝ) + 1) from rfl)
    (lower.trans bound)
  unfold m at result
  exact_mod_cast result

end OMA.R_riemannZeta_simple_prop_one_hundred_R2_H2_R1_H2_R1
