import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The boundary of the Taylor-majorant disk

The same de la Vallée Poussin argument as in our other regularized boundary step
(PR #297131) applies using the prime ideal sieve of the present reduction (#285666).
At height zero we identify the required value directly with the Dedekind residue.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297131

noncomputable section

namespace OMA.RegularizedBoundary
open Complex Filter Set NumberField OMA.EulerSieveNonvanishing
open scoped NumberField Topology Classical

-- The local logarithmic argument is due to Michael Stoll and David Loeffler.
-- Adapted from Mathlib/NumberTheory/LSeries/Nonvanishing.lean (Apache 2.0).
private lemma re_log_comb_nonneg' {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
      0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert! (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring


private lemma factor_bound {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - (a : ℂ)‖ ^ 3 * ‖1 - a * z‖ ^ 4 * ‖1 - a * z ^ 2‖ ≤ 1 := by
  have hp := re_log_comb_nonneg' ha₀ ha₁ hz
  simp only [neg_re, log_re] at hp
  have h1 : ‖1 - (a : ℂ)‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact_mod_cast ha₁.ne'
  have h2 : ‖1 - (a : ℂ) * z‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact ne_of_apply_ne norm (by simp [hz, abs_of_nonneg ha₀, ha₁.ne'])
  have h3 : ‖1 - (a : ℂ) * z ^ 2‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact ne_of_apply_ne norm (by simp [hz, abs_of_nonneg ha₀, ha₁.ne'])
  refine (Real.log_nonpos_iff (by positivity)).mp ?_
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) h3,
    Real.log_mul (pow_ne_zero _ h1) (pow_ne_zero _ h2), Real.log_pow, Real.log_pow]
  push_cast
  linarith

private lemma factor_prime (n : ℕ) (hn : 1 < n) (x y : ℝ) (hx : 1 < x) :
    ‖1 - (n : ℂ) ^ (-(x : ℂ))‖ ^ 3 * ‖1 - (n : ℂ) ^ (-(x + I * y))‖ ^ 4 *
      ‖1 - (n : ℂ) ^ (-(x + 2 * I * y))‖ ≤ 1 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ha : (n : ℝ) ^ (-x) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), inv_lt_one_iff₀]
    exact .inr <| Real.one_lt_rpow hn' (by linarith)
  have hz : ‖(n : ℂ) ^ (-(I * y))‖ = 1 := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp
  have h := factor_bound (by positivity) ha hz
  rw [ofReal_cpow n.cast_nonneg, ofReal_natCast, ofReal_neg, ← cpow_nat_mul, ← cpow_add _ _ h0,
    ← cpow_add _ _ h0] at h
  simpa only [Nat.cast_ofNat, neg_add, mul_neg, mul_assoc] using h

variable (K : Type) [Field K] [NumberField K]

private abbrev PrimeIdeal := {P : Ideal (𝓞 K) // Prime P}

private lemma prime_norm (p : PrimeIdeal K) : 1 < Ideal.absNorm p.val := by
  have h0 : Ideal.absNorm p.val ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp p.property.ne_zero
  have h1 : Ideal.absNorm p.val ≠ 1 := fun h => p.property.not_isUnit
    (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  omega

private def prod (s : ℂ) (S : Finset (PrimeIdeal K)) :=
  ∏ p ∈ S, (1 - (Ideal.absNorm p.val : ℂ) ^ (-s))

private lemma prod_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S => prod K s S * dedekindZeta K s) atTop (𝓝 1) := by
  refine (sift_limit K hs).congr fun S => ?_
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod, Finset.prod_empty, one_mul, ← sum_eq_zeta K hs]
    apply tsum_congr
    intro J
    change (if ∀ p ∈ (∅ : Finset (PrimeIdeal K)), ¬p.val ∣ J then
      (Ideal.absNorm J : ℂ) ^ (-s) else 0) = _
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, if_true]
    rfl
  | @insert p S hp ih =>
    rw [sift_insert K hs S p hp, ih]
    unfold prod
    rw [Finset.prod_insert hp, mul_assoc]
    rfl

private lemma three_four_one (x y : ℝ) (hx : 1 < x) :
    1 ≤ ‖dedekindZeta K x‖ ^ 3 * ‖dedekindZeta K (x + I * y)‖ ^ 4 *
       ‖dedekindZeta K (x + 2 * I * y)‖ := by
  let z := (x : ℂ) + I * y
  let w := (x : ℂ) + 2 * I * y
  have h₀ := prod_limit K (s := x) (by simpa using hx)
  have h₁ := prod_limit K (s := z) (by simp [z, hx])
  have h₂ := prod_limit K (s := w) (by simp [w, hx])
  have ht := ((h₀.norm.pow 3).mul (h₁.norm.pow 4)).mul h₂.norm
  simp only [norm_one, one_pow, one_mul] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun S => ?_)
  have hp : ‖prod K x S‖ ^ 3 * ‖prod K z S‖ ^ 4 * ‖prod K w S‖ ≤ 1 := by
    simp only [prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_one (fun p _ => by positivity)
      (fun p _ => factor_prime _ (prime_norm K p) x y hx)
  simp only [norm_mul, mul_pow]
  convert mul_le_of_le_one_left (show 0 ≤ ‖dedekindZeta K x‖ ^ 3 * ‖dedekindZeta K z‖ ^ 4 *
    ‖dedekindZeta K w‖ by positivity) hp using 1
  ring


private lemma shift (z : ℂ) : Tendsto (fun x : ℝ => z + (x : ℂ)) (𝓝[>] 0) (𝓝 z) := by
  simpa using (tendsto_const_nhds (x := z)).add
    ((continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))

private lemma residue :
    Tendsto (fun x : ℝ => (x : ℂ) * dedekindZeta K (1 + x)) (𝓝[>] 0)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
  have ht : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0)))
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using lt_add_of_pos_right _ hx
  simpa [Function.comp_def] using (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp ht

variable {H : ℂ → ℂ}

private lemma cancel_shift {x : ℝ} (hx : 0 < x) (u v a b c : ℝ)
    (hv : 0 ≤ v) (h : 1 ≤ a ^ 3 * b ^ 4 * c) :
    u ^ 4 * v ≤ x * (x * a) ^ 3 * (x⁻¹ * (u * b)) ^ 4 * (v * c) := by
  calc
    _ ≤ u ^ 4 * v * (a ^ 3 * b ^ 4 * c) := le_mul_of_one_le_right (by positivity) h
    _ = _ := by field_simp

private lemma at_height (hH : Differentiable ℂ H)
    (h : ∀ s : ℂ, 1 < s.re → H s = (s - 1) * dedekindZeta K s)
    {t : ℝ} (ht : t ≠ 0) : H (1 + I * t) ≠ 0 := by
  let z := 1 + I * t
  let w := 1 + 2 * I * t
  have hz : z.re = 1 := by simp [z]
  have hw : w.re = 1 := by simp [w]
  have nz : z - 1 ≠ 0 := by simp [z, ht]
  have nw : w - 1 ≠ 0 := by simp [w, ht]
  intro hzero
  have hzero' : H z = 0 := hzero
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using ofReal_ne_zero.mpr hx.ne'
  have hd := ((hH z).hasDerivAt.tendsto_slope_zero.comp hc).norm
  have he := tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have L := (((shift z).sub_const 1).norm.pow 4).mul ((shift w).sub_const 1).norm
  have R := ((he.mul ((residue K).norm.pow 3)).mul (hd.pow 4)).mul
    ((hH.continuous.tendsto w).comp (shift w)).norm
  simp only [zero_mul] at R
  have hle : ‖z - 1‖ ^ 4 * ‖w - 1‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto L R ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_apply, id_eq]
    rw [hzero', sub_zero, h _ (by rw [add_re, hz, ofReal_re]; linarith),
      h _ (by rw [add_re, hw, ofReal_re]; linarith), norm_smul, norm_inv,
      norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hx.le]
    apply cancel_shift hx _ _ _ _ _ (norm_nonneg _)
    convert three_four_one K (1 + x) t (by linarith) using 1
    rw [ofReal_add, ofReal_one]
    dsimp [z, w]
    rw [add_right_comm 1 (I * _), add_right_comm 1 (2 * I * _)]
  exact (mul_pos (pow_pos (norm_pos_iff.mpr nz) _) (norm_pos_iff.mpr nw)).not_ge hle


end OMA.RegularizedBoundary

open Complex

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro K _ _ H hH h z hz
  by_cases ht : z.im = 0
  · have he : z = 1 := by apply Complex.ext <;> simp [hz, ht]
    rw [he]
    have hlim := (hH.continuous.comp continuous_ofReal).tendsto (1 : ℝ)
    simp only [Function.comp_apply, ofReal_one] at hlim
    have hres := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
    rw [tendsto_nhds_unique (hlim.mono_left nhdsWithin_le_nhds) (hres.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx using (h x hx).symm))]
    exact ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
  · have he : z = 1 + I * z.im := by apply Complex.ext <;> simp [hz]
    rw [he]
    exact OMA.RegularizedBoundary.at_height K hH h ht

end

