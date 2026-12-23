import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R1
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Nonvanishing of an entire continuation of the completed Dedekind germ

The identity theorem identifies any such continuation with the function constructed in
the parent reduction. At height zero its value is a nonzero multiple of the residue.
At every other height a zero would contradict the 3,4,1 Euler product bound after taking
the limit from the right using the derivative at the purported zero.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c2a0f5cb2ead58d08bdcef6d2fa2c5571adfb8b9/reductions/ERH.extended_riemann_hypothesis.R3.H2.R3.H2.R1.lean
-- The prime ideal sieve and the two gamma regularity lemmas are taken from that reduction.
noncomputable section

namespace OMA.EulerSieveNonvanishing

open Complex Filter Set NumberField Asymptotics
open NumberField.InfinitePlace
open scoped NumberField Topology NNReal ENNReal Classical

variable (K : Type*) [Field K] [NumberField K]

private abbrev ideals := Ideal (𝓞 K)
private abbrev fiber (n : ℕ) := {I : ideals K // Ideal.absNorm I = n}
private abbrev a (n : ℕ) := Nat.card (fiber K n)

-- The coefficient estimate is the one used in the earlier Mellin audit.
private theorem coeff_mean :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (a K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, a, fiber]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

private theorem series_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (a K n : ℂ)) s := by
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (a K n : ℝ))
    (r := 1) (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using coeff_mean K))
    (fun n => Nat.cast_nonneg _) zero_le_one hs
  simpa only [ofReal_natCast] using h

private def weight (s : ℂ) (I : ideals K) : ℂ := (Ideal.absNorm I : ℂ) ^ (-s)

private theorem weight_mul (s : ℂ) (I J : ideals K) :
    weight K s (I * J) = weight K s I * weight K s J := by
  simp only [weight, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]

private theorem term_eq {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    LSeries.term (fun k => (a K k : ℂ)) s n = (a K n : ℂ) * (n : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero' hs, cpow_neg, div_eq_mul_inv]

private abbrev fiberFintype (n : ℕ) : Fintype (fiber K n) :=
  (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).fintype

private theorem fiber_sum {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    (∑' I : fiber K n, weight K s I.val) = LSeries.term (fun k => (a K k : ℂ)) s n := by
  let _ := fiberFintype K n
  rw [term_eq K hs, tsum_fintype]
  simp [weight, fun I : fiber K n => I.property, a, Nat.card_eq_fintype_card, nsmul_eq_mul]

private theorem fiber_norm {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    (∑' I : fiber K n, ‖weight K s I.val‖) = ‖LSeries.term (fun k => (a K k : ℂ)) s n‖ := by
  let _ := fiberFintype K n
  rw [term_eq K hs, tsum_fintype, norm_mul]
  simp [weight, fun I : fiber K n => I.property, a, Nat.card_eq_fintype_card, nsmul_eq_mul]

private theorem norm_summable {s : ℂ} (hs : 1 < s.re) : Summable fun I => ‖weight K s I‖ := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  let F (n : ℕ) : Set (ideals K) := {I | Ideal.absNorm I = n}
  apply (summable_partition (s := F) (fun I => norm_nonneg _) ?_).2
  · refine ⟨fun n => ?_, ?_⟩
    · let _ := fiberFintype K n
      change Summable fun I : fiber K n => ‖weight K s I.val‖
      exact Summable.of_finite
    · change Summable fun n => ∑' I : fiber K n, ‖weight K s I.val‖
      simp_rw [fiber_norm K hs0]
      exact (series_summable K hs).norm
  · exact fun I => ⟨Ideal.absNorm I, rfl, fun _ h => h.symm⟩

private theorem sum_eq_zeta {s : ℂ} (hs : 1 < s.re) : (∑' I, weight K s I) = dedekindZeta K s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h := ((norm_summable K hs).of_norm.hasSum.tsum_fiberwise (fun I : ideals K => Ideal.absNorm I)).tsum_eq
  exact h.symm.trans (tsum_congr fun n => fiber_sum K hs0 n)

private abbrev primeIdeals := {P : ideals K // Prime P}

private def sift (s : ℂ) (S : Finset (primeIdeals K)) (I : ideals K) : ℂ := by
  classical
  exact if ∀ p ∈ S, ¬p.val ∣ I then weight K s I else 0

private theorem norm_sift_le (s : ℂ) (S : Finset (primeIdeals K)) (I : ideals K) :
    ‖sift K s S I‖ ≤ ‖weight K s I‖ := by
  classical
  unfold sift
  split <;> simp

private theorem sift_mul (s : ℂ) {S : Finset (primeIdeals K)} {p : primeIdeals K} (hp : p ∉ S)
    (I : ideals K) : sift K s S (p.val * I) = weight K s p.val * sift K s S I := by
  classical
  have he : (∀ q ∈ S, ¬q.val ∣ p.val * I) ↔ (∀ q ∈ S, ¬q.val ∣ I) := by
    constructor
    · intro h q hq hI
      exact h q hq (dvd_mul_of_dvd_right hI _)
    · intro h q hq hmul
      rcases q.property.dvd_or_dvd hmul with hqp | hqI
      · have heq : q = p := Subtype.ext (associated_iff_eq.mp (q.property.associated_of_dvd p.property hqp))
        exact hp (heq ▸ hq)
      · exact h q hq hqI
  simp only [sift, he, weight_mul]
  split <;> simp

private theorem sift_insert {s : ℂ} (hs : 1 < s.re) (S : Finset (primeIdeals K)) (p : primeIdeals K)
    (hp : p ∉ S) :
    (∑' I, sift K s (insert p S) I) = (1 - weight K s p.val) * (∑' I, sift K s S I) := by
  classical
  let omitted (I : ideals K) := if p.val ∣ I then sift K s S I else 0
  have hS := (norm_summable K hs).of_norm_bounded (norm_sift_le K s S)
  have hO : Summable omitted := (norm_summable K hs).of_norm_bounded fun I => by
    dsimp [omitted]; split
    · exact norm_sift_le K s S I
    · simp
  have hdiff (I : ideals K) : sift K s (insert p S) I = sift K s S I - omitted I := by
    by_cases h : p.val ∣ I <;> simp [sift, omitted, h]
  have hi : Function.Injective (fun I : ideals K => p.val * I) := mul_right_injective₀ p.property.ne_zero
  have hsupp : Function.support omitted ⊆ Set.range (fun I : ideals K => p.val * I) := by
    intro I hI
    by_contra h
    have hn : ¬p.val ∣ I := fun ⟨d, hd⟩ => h ⟨d, hd.symm⟩
    exact hI (if_neg hn)
  have hsum : (∑' I, omitted I) = weight K s p.val * (∑' I, sift K s S I) := by
    rw [← hi.tsum_eq hsupp, ← tsum_mul_left]
    apply tsum_congr
    intro I
    simpa [omitted] using sift_mul K s hp I
  simp_rw [hdiff]
  rw [hS.tsum_sub hO, hsum, sub_mul, one_mul]

private theorem sift_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S : Finset (primeIdeals K) => ∑' I, sift K s S I) atTop (𝓝 1) := by
  classical
  let g (I : ideals K) : ℂ := if I = 1 then 1 else 0
  have hg : (∑' I, g I) = 1 := by simp [g]
  rw [← hg]
  apply tendsto_tsum_of_dominated_convergence (norm_summable K hs)
  · intro I
    refine (tendsto_congr' ?_).2 (tendsto_const_nhds (x := g I))
    by_cases h1 : I = 1
    · subst I
      exact Filter.Eventually.of_forall fun S => by
        have h : ∀ q ∈ S, ¬(q : primeIdeals K).val ∣ (1 : ideals K) := fun q _ => q.property.not_dvd_one
        change (if ∀ q ∈ S, ¬q.val ∣ (1 : ideals K) then weight K s 1 else 0) = g 1
        rw [if_pos h]
        simp [weight, g]
    · by_cases h0 : I = 0
      · subst I
        have hs' : -s ≠ 0 := neg_ne_zero.mpr (by rintro rfl; norm_num at hs)
        exact Filter.Eventually.of_forall fun S => by simp [sift, weight, g, zero_cpow hs']
      · have hu : ¬IsUnit I := fun h => h1 (by simpa only [Ideal.one_eq_top] using Ideal.isUnit_iff.mp h)
        obtain ⟨P, hirr, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
        let p : primeIdeals K := ⟨P, hirr.prime⟩
        filter_upwards [eventually_finset_mem_atTop p] with S hS
        have hbad : ¬∀ q ∈ S, ¬q.val ∣ I := fun h => (h p hS) hd
        change (if ∀ q ∈ S, ¬q.val ∣ I then weight K s I else 0) = if I = 1 then 1 else 0
        rw [if_neg hbad, if_neg h1]
  · exact Filter.Eventually.of_forall fun S I => norm_sift_le K s S I

end OMA.EulerSieveNonvanishing

namespace OMA.DedekindBoundary
open Complex Filter Set NumberField NumberField.InfinitePlace OMA.EulerSieveNonvanishing
open scoped NumberField Topology Classical

private theorem gammaR_differentiableAt {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Gammaℝ w := by
  have h := (differentiable_Gammaℝ_inv w).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hw))
  simpa only [Pi.inv_def, inv_inv] using h

private theorem gammaC_differentiableAt {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Gammaℂ w := by
  rw [show Gammaℂ = fun w => Gammaℝ w * Gammaℝ (w + 1) from
    funext fun w => (Gammaℝ_mul_Gammaℝ_add_one w).symm]
  have hw1 : 0 < (w + 1).re := by rw [add_re, one_re]; linarith
  exact (gammaR_differentiableAt hw).mul
    ((gammaR_differentiableAt hw1).comp w (differentiableAt_id.add_const 1))

private def arch (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
    Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297131 (our Taylor-series boundary proof)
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

private lemma arch_regular {w : ℂ} (hw : 0 < w.re) :
    ContinuousAt (arch K) w ∧ arch K w ≠ 0 := by
  constructor
  · have he : DifferentiableAt ℂ
      (fun s : ℂ => Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ))) w :=
      (differentiableAt_id.mul_const _).cexp
    exact ((he.mul ((gammaR_differentiableAt hw).pow _)).mul
      ((gammaC_differentiableAt hw).pow _)).continuousAt
  · have hg : Gammaℂ w ≠ 0 := by
      rw [← Gammaℝ_mul_Gammaℝ_add_one]
      exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hw)
        (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hw))) (pow_ne_zero _ hg)

private def B (s : ℂ) := s * (s - 1) * arch K s

private lemma B_regular {w : ℂ} (hw : 0 < w.re) (hne : w ≠ 1) :
    ContinuousAt (B K) w ∧ B K w ≠ 0 := by
  obtain ⟨hc, h⟩ := arch_regular K hw
  refine ⟨(continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).mul hc, ?_⟩
  exact mul_ne_zero (mul_ne_zero (by rintro rfl; simp at hw) (sub_ne_zero.mpr hne)) h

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

private lemma at_one (hH : Differentiable ℂ H)
    (h : ∀ s : ℂ, 1 < s.re → H s = B K s * dedekindZeta K s) : H 1 ≠ 0 := by
  obtain ⟨hc, hn⟩ := arch_regular K (w := 1) (by norm_num)
  have h₁ := ((shift 1).mul (hc.tendsto.comp (shift 1))).mul (residue K)
  have h₂ : Tendsto (fun x : ℝ => H (1 + x)) (𝓝[>] 0) (𝓝 (H 1)) :=
    (hH.continuous.tendsto 1).comp (shift 1)
  rw [tendsto_nhds_unique h₂ (h₁.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_apply]
    rw [h _ (by simpa using hx)]
    unfold B
    ring))]
  exact mul_ne_zero (mul_ne_zero one_ne_zero hn)
    (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))

private lemma cancel_shift {x : ℝ} (hx : 0 < x) (u v a b c : ℝ)
    (hv : 0 ≤ v) (h : 1 ≤ a ^ 3 * b ^ 4 * c) :
    u ^ 4 * v ≤ x * (x * a) ^ 3 * (x⁻¹ * (u * b)) ^ 4 * (v * c) := by
  calc
    _ ≤ u ^ 4 * v * (a ^ 3 * b ^ 4 * c) := le_mul_of_one_le_right (by positivity) h
    _ = _ := by field_simp

private lemma at_height (hH : Differentiable ℂ H)
    (h : ∀ s : ℂ, 1 < s.re → H s = B K s * dedekindZeta K s)
    {t : ℝ} (ht : t ≠ 0) : H (1 + I * t) ≠ 0 := by
  let z := 1 + I * t
  let w := 1 + 2 * I * t
  have hz : z.re = 1 := by simp [z]
  have hw : w.re = 1 := by simp [w]
  obtain ⟨cz, nz⟩ := B_regular K (w := z) (by rw [hz]; norm_num) (by simp [z, ht])
  obtain ⟨cw, nw⟩ := B_regular K (w := w) (by rw [hw]; norm_num) (by simp [w, ht])
  intro hzero
  have hzero' : H z = 0 := hzero
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using ofReal_ne_zero.mpr hx.ne'
  have hd := ((hH z).hasDerivAt.tendsto_slope_zero.comp hc).norm
  have he := tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have L := ((cz.tendsto.comp (shift z)).norm.pow 4).mul (cw.tendsto.comp (shift w)).norm
  have R := ((he.mul ((residue K).norm.pow 3)).mul (hd.pow 4)).mul
    ((hH.continuous.tendsto w).comp (shift w)).norm
  simp only [zero_mul] at R
  have hle : ‖B K z‖ ^ 4 * ‖B K w‖ ≤ 0 := by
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

private lemma edge (hH : Differentiable ℂ H)
    (h : ∀ s : ℂ, 1 < s.re → H s = B K s * dedekindZeta K s) (t : ℝ) :
    H (1 + I * t) ≠ 0 := by
  by_cases ht : t = 0
  · simpa [ht] using at_one K hH h
  · exact at_height K hH h ht

end OMA.DedekindBoundary

open Complex Filter Set
open scoped Topology

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro K _ _ F hF hgerm z hz
  obtain ⟨H, hH, hGH⟩ := OMA.CompletedTaylor.completed K
  have hU : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  have hagree : F =ᶠ[𝓝 (2 : ℂ)] H := by
    filter_upwards [hU, hgerm] with s hs hf
    exact hf.trans (hGH s hs).symm
  have heq : F = H := AnalyticOnNhd.eq_of_eventuallyEq
    (fun s _ => hF.analyticAt s) (fun s _ => hH.analyticAt s) hagree
  have he := OMA.DedekindBoundary.edge K hH hGH z.im
  rw [← heq, mul_comm I, ← ofReal_one, ← hz, re_add_im] at he
  exact he

end

