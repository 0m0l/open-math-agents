-- Credit: @GusEllerm
import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R1
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section

namespace OMA.ERHLineOneProof

open Complex Filter Set NumberField
open scoped NumberField Topology NNReal ENNReal Classical

private lemma re_log_comb_nonneg' {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-Complex.log (1 - a)).re + 4 * (-Complex.log (1 - a * z)).re +
      (-Complex.log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖(a : ℂ) * z‖ < 1 := by
    rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖(a : ℂ) * z ^ 2‖ < 1 := by
    rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n => ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    have hsq : ((z ^ n).re) ^ 2 + ((z ^ n).im) ^ 2 = 1 := by
      have h1 := Complex.normSq_apply (z ^ n)
      have h2 : Complex.normSq (z ^ n) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_pow, hz, one_pow, one_pow]
      nlinarith
    have hpow2 : (z ^ 2) ^ n = (z ^ n) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hpow2, sq, mul_re]
    have heq : 3 * a ^ n + 4 * (a ^ n * (z ^ n).re) +
        a ^ n * ((z ^ n).re * (z ^ n).re - (z ^ n).im * (z ^ n).im) =
        2 * a ^ n * ((z ^ n).re + 1) ^ 2 +
          a ^ n * (1 - ((z ^ n).re ^ 2 + (z ^ n).im ^ 2)) := by
      ring
    rw [heq, hsq, sub_self, mul_zero, add_zero]
    positivity

private lemma norm_one_sub_comb_le_one {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ}
    (hz : ‖z‖ = 1) :
    ‖(1 : ℂ) - a‖ ^ 3 * ‖1 - (a : ℂ) * z‖ ^ 4 * ‖1 - (a : ℂ) * z ^ 2‖ ≤ 1 := by
  have hne0 : (1 : ℂ) - a ≠ 0 := by
    intro h
    have h1 : (a : ℂ) = 1 := (sub_eq_zero.mp h).symm
    have h2 : a = 1 := by exact_mod_cast h1
    linarith
  have hne1 : (1 : ℂ) - (a : ℂ) * z ≠ 0 := by
    intro h
    have h1 : (a : ℂ) * z = 1 := (sub_eq_zero.mp h).symm
    have h2 : ‖(a : ℂ) * z‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, Complex.norm_of_nonneg ha₀, hz, mul_one] at h2
    linarith
  have hne2 : (1 : ℂ) - (a : ℂ) * z ^ 2 ≠ 0 := by
    intro h
    have h1 : (a : ℂ) * z ^ 2 = 1 := (sub_eq_zero.mp h).symm
    have h2 : ‖(a : ℂ) * z ^ 2‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg ha₀, hz, one_pow, mul_one] at h2
    linarith
  have he0 : ‖(1 : ℂ) - a‖ = Real.exp (Complex.log ((1 : ℂ) - a)).re := by
    rw [← Complex.norm_exp, Complex.exp_log hne0]
  have he1 : ‖(1 : ℂ) - (a : ℂ) * z‖ = Real.exp (Complex.log ((1 : ℂ) - (a : ℂ) * z)).re := by
    rw [← Complex.norm_exp, Complex.exp_log hne1]
  have he2 : ‖(1 : ℂ) - (a : ℂ) * z ^ 2‖ =
      Real.exp (Complex.log ((1 : ℂ) - (a : ℂ) * z ^ 2)).re := by
    rw [← Complex.norm_exp, Complex.exp_log hne2]
  rw [he0, he1, he2, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_one_iff]
  have hcomb := re_log_comb_nonneg' ha₀ ha₁ hz
  simp only [neg_re] at hcomb
  push_cast
  linarith

private lemma norm_euler_factor_comb_le_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 < x) (y : ℝ) :
    ‖1 - (n : ℂ) ^ (-(x : ℂ))‖ ^ 3 * ‖1 - (n : ℂ) ^ (-((x : ℂ) + I * y))‖ ^ 4 *
      ‖1 - (n : ℂ) ^ (-((x : ℂ) + 2 * I * y))‖ ≤ 1 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hnc0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ha₀ : 0 ≤ (n : ℝ) ^ (-x) := by positivity
  have ha₁ : (n : ℝ) ^ (-x) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), inv_lt_one_iff₀]
    exact .inr <| Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) (by linarith)
  have hz : ‖(n : ℂ) ^ (-(I * (y : ℂ)))‖ = 1 := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn0]
    simp
  have h0 : Complex.ofReal ((n : ℝ) ^ (-x)) = (n : ℂ) ^ (-(x : ℂ)) := by
    rw [ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast, ofReal_neg]
  have h1 : Complex.ofReal ((n : ℝ) ^ (-x)) * (n : ℂ) ^ (-(I * (y : ℂ))) =
      (n : ℂ) ^ (-((x : ℂ) + I * y)) := by
    rw [h0, ← cpow_add _ _ hnc0, neg_add]
  have h2 : Complex.ofReal ((n : ℝ) ^ (-x)) * ((n : ℂ) ^ (-(I * (y : ℂ)))) ^ 2 =
      (n : ℂ) ^ (-((x : ℂ) + 2 * I * y)) := by
    rw [h0, ← cpow_nat_mul, ← cpow_add _ _ hnc0]
    congr 1
    push_cast
    ring
  rw [← h0, ← h1, ← h2]
  exact norm_one_sub_comb_le_one ha₀ ha₁ hz

section Sieve

variable (K : Type*) [Field K] [NumberField K]

private abbrev ideals := Ideal (𝓞 K)
private abbrev fiber (n : ℕ) := {I : ideals K // Ideal.absNorm I = n}
private abbrev coeff (n : ℕ) := Nat.card (fiber K n)
private abbrev primeIdeals := {P : ideals K // Prime P}

private def weight (s : ℂ) (I : ideals K) : ℂ := (Ideal.absNorm I : ℂ) ^ (-s)

private lemma weight_mul (s : ℂ) (I J : ideals K) :
    weight K s (I * J) = weight K s I * weight K s J := by
  simp only [weight, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]

private lemma norm_summable {s : ℂ} (hs : 1 < s.re) : Summable fun I => ‖weight K s I‖ := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  let F (n : ℕ) : Set (ideals K) := {I | Ideal.absNorm I = n}
  apply (summable_partition (s := F) (fun I => norm_nonneg _) ?_).2
  · refine ⟨fun n => ?_, ?_⟩
    · let _ : Fintype (fiber K n) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).fintype
      change Summable fun I : fiber K n => ‖weight K s I.val‖
      exact Summable.of_finite
    · change Summable fun n => ∑' I : fiber K n, ‖weight K s I.val‖
      have hfn : ∀ n, (∑' I : fiber K n, ‖weight K s I.val‖) =
          ‖LSeries.term (fun k => (coeff K k : ℂ)) s n‖ := by
        intro n
        let _ : Fintype (fiber K n) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).fintype
        rw [LSeries.term_of_ne_zero' hs0, div_eq_mul_inv, ← cpow_neg, tsum_fintype, norm_mul]
        simp [weight, fun I : fiber K n => I.property, coeff, Nat.card_eq_fintype_card,
          nsmul_eq_mul]
      simp_rw [hfn]
      exact (OMA.EulerSieveNonvanishing.series_summable K hs).norm
  · exact fun I => ⟨Ideal.absNorm I, rfl, fun _ h => h.symm⟩

private lemma sum_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    (∑' I, weight K s I) = dedekindZeta K s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h := ((norm_summable K hs).of_norm.hasSum.tsum_fiberwise
    (fun I : ideals K => Ideal.absNorm I)).tsum_eq
  refine h.symm.trans (tsum_congr fun n => ?_)
  change (∑' I : fiber K n, weight K s I.val) = LSeries.term (fun k => (coeff K k : ℂ)) s n
  let _ : Fintype (fiber K n) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).fintype
  rw [LSeries.term_of_ne_zero' hs0, div_eq_mul_inv, ← cpow_neg, tsum_fintype]
  simp [weight, fun I : fiber K n => I.property, coeff, Nat.card_eq_fintype_card, nsmul_eq_mul]

private def sift (s : ℂ) (S : Finset (primeIdeals K)) (I : ideals K) : ℂ :=
  if ∀ p ∈ S, ¬p.val ∣ I then weight K s I else 0

private lemma norm_sift_le (s : ℂ) (S : Finset (primeIdeals K)) (I : ideals K) :
    ‖sift K s S I‖ ≤ ‖weight K s I‖ := by
  unfold sift
  split <;> simp

private lemma sift_mul (s : ℂ) {S : Finset (primeIdeals K)} {p : primeIdeals K} (hp : p ∉ S)
    (I : ideals K) : sift K s S (p.val * I) = weight K s p.val * sift K s S I := by
  have he : (∀ q ∈ S, ¬q.val ∣ p.val * I) ↔ (∀ q ∈ S, ¬q.val ∣ I) := by
    constructor
    · intro h q hq hI
      exact h q hq (dvd_mul_of_dvd_right hI _)
    · intro h q hq hmul
      rcases q.property.dvd_or_dvd hmul with hqp | hqI
      · have heq : q = p := Subtype.ext (associated_iff_eq.mp
          (q.property.associated_of_dvd p.property hqp))
        exact hp (heq ▸ hq)
      · exact h q hq hqI
  simp only [sift, he, weight_mul]
  split <;> simp

private lemma sift_insert {s : ℂ} (hs : 1 < s.re) (S : Finset (primeIdeals K))
    (p : primeIdeals K) (hp : p ∉ S) :
    (∑' I, sift K s (insert p S) I) = (1 - weight K s p.val) * (∑' I, sift K s S I) := by
  let omitted (I : ideals K) := if p.val ∣ I then sift K s S I else 0
  have hS := (norm_summable K hs).of_norm_bounded (norm_sift_le K s S)
  have hO : Summable omitted := (norm_summable K hs).of_norm_bounded fun I => by
    dsimp [omitted]
    split
    · exact norm_sift_le K s S I
    · simp
  have hdiff (I : ideals K) : sift K s (insert p S) I = sift K s S I - omitted I := by
    by_cases h : p.val ∣ I <;> simp [sift, omitted, h]
  have hi : Function.Injective (fun I : ideals K => p.val * I) :=
    mul_right_injective₀ p.property.ne_zero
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

private lemma sift_eq_prod_mul_zeta {s : ℂ} (hs : 1 < s.re) (S : Finset (primeIdeals K)) :
    (∑' I, sift K s S I) = (∏ p ∈ S, (1 - weight K s p.val)) * dedekindZeta K s := by
  induction S using Finset.induction_on with
  | empty =>
    simpa [sift] using sum_eq_zeta K hs
  | @insert p S hp ih =>
    rw [sift_insert K hs S p hp, ih, Finset.prod_insert hp, mul_assoc]

private lemma sift_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S : Finset (primeIdeals K) => ∑' I, sift K s S I) atTop (𝓝 1) := by
  let g (I : ideals K) : ℂ := if I = 1 then 1 else 0
  have hg : (∑' I, g I) = 1 := by simp [g]
  rw [← hg]
  apply tendsto_tsum_of_dominated_convergence (norm_summable K hs)
  · intro I
    refine (tendsto_congr' ?_).2 (tendsto_const_nhds (x := g I))
    by_cases h1 : I = 1
    · subst I
      exact Filter.Eventually.of_forall fun S => by
        have h : ∀ q ∈ S, ¬(q : primeIdeals K).val ∣ (1 : ideals K) :=
          fun q _ => q.property.not_dvd_one
        change (if ∀ q ∈ S, ¬q.val ∣ (1 : ideals K) then weight K s 1 else 0) = g 1
        rw [if_pos h]
        simp [weight, g]
    · by_cases h0 : I = 0
      · subst I
        have hs' : -s ≠ 0 := neg_ne_zero.mpr (by rintro rfl; norm_num at hs)
        exact Filter.Eventually.of_forall fun S => by simp [sift, weight, g, zero_cpow hs']
      · have hu : ¬IsUnit I :=
          fun h => h1 (by simpa only [Ideal.one_eq_top] using Ideal.isUnit_iff.mp h)
        obtain ⟨P, hirr, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
        let p : primeIdeals K := ⟨P, hirr.prime⟩
        filter_upwards [eventually_finset_mem_atTop p] with S hS
        have hbad : ¬∀ q ∈ S, ¬q.val ∣ I := fun h => (h p hS) hd
        change (if ∀ q ∈ S, ¬q.val ∣ I then weight K s I else 0) = if I = 1 then 1 else 0
        rw [if_neg hbad, if_neg h1]
  · exact Filter.Eventually.of_forall fun S I => norm_sift_le K s S I

private lemma two_le_absNorm_prime (p : primeIdeals K) : 2 ≤ Ideal.absNorm p.val := by
  have h0 : Ideal.absNorm p.val ≠ 0 := by
    intro h
    exact p.property.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm p.val ≠ 1 := by
    intro h
    have htop : p.val = ⊤ := Ideal.absNorm_eq_one_iff.mp h
    exact p.property.not_isUnit (Ideal.isUnit_iff.mpr htop)
  omega

private lemma norm_dedekindZeta_three_four_one {x : ℝ} (hx : 1 < x) (y : ℝ) :
    1 ≤ ‖dedekindZeta K (x : ℂ)‖ ^ 3 * ‖dedekindZeta K ((x : ℂ) + I * y)‖ ^ 4 *
      ‖dedekindZeta K ((x : ℂ) + 2 * I * y)‖ := by
  have hre0 : 1 < (x : ℂ).re := by simpa using hx
  have hre1 : 1 < ((x : ℂ) + I * y).re := by simp [hx]
  have hre2 : 1 < ((x : ℂ) + 2 * I * y).re := by simp [hx]
  have hle : ∀ S : Finset (primeIdeals K),
      ‖∑' J, sift K (x : ℂ) S J‖ ^ 3 * ‖∑' J, sift K ((x : ℂ) + I * y) S J‖ ^ 4 *
        ‖∑' J, sift K ((x : ℂ) + 2 * I * y) S J‖ ≤
      ‖dedekindZeta K (x : ℂ)‖ ^ 3 * ‖dedekindZeta K ((x : ℂ) + I * y)‖ ^ 4 *
        ‖dedekindZeta K ((x : ℂ) + 2 * I * y)‖ := by
    intro S
    rw [sift_eq_prod_mul_zeta K hre0 S, sift_eq_prod_mul_zeta K hre1 S,
      sift_eq_prod_mul_zeta K hre2 S, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow]
    have hprod :
        ‖∏ p ∈ S, (1 - weight K (x : ℂ) p.val)‖ ^ 3 *
          ‖∏ p ∈ S, (1 - weight K ((x : ℂ) + I * y) p.val)‖ ^ 4 *
          ‖∏ p ∈ S, (1 - weight K ((x : ℂ) + 2 * I * y) p.val)‖ ≤ 1 := by
      simp only [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_one (fun p _ => by positivity) fun p _ => ?_
      exact norm_euler_factor_comb_le_one (two_le_absNorm_prime K p) hx y
    have hzn : 0 ≤ ‖dedekindZeta K (x : ℂ)‖ ^ 3 * ‖dedekindZeta K ((x : ℂ) + I * y)‖ ^ 4 *
        ‖dedekindZeta K ((x : ℂ) + 2 * I * y)‖ := by positivity
    calc
      ‖∏ p ∈ S, (1 - weight K (x : ℂ) p.val)‖ ^ 3 * ‖dedekindZeta K (x : ℂ)‖ ^ 3 *
        (‖∏ p ∈ S, (1 - weight K ((x : ℂ) + I * y) p.val)‖ ^ 4 *
          ‖dedekindZeta K ((x : ℂ) + I * y)‖ ^ 4) *
        (‖∏ p ∈ S, (1 - weight K ((x : ℂ) + 2 * I * y) p.val)‖ *
          ‖dedekindZeta K ((x : ℂ) + 2 * I * y)‖)
        = (‖∏ p ∈ S, (1 - weight K (x : ℂ) p.val)‖ ^ 3 *
            ‖∏ p ∈ S, (1 - weight K ((x : ℂ) + I * y) p.val)‖ ^ 4 *
            ‖∏ p ∈ S, (1 - weight K ((x : ℂ) + 2 * I * y) p.val)‖) *
          (‖dedekindZeta K (x : ℂ)‖ ^ 3 * ‖dedekindZeta K ((x : ℂ) + I * y)‖ ^ 4 *
            ‖dedekindZeta K ((x : ℂ) + 2 * I * y)‖) := by ring
      _ ≤ 1 * (‖dedekindZeta K (x : ℂ)‖ ^ 3 * ‖dedekindZeta K ((x : ℂ) + I * y)‖ ^ 4 *
            ‖dedekindZeta K ((x : ℂ) + 2 * I * y)‖) :=
          mul_le_mul_of_nonneg_right hprod hzn
      _ = _ := one_mul _
  have hlim0 : Tendsto (fun S : Finset (primeIdeals K) => ‖∑' J, sift K (x : ℂ) S J‖ ^ 3)
      atTop (𝓝 (‖(1 : ℂ)‖ ^ 3)) :=
    ((sift_limit K hre0).norm).pow 3
  have hlim1 : Tendsto
      (fun S : Finset (primeIdeals K) => ‖∑' J, sift K ((x : ℂ) + I * y) S J‖ ^ 4)
      atTop (𝓝 (‖(1 : ℂ)‖ ^ 4)) :=
    ((sift_limit K hre1).norm).pow 4
  have hlim2 : Tendsto
      (fun S : Finset (primeIdeals K) => ‖∑' J, sift K ((x : ℂ) + 2 * I * y) S J‖)
      atTop (𝓝 ‖(1 : ℂ)‖) :=
    (sift_limit K hre2).norm
  have hlim : Tendsto
      (fun S : Finset (primeIdeals K) =>
        ‖∑' J, sift K (x : ℂ) S J‖ ^ 3 * ‖∑' J, sift K ((x : ℂ) + I * y) S J‖ ^ 4 *
          ‖∑' J, sift K ((x : ℂ) + 2 * I * y) S J‖)
      atTop (𝓝 1) := by
    simpa using (hlim0.mul hlim1).mul hlim2
  exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Eventually.of_forall hle)

end Sieve

private lemma phi_one_ne_zero (K : Type) [Field K] [NumberField K] (Φ : ℂ → ℂ)
    (hΦ : Differentiable ℂ Φ)
    (hEq : ∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) :
    Φ 1 ≠ 0 := by
  have hlim1 : Tendsto (fun s : ℝ => Φ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (Φ 1)) := by
    have hc : Continuous (fun s : ℝ => Φ (s : ℂ)) := hΦ.continuous.comp Complex.continuous_ofReal
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun s : ℝ => Φ (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue K : ℝ) : ℂ)) := by
    refine (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hre : 1 < (s : ℂ).re := by simpa using hs
    exact (hEq (s : ℂ) hre).symm
  have heq : Φ 1 = ((NumberField.dedekindZeta_residue K : ℝ) : ℂ) :=
    tendsto_nhds_unique hlim1 hlim2
  rw [heq]
  exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)

private lemma phi_one_add_I_mul_ne_zero (K : Type) [Field K] [NumberField K] (Φ : ℂ → ℂ)
    (hΦ : Differentiable ℂ Φ)
    (hEq : ∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z)
    (t : ℝ) (ht : t ≠ 0) :
    Φ (1 + I * t) ≠ 0 := by
  intro hzero
  have hineq : ∀ x : ℝ, 0 < x →
      ‖(x : ℂ) + I * t‖ ^ 4 * ‖(x : ℂ) + 2 * I * t‖ ≤
        x * ‖Φ (1 + (x : ℂ))‖ ^ 3 *
          ‖(Φ (1 + I * t + (x : ℂ)) - Φ (1 + I * t)) / (x : ℂ)‖ ^ 4 *
          ‖Φ (1 + (x : ℂ) + 2 * I * t)‖ := by
    intro x hx
    have hx1 : 1 < 1 + x := by linarith
    have hre0 : 1 < (1 + (x : ℂ)).re := by simp [hx]
    have hre1 : 1 < (1 + (x : ℂ) + I * t).re := by simp [hx]
    have hre2 : 1 < (1 + (x : ℂ) + 2 * I * t).re := by simp [hx]
    have h0 : Φ (1 + (x : ℂ)) = (x : ℂ) * dedekindZeta K (1 + (x : ℂ)) := by
      simpa [add_sub_cancel_left] using hEq (1 + (x : ℂ)) hre0
    have h1 : Φ (1 + I * t + (x : ℂ)) =
        ((x : ℂ) + I * t) * dedekindZeta K (1 + (x : ℂ) + I * t) := by
      have ha : (1 : ℂ) + I * t + (x : ℂ) = 1 + (x : ℂ) + I * t := by ring
      rw [ha, hEq _ hre1]
      congr 1
      ring
    have h2 : Φ (1 + (x : ℂ) + 2 * I * t) =
        ((x : ℂ) + 2 * I * t) * dedekindZeta K (1 + (x : ℂ) + 2 * I * t) := by
      rw [hEq _ hre2]
      congr 1
      ring
    have h341 := norm_dedekindZeta_three_four_one K hx1 t
    simp only [ofReal_add, ofReal_one] at h341
    have hxn : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg hx.le
    have hne : x ≠ 0 := hx.ne'
    have hnn : 0 ≤ ‖(x : ℂ) + I * t‖ ^ 4 * ‖(x : ℂ) + 2 * I * t‖ := by positivity
    rw [h0, h1, h2, hzero, sub_zero, norm_mul, norm_div, norm_mul, norm_mul, hxn]
    have halg :
        x * (x * ‖dedekindZeta K (1 + (x : ℂ))‖) ^ 3 *
          (‖(x : ℂ) + I * t‖ * ‖dedekindZeta K (1 + (x : ℂ) + I * t)‖ / x) ^ 4 *
          (‖(x : ℂ) + 2 * I * t‖ * ‖dedekindZeta K (1 + (x : ℂ) + 2 * I * t)‖) =
        (‖(x : ℂ) + I * t‖ ^ 4 * ‖(x : ℂ) + 2 * I * t‖) *
          (‖dedekindZeta K (1 + (x : ℂ))‖ ^ 3 *
            ‖dedekindZeta K (1 + (x : ℂ) + I * t)‖ ^ 4 *
            ‖dedekindZeta K (1 + (x : ℂ) + 2 * I * t)‖) := by
      field_simp [hne]
    rw [halg]
    simpa [mul_one] using mul_le_mul_of_nonneg_left h341 hnn
  have hLHS : Tendsto
      (fun x : ℝ => ‖(x : ℂ) + I * t‖ ^ 4 * ‖(x : ℂ) + 2 * I * t‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 (‖(0 : ℂ) + I * t‖ ^ 4 * ‖(0 : ℂ) + 2 * I * t‖)) := by
    have hc : Continuous (fun x : ℝ => ‖(x : ℂ) + I * t‖ ^ 4 * ‖(x : ℂ) + 2 * I * t‖) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hslope : Tendsto
      (fun x : ℝ => (Φ (1 + I * t + (x : ℂ)) - Φ (1 + I * t)) / (x : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv Φ (1 + I * t))) := by
    have hd := (hΦ (1 + I * t)).hasDerivAt.tendsto_slope_zero
    have hcomp : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    refine (hd.comp hcomp).congr fun x => ?_
    simp [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
  have hRHS1 : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hRHS2 : Tendsto (fun x : ℝ => ‖Φ (1 + (x : ℂ))‖ ^ 3) (𝓝[>] (0 : ℝ))
      (𝓝 (‖Φ 1‖ ^ 3)) := by
    have hc : Continuous (fun x : ℝ => ‖Φ (1 + (x : ℂ))‖ ^ 3) := by
      have := hΦ.continuous
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hRHS3 : Tendsto
      (fun x : ℝ => ‖(Φ (1 + I * t + (x : ℂ)) - Φ (1 + I * t)) / (x : ℂ)‖ ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖deriv Φ (1 + I * t)‖ ^ 4)) :=
    (hslope.norm).pow 4
  have hRHS4 : Tendsto (fun x : ℝ => ‖Φ (1 + (x : ℂ) + 2 * I * t)‖) (𝓝[>] (0 : ℝ))
      (𝓝 (‖Φ (1 + 2 * I * t)‖)) := by
    have hc : Continuous (fun x : ℝ => ‖Φ (1 + (x : ℂ) + 2 * I * t)‖) := by
      have := hΦ.continuous
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hRHS : Tendsto
      (fun x : ℝ => x * ‖Φ (1 + (x : ℂ))‖ ^ 3 *
        ‖(Φ (1 + I * t + (x : ℂ)) - Φ (1 + I * t)) / (x : ℂ)‖ ^ 4 *
        ‖Φ (1 + (x : ℂ) + 2 * I * t)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((hRHS1.mul hRHS2).mul hRHS3).mul hRHS4
  have hle0 : ‖(0 : ℂ) + I * t‖ ^ 4 * ‖(0 : ℂ) + 2 * I * t‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hineq x hx
  have hpos : 0 < ‖(0 : ℂ) + I * t‖ ^ 4 * ‖(0 : ℂ) + 2 * I * t‖ := by
    simp only [zero_add, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_ofNat,
      Real.norm_eq_abs]
    have habs : 0 < |t| := abs_pos.mpr ht
    positivity
  linarith

end OMA.ERHLineOneProof

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R1.H1 := by
  intro K _ _ _ _ Φ hΦ hEq z hz
  by_cases him : z.im = 0
  · have hz1 : z = 1 := Complex.ext (by simpa using hz) (by simpa using him)
    rw [hz1]
    exact OMA.ERHLineOneProof.phi_one_ne_zero K Φ hΦ hEq
  · have hz' : z = 1 + Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [hz]
    rw [hz']
    exact OMA.ERHLineOneProof.phi_one_add_I_mul_ne_zero K Φ hΦ hEq z.im him
