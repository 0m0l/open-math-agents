import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R2
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Splitting the generalized Riemann hypothesis for non-cyclotomic fields of degree > 2

Reduces `ERH.extended_riemann_hypothesis.R2.H3.R2.H2` (for a number field `K` of degree `> 2`
that is not cyclotomic, every entire continuation `Φ` of `(z - 1) * ζ_K(z)` is non-vanishing on
`0 < re z`, `re z ≠ 1 / 2`, and is not identically zero on the critical line) to three
non-vanishing statements on vertical strips:

- `H1` (edge of the critical strip): `Φ z ≠ 0` on the line `re z = 1` (classical
  non-vanishing of Dedekind zeta on `re s = 1`, plus the non-vanishing residue at `z = 1`);
- `H2` (right half of the strip): `Φ z ≠ 0` for `1 / 2 < re z < 1`;
- `H3` (left half of the strip): `Φ z ≠ 0` for `0 < re z < 1 / 2`.

The remaining parts are proved unconditionally in this file:

- the half-plane `re z > 1`: there `Φ z = (z - 1) * ζ_K(z)`, `z ≠ 1`, and `ζ_K(z) ≠ 0` by an
  Euler-product sieve over prime ideals of the absolutely convergent ideal series
  `∑_I N(I)^{-s}` (each sieve step multiplies by `1 - N(P)^{-s}`; in the limit only the unit
  ideal survives);
- the critical-line clause: if `Φ` vanished on all of `re z = 1 / 2`, its zeros would accumulate
  at `z = 1 / 2`, so by the identity theorem the entire function `Φ` would vanish identically,
  contradicting `Φ 2 = ζ_K(2) ≠ 0`.
-/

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
theorem coeff_mean :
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

theorem series_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (a K n : ℂ)) s := by
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (a K n : ℝ))
    (r := 1) (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using coeff_mean K))
    (fun n => Nat.cast_nonneg _) zero_le_one hs
  simpa only [ofReal_natCast] using h

theorem analytic_right {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ (dedekindZeta K) s := by
  have ha : LSeries.abscissaOfAbsConv (fun n => (a K n : ℂ)) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => series_summable K (s := x) hx
  exact LSeries_analyticOnNhd _ s (ha.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

private def weight (s : ℂ) (I : ideals K) : ℂ := (Ideal.absNorm I : ℂ) ^ (-s)

theorem weight_mul (s : ℂ) (I J : ideals K) :
    weight K s (I * J) = weight K s I * weight K s J := by
  simp only [weight, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]

theorem term_eq {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    LSeries.term (fun k => (a K k : ℂ)) s n = (a K n : ℂ) * (n : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero' hs, cpow_neg, div_eq_mul_inv]

private abbrev fiberFintype (n : ℕ) : Fintype (fiber K n) :=
  (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).fintype

theorem fiber_sum {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    (∑' I : fiber K n, weight K s I.val) = LSeries.term (fun k => (a K k : ℂ)) s n := by
  let _ := fiberFintype K n
  rw [term_eq K hs, tsum_fintype]
  simp [weight, fun I : fiber K n => I.property, a, Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem fiber_norm {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    (∑' I : fiber K n, ‖weight K s I.val‖) = ‖LSeries.term (fun k => (a K k : ℂ)) s n‖ := by
  let _ := fiberFintype K n
  rw [term_eq K hs, tsum_fintype, norm_mul]
  simp [weight, fun I : fiber K n => I.property, a, Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem norm_summable {s : ℂ} (hs : 1 < s.re) : Summable fun I => ‖weight K s I‖ := by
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

theorem sum_eq_zeta {s : ℂ} (hs : 1 < s.re) : (∑' I, weight K s I) = dedekindZeta K s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h := ((norm_summable K hs).of_norm.hasSum.tsum_fiberwise (fun I : ideals K => Ideal.absNorm I)).tsum_eq
  exact h.symm.trans (tsum_congr fun n => fiber_sum K hs0 n)

private abbrev primeIdeals := {P : ideals K // Prime P}

private def sift (s : ℂ) (S : Finset (primeIdeals K)) (I : ideals K) : ℂ := by
  classical
  exact if ∀ p ∈ S, ¬p.val ∣ I then weight K s I else 0

theorem norm_sift_le (s : ℂ) (S : Finset (primeIdeals K)) (I : ideals K) :
    ‖sift K s S I‖ ≤ ‖weight K s I‖ := by
  classical
  unfold sift
  split <;> simp

theorem sift_mul (s : ℂ) {S : Finset (primeIdeals K)} {p : primeIdeals K} (hp : p ∉ S)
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

theorem sift_insert {s : ℂ} (hs : 1 < s.re) (S : Finset (primeIdeals K)) (p : primeIdeals K)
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

theorem sift_limit {s : ℂ} (hs : 1 < s.re) :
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

/-- Dedekind zeta is nonzero in the half-plane of absolute convergence. -/
theorem zeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  classical
  intro hz
  have zero_sums (S : Finset (primeIdeals K)) : (∑' I, sift K s S I) = 0 := by
    induction S using Finset.induction_on with
    | empty => simpa [sift] using (sum_eq_zeta K hs).trans hz
    | @insert p S hp ih => rw [sift_insert K hs S p hp, ih, mul_zero]
  have h0 : Tendsto (fun S : Finset (primeIdeals K) => ∑' I, sift K s S I) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun S => (zero_sums S).symm
  exact zero_ne_one (tendsto_nhds_unique h0 (sift_limit K hs))


end OMA.EulerSieveNonvanishing

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R1

open Complex Filter Topology

/-- Non-vanishing on the line `re z = 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∀ Φ : ℂ → ℂ, Differentiable ℂ Φ →
      (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) →
      ∀ z : ℂ, z.re = 1 → Φ z ≠ 0

/-- Non-vanishing in the open strip `1 / 2 < re z < 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∀ Φ : ℂ → ℂ, Differentiable ℂ Φ →
      (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) →
      ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → Φ z ≠ 0

/-- Non-vanishing in the open strip `0 < re z < 1 / 2`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∀ Φ : ℂ → ℂ, Differentiable ℂ Φ →
      (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) →
      ∀ z : ℂ, 0 < z.re → z.re < 1 / 2 → Φ z ≠ 0

/-- Unconditional part: non-vanishing on `re z > 1`. -/
theorem ne_zero_of_one_lt (K : Type) [Field K] [NumberField K] (Φ : ℂ → ℂ)
    (hEq : ∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z)
    (z : ℂ) (hgt : 1 < z.re) : Φ z ≠ 0 := by
  rw [hEq z hgt]
  refine mul_ne_zero ?_ (OMA.EulerSieveNonvanishing.zeta_ne_zero K hgt)
  intro h
  have h' : z = 1 := sub_eq_zero.mp h
  rw [h'] at hgt
  norm_num at hgt

/-- Unconditional part: an entire continuation is not identically zero on the critical line. -/
theorem exists_ne_zero_on_critical_line (K : Type) [Field K] [NumberField K] (Φ : ℂ → ℂ)
    (hΦ : Differentiable ℂ Φ)
    (hEq : ∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) :
    ∃ t₀ : ℝ, Φ ((1 / 2 : ℂ) + (t₀ : ℂ) * I) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop
      (𝓝 (1 / 2 : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop
        (𝓝 ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp h0 |>.mul_const I)
    rwa [Complex.ofReal_zero, zero_mul, add_zero] at h1
  have hne : ∀ n : ℕ, (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I ≠ (1 / 2 : ℂ) := by
    intro n h
    have him := congrArg Complex.im h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at him
    have h2 : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h2] at him
    linarith
  have hlim' : Tendsto (fun n : ℕ => (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop
      (𝓝[≠] (1 / 2 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hne⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 / 2 : ℂ), Φ z = 0 :=
    hlim'.frequently (Frequently.of_forall fun n => hcon _)
  have hana : AnalyticOnNhd ℂ Φ Set.univ := fun z _ => hΦ.analyticAt z
  have hzero : Set.EqOn Φ 0 Set.univ :=
    hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ _) hfreq
  exact ne_zero_of_one_lt K Φ hEq 2 (by norm_num) (hzero (Set.mem_univ _))

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2.H2 := by
  intro h1 h2 h3 K _ _ hdeg hcyc Φ hΦ hEq
  refine ⟨fun z hz hhalf => ?_, exists_ne_zero_on_critical_line K Φ hΦ hEq⟩
  rcases lt_trichotomy z.re 1 with hlt | heq | hgt
  · rcases lt_or_gt_of_ne hhalf with hl | hr
    · exact h3 K hdeg hcyc Φ hΦ hEq z hz hl
    · exact h2 K hdeg hcyc Φ hΦ hEq z hr hlt
  · exact h1 K hdeg hcyc Φ hΦ hEq z heq
  · exact ne_zero_of_one_lt K Φ hEq z hgt

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R1
