import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R2
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Edge, symmetry and critical-line reduction for non-cyclotomic fields of degree > 2

Reduces `ERH.extended_riemann_hypothesis.R2.H3.R2.H2` (for a number field `K` of degree `> 2`
that is not cyclotomic, every entire continuation `Φ` of `(z - 1) * ζ_K(z)` is non-vanishing on
`0 < re z`, `re z ≠ 1 / 2`, and is not identically zero on the critical line) to two statements
about the open critical strip with the critical line removed:

- `H1`: no real zeros `σ ∈ (0, 1)`, `σ ≠ 1/2` (exceptional, Siegel-type zeros);
- `H2`: no non-real zeros in the upper half of the strip `0 < re z < 1`, `re z ≠ 1/2`.

Everything else is proved here unconditionally:

- `re z > 1`: the Euler product over prime ideals, obtained by sieving the absolutely convergent
  ideal series `∑_I N(I)^{-s}` prime by prime, gives `ζ_K(z) ≠ 0`.
- `re z = 1`: Landau's theorem.  For every prime ideal the Euler factors satisfy
  `‖(1 - x)^3 (1 - x u)^4 (1 - x u^2)‖ ≤ 1` (`0 ≤ x < 1`, `‖u‖ = 1`), by the `3 + 4 cos θ + cos 2θ ≥ 0`
  inequality applied to the logarithmic series.  Passing to the limit in the sieve gives
  `‖ζ_K(σ)^3 ζ_K(σ + i t)^4 ζ_K(σ + 2 i t)‖ ≥ 1` for `σ > 1`.  A zero of `Φ` at `1 + i t`, `t ≠ 0`,
  would force this product to tend to `0` as `σ → 1⁺`; at `z = 1`, `Φ 1` is the (positive) residue.
- Lower half-plane: `Ψ z = conj (Φ (conj z))` is entire and agrees with `Φ` on `re z > 1` (the ideal
  series has real coefficients), so `Φ (conj z) = conj (Φ z)` everywhere by the identity theorem.
- Critical line: if `Φ` vanished on all of `re z = 1 / 2`, its zeros would accumulate at `1 / 2`,
  so `Φ ≡ 0` by the identity theorem, contradicting `Φ 2 = ζ_K(2) ≠ 0`.
-/
noncomputable section

namespace OMA.DedekindEdgeNonvanishing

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



/- The `3-4-1` inequality for Euler factors. -/

theorem comb_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 - (a : ℂ)) ^ 3 * (1 - a * z) ^ 4 * (1 - a * z ^ 2)‖ ≤ 1 := by
  have hn : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ≠ 0 := fun w hw h => by
    rw [sub_eq_zero] at h; rw [← h] at hw; simp at hw
  have n1 : ‖(a : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ha0]; exact ha1
  have n2 : ‖(a : ℂ) * z‖ < 1 := by rw [norm_mul, hz, mul_one]; exact n1
  have n3 : ‖(a : ℂ) * z ^ 2‖ < 1 := by rw [norm_mul, norm_pow, hz, one_pow, mul_one]; exact n1
  set L := 3 * (-log (1 - (a : ℂ))) + 4 * (-log (1 - a * z)) + (-log (1 - a * z ^ 2)) with hL
  have hsum : HasSum (fun n : ℕ => 3 * ((a : ℂ) ^ n / n) + 4 * (((a : ℂ) * z) ^ n / n)
      + ((a : ℂ) * z ^ 2) ^ n / n) L :=
    (((hasSum_taylorSeries_neg_log n1).mul_left 3).add
      ((hasSum_taylorSeries_neg_log n2).mul_left 4)).add (hasSum_taylorSeries_neg_log n3)
  have hterm : ∀ n : ℕ, 0 ≤ (3 * ((a : ℂ) ^ n / n) + 4 * (((a : ℂ) * z) ^ n / n)
      + ((a : ℂ) * z ^ 2) ^ n / n).re := by
    intro n
    have he : 3 * ((a : ℂ) ^ n / n) + 4 * (((a : ℂ) * z) ^ n / n) + ((a : ℂ) * z ^ 2) ^ n / n
        = ((a ^ n / n : ℝ) : ℂ) * (3 + 4 * z ^ n + (z ^ n) ^ 2) := by
      push_cast; ring
    have hu : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hsq : (z ^ n).re ^ 2 + (z ^ n).im ^ 2 = 1 := by
      have := Complex.sq_norm (z ^ n)
      rw [hu, Complex.normSq_apply] at this
      nlinarith [this]
    rw [he, Complex.re_ofReal_mul]
    apply mul_nonneg (by positivity)
    have : (3 + 4 * z ^ n + (z ^ n) ^ 2).re = 3 + 4 * (z ^ n).re + ((z ^ n).re ^ 2 - (z ^ n).im ^ 2) := by
      simp [sq]
    rw [this]
    nlinarith [sq_nonneg (1 + (z ^ n).re)]
  have hre : 0 ≤ L.re :=
    hasSum_le (fun n => hterm n) hasSum_zero (Complex.hasSum_re hsum)
  have hE : (1 - (a : ℂ)) ^ 3 * (1 - a * z) ^ 4 * (1 - a * z ^ 2) = exp (-L) := by
    have : -L = ((3 : ℕ) : ℂ) * log (1 - (a : ℂ)) + ((4 : ℕ) : ℂ) * log (1 - a * z)
        + log (1 - a * z ^ 2) := by rw [hL]; push_cast; ring
    rw [this, exp_add, exp_add, exp_nat_mul, exp_nat_mul, exp_log (hn _ n1), exp_log (hn _ n2),
      exp_log (hn _ n3)]
  rw [hE, Complex.norm_exp, Real.exp_le_one_iff, neg_re]
  linarith


theorem sift_prod {s : ℂ} (hs : 1 < s.re) (S : Finset (primeIdeals K)) :
    (∑' I, sift K s S I) = dedekindZeta K s * ∏ p ∈ S, (1 - weight K s p.val) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [sift] using sum_eq_zeta K hs
  | @insert p S hp ih => rw [sift_insert K hs S p hp, ih, Finset.prod_insert hp]; ring

theorem weight_split (p : primeIdeals K) (σ t : ℝ) (k : ℕ) :
    weight K ((σ : ℂ) + (k : ℂ) * (t * I)) p.val =
      (((Ideal.absNorm p.val : ℝ) ^ (-σ) : ℝ) : ℂ) *
        ((Ideal.absNorm p.val : ℂ) ^ (-(t * I))) ^ k := by
  have hN : (Ideal.absNorm p.val : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact p.property.ne_zero
  rw [weight, ← cpow_nat_mul, Complex.ofReal_cpow (by positivity)]
  push_cast
  rw [← cpow_add _ _ hN]
  ring_nf

theorem factor_le_one (p : primeIdeals K) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖(1 - weight K ((σ : ℂ) + ((0 : ℕ) : ℂ) * (t * I)) p.val) ^ 3 *
      (1 - weight K ((σ : ℂ) + ((1 : ℕ) : ℂ) * (t * I)) p.val) ^ 4 *
      (1 - weight K ((σ : ℂ) + ((2 : ℕ) : ℂ) * (t * I)) p.val)‖ ≤ 1 := by
  have hN0 : Ideal.absNorm p.val ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact p.property.ne_zero
  have hN1 : Ideal.absNorm p.val ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; intro h; exact p.property.ne_one (by rw [Ideal.one_eq_top]; exact h)
  have hN : (1 : ℝ) < Ideal.absNorm p.val := by
    exact_mod_cast lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hN0) (Ne.symm hN1)
  simp only [weight_split, pow_zero, mul_one, pow_one]
  apply comb_le_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith))
  rw [norm_natCast_cpow_of_pos (by omega)]
  simp

theorem prod_ge_one' {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖dedekindZeta K ((σ : ℂ) + ((0 : ℕ) : ℂ) * (t * I)) ^ 3 *
      dedekindZeta K ((σ : ℂ) + ((1 : ℕ) : ℂ) * (t * I)) ^ 4 *
      dedekindZeta K ((σ : ℂ) + ((2 : ℕ) : ℂ) * (t * I))‖ := by
  classical
  have hre : ∀ k : ℕ, 1 < ((σ : ℂ) + ((k : ℕ) : ℂ) * (t * I)).re := fun k => by simp [hσ]
  let Q : Finset (primeIdeals K) → ℂ := fun S =>
    (∑' J, sift K ((σ : ℂ) + ((0 : ℕ) : ℂ) * (t * I)) S J) ^ 3 *
      (∑' J, sift K ((σ : ℂ) + ((1 : ℕ) : ℂ) * (t * I)) S J) ^ 4 *
      (∑' J, sift K ((σ : ℂ) + ((2 : ℕ) : ℂ) * (t * I)) S J)
  have hQ : Tendsto Q atTop (𝓝 1) := by
    have := (((sift_limit K (hre 0)).pow 3).mul ((sift_limit K (hre 1)).pow 4)).mul
      (sift_limit K (hre 2))
    simpa only [one_pow, mul_one] using this
  have hQn : Tendsto (fun S => ‖Q S‖) atTop (𝓝 1) := by simpa using hQ.norm
  refine le_of_tendsto' hQn fun S => ?_
  simp only [Q, sift_prod K (hre 0), sift_prod K (hre 1), sift_prod K (hre 2)]
  rw [mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have : ∀ (A B C : ℂ) (x y z : ℂ), A ^ 3 * x * (B ^ 4 * y) * (C * z) =
      (A ^ 3 * B ^ 4 * C) * (x * y * z) := fun _ _ _ _ _ _ => by ring
  rw [this, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun p _ => factor_le_one K p hσ t

theorem prod_ge_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖dedekindZeta K σ ^ 3 * dedekindZeta K (σ + t * I) ^ 4 *
      dedekindZeta K (σ + 2 * t * I)‖ := by
  have h := prod_ge_one' K hσ t
  have e : (σ : ℂ) + ((2 : ℕ) : ℂ) * (t * I) = σ + 2 * t * I := by push_cast; ring
  rw [e] at h
  simpa using h


/-- Any entire continuation of `(z - 1) ζ_K(z)` is non-zero on the line `re z = 1`. -/
theorem re_one_ne_zero (Φ : ℂ → ℂ) (hΦ : Differentiable ℂ Φ)
    (hEq : ∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * dedekindZeta K z) :
    ∀ z : ℂ, z.re = 1 → Φ z ≠ 0 := by
  have hc : ∀ c : ℂ, Tendsto (fun e : ℝ => Φ (c + e)) (𝓝[>] 0) (𝓝 (Φ c)) := by
    intro c
    have hcont : Continuous (fun e : ℝ => Φ (c + e)) :=
      hΦ.continuous.comp (continuous_const.add continuous_ofReal)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hres : Φ 1 = dedekindZeta_residue K := by
    have h2 : Tendsto (fun e : ℝ => Φ (1 + e)) (𝓝[>] 0) (𝓝 (dedekindZeta_residue K : ℂ)) := by
      have hmap : Tendsto (fun e : ℝ => 1 + e) (𝓝[>] 0) (𝓝[>] 1) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact ((continuous_const.add continuous_id).tendsto' (0 : ℝ) 1 (by simp)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with e he
          simp only [Set.mem_Ioi] at he ⊢; linarith
      have h := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hmap
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with e he
      have he' : (0 : ℝ) < e := he
      simp only [Function.comp_apply]
      rw [hEq _ (by simp; linarith)]
      push_cast; ring_nf
    exact tendsto_nhds_unique (hc 1) h2
  intro z hz hzero
  set t := z.im with ht_def
  have hz' : z = 1 + t * I := by apply Complex.ext <;> simp [hz, t]
  by_cases ht : t = 0
  · rw [hz', ht] at hzero
    simp only [ofReal_zero, zero_mul, add_zero] at hzero
    rw [hres] at hzero
    exact dedekindZeta_residue_ne_zero K (by exact_mod_cast hzero)
  set w : ℂ := 1 + t * I
  set w' : ℂ := 1 + 2 * t * I
  have hw0 : Φ w = 0 := by rw [← hz']; exact hzero
  have hd : HasDerivAt (fun e : ℝ => Φ (w + e)) (deriv Φ w) 0 := by
    have h0 : HasDerivAt (fun u : ℂ => Φ (w + u)) (deriv Φ w) ((0 : ℝ) : ℂ) := by
      apply HasDerivAt.comp_const_add
      simpa using (hΦ w).hasDerivAt
    exact h0.comp_ofReal
  have hB := hd.tendsto_slope_zero_right
  have hDn : Tendsto (fun e : ℝ => ((e : ℂ) + t * I) ^ 4 * ((e : ℂ) + 2 * t * I)) (𝓝[>] 0)
      (𝓝 (((0 : ℝ) + t * I) ^ 4 * ((0 : ℝ) + 2 * t * I))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (((continuous_ofReal.add continuous_const).pow 4).mul
      (continuous_ofReal.add continuous_const)).tendsto 0
  have hne : (((0 : ℝ) : ℂ) + t * I) ^ 4 * (((0 : ℝ) : ℂ) + 2 * t * I) ≠ 0 := by
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    simp [this]
  have hE : Tendsto (fun e : ℝ => (e : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hG := (((((hc 1).pow 3).mul (hB.pow 4)).mul (hc w')).div hDn hne).mul hE
  rw [mul_zero] at hG
  have hGn : ∀ᶠ e : ℝ in 𝓝[>] 0, ‖Φ (1 + e) ^ 3 * (e⁻¹ • (Φ (w + ((0 + e : ℝ) : ℂ)) -
      Φ (w + ((0 : ℝ) : ℂ)))) ^ 4 * Φ (w' + e) / (((e : ℂ) + t * I) ^ 4 * ((e : ℂ) + 2 * t * I)) *
      (e : ℂ)‖ < 1 :=
    (hG.norm).eventually (gt_mem_nhds (by simp))
  have hP : ∀ᶠ e : ℝ in 𝓝[>] 0, 1 ≤ ‖Φ (1 + e) ^ 3 * (e⁻¹ • (Φ (w + ((0 + e : ℝ) : ℂ)) -
      Φ (w + ((0 : ℝ) : ℂ)))) ^ 4 * Φ (w' + e) / (((e : ℂ) + t * I) ^ 4 * ((e : ℂ) + 2 * t * I)) *
      (e : ℂ)‖ := by
    filter_upwards [self_mem_nhdsWithin] with e he
    have he' : (0 : ℝ) < e := he
    have h := prod_ge_one K (σ := 1 + e) (by linarith) t
    have hte : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hne0 : (e : ℂ) ≠ 0 := by exact_mod_cast he'.ne'
    have hne1 : (e : ℂ) + t * I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; exact ht this
    have hne2 : (e : ℂ) + 2 * t * I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; exact ht this
    have e1 : Φ (1 + e) = e * dedekindZeta K ((1 + e : ℝ) : ℂ) := by
      rw [hEq _ (by simp; linarith)]; push_cast; ring_nf
    have e2 : Φ (w + ((0 + e : ℝ) : ℂ)) = (e + t * I) * dedekindZeta K ((1 + e : ℝ) + t * I) := by
      rw [hEq _ (by simp [w]; linarith)]; simp only [w]; push_cast; ring_nf
    have e3 : Φ (w' + e) = (e + 2 * t * I) * dedekindZeta K ((1 + e : ℝ) + 2 * t * I) := by
      rw [hEq _ (by simp [w']; linarith)]; simp only [w']; push_cast; ring_nf
    have e0 : Φ (w + ((0 : ℝ) : ℂ)) = 0 := by simpa using hw0
    rw [e1, e2, e3, e0, sub_zero, Complex.real_smul]
    convert h using 2
    have hne2' : (e : ℂ) + t * I * 2 ≠ 0 := by convert hne2 using 1; ring
    push_cast
    field_simp
  obtain ⟨e, h1, h2⟩ := (hGn.and hP).exists
  linarith



theorem zeta_conj {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K ((starRingEnd ℂ) s) = (starRingEnd ℂ) (dedekindZeta K s) := by
  have hs' : 1 < ((starRingEnd ℂ) s).re := by simpa using hs
  rw [← sum_eq_zeta K hs, ← sum_eq_zeta K hs', Complex.conj_tsum]
  refine tsum_congr fun J => ?_
  have harg : ((Ideal.absNorm J : ℕ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  simp only [weight]
  rw [← map_neg, cpow_conj _ _ harg, Complex.conj_natCast]

/-- An entire continuation `Φ` of `(z - 1) ζ_K(z)` is real on the real axis in the sense
`Φ (conj z) = conj (Φ z)`. -/
theorem conj_symm (Φ : ℂ → ℂ) (hΦ : Differentiable ℂ Φ)
    (hEq : ∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * dedekindZeta K z) (z : ℂ) :
    Φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Φ z) := by
  let Ψ : ℂ → ℂ := (starRingEnd ℂ) ∘ Φ ∘ (starRingEnd ℂ)
  have hΨ : Differentiable ℂ Ψ := fun x => by
    have := (hΦ ((starRingEnd ℂ) x)).conj_conj
    rw [Complex.conj_conj] at this
    exact this
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
  have heq : Ψ =ᶠ[𝓝 (2 : ℂ)] Φ := by
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    have hw' : 1 < ((starRingEnd ℂ) w).re := by simpa using hw
    simp only [Ψ, Function.comp_apply]
    rw [hEq _ hw', hEq _ hw, map_mul, ← zeta_conj K hw', Complex.conj_conj, map_sub, map_one,
      Complex.conj_conj]
  have hall := (hΨ.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hΦ.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 2) heq
  have := hall (Set.mem_univ ((starRingEnd ℂ) z))
  simp only [Ψ, Function.comp_apply, Complex.conj_conj] at this
  rw [← this]

end OMA.DedekindEdgeNonvanishing

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R2

open Complex Filter Topology

/-- No real zeros `σ` with `0 < σ < 1`, `σ ≠ 1 / 2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∀ Φ : ℂ → ℂ, Differentiable ℂ Φ →
      (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) →
      ∀ σ : ℝ, 0 < σ → σ < 1 → σ ≠ 1 / 2 → Φ σ ≠ 0

/-- No non-real zeros in the upper half of the strip `0 < re z < 1`, off the critical line. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K →
    (∀ n : ℕ, 0 < n → ¬ IsCyclotomicExtension {n} ℚ K) →
    ∀ Φ : ℂ → ℂ, Differentiable ℂ Φ →
      (∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z) →
      ∀ z : ℂ, 0 < z.re → z.re < 1 → z.re ≠ 1 / 2 → 0 < z.im → Φ z ≠ 0

/-- Unconditional part: non-vanishing on `re z > 1`. -/
theorem ne_zero_of_one_lt (K : Type) [Field K] [NumberField K] (Φ : ℂ → ℂ)
    (hEq : ∀ z : ℂ, 1 < z.re → Φ z = (z - 1) * NumberField.dedekindZeta K z)
    (z : ℂ) (hgt : 1 < z.re) : Φ z ≠ 0 := by
  rw [hEq z hgt]
  refine mul_ne_zero ?_ (OMA.DedekindEdgeNonvanishing.zeta_ne_zero K hgt)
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

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2.H2 := by
  intro h1 h2 K _ _ hdeg hcyc Φ hΦ hEq
  refine ⟨fun z hz hhalf => ?_, exists_ne_zero_on_critical_line K Φ hΦ hEq⟩
  rcases lt_trichotomy z.re 1 with hlt | heq | hgt
  · rcases lt_trichotomy z.im 0 with him | him | him
    · have hc := h2 K hdeg hcyc Φ hΦ hEq ((starRingEnd ℂ) z) (by simpa using hz)
        (by simpa using hlt) (by simpa using hhalf) (by simpa using him)
      rw [OMA.DedekindEdgeNonvanishing.conj_symm K Φ hΦ hEq z] at hc
      exact fun h0 => hc (by rw [h0, map_zero])
    · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
      rw [hz']
      exact h1 K hdeg hcyc Φ hΦ hEq z.re hz hlt hhalf
    · exact h2 K hdeg hcyc Φ hΦ hEq z hz hlt hhalf him
  · exact OMA.DedekindEdgeNonvanishing.re_one_ne_zero K Φ hΦ hEq z heq
  · exact ne_zero_of_one_lt K Φ hEq z hgt

end OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R2_H2_R2
