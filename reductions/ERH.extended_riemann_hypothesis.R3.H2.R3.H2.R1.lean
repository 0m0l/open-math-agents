import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R3
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Zero-free disks for the Taylor continuation of the completed Dedekind zeta function

Reduces `ERH.extended_riemann_hypothesis.R3.H2.R3.H2` (for every `a < b : ℚ` there is
`q ∈ (a, b)` such that the Taylor series `F` at `s = 2` of
`G(s) = s (s - 1) |d_K|^{s/2} Γℝ(s)^{r₁} Γℂ(s)^{r₂} ζ_K(s)` has no zero on the closed disk
of radius `1 / 2` about `1 + i q`) to three statements:

- `H1` (entireness of `F`; this is the sibling leaf `R3.H2.R3.H1`);
- `H2` (edge of the critical strip): `F (1 + i t) ≠ 0` for every real `t`;
- `H3` (left half of the disks): in every rational window there is `q` such that `F z ≠ 0`
  for every `z` of the closed disk with `re z < 1`.

The right half `re z > 1` of every disk is handled unconditionally in this file:

- `F = G` on the half-plane `re z > 1`: `G` is holomorphic there, so its Taylor series at `2`
  converges to `G` on the disk of radius `1` about `2`; as `F` is entire, the identity theorem
  on the connected half-plane gives `F = G`;
- `G z ≠ 0` for `re z > 1`: the polynomial and archimedean factors do not vanish, and
  `ζ_K(z) ≠ 0` by an Euler-product sieve over prime ideals of the absolutely convergent ideal
  series `∑_I N(I)^{-s}` (each sieve step multiplies by `1 - N(P)^{-s}`; in the limit only the
  unit ideal survives).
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

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3_H2_R1

open Complex Filter Topology Metric NumberField NumberField.InfinitePlace

/-- Entireness of the Taylor series `F` of the completed Dedekind zeta function at `s = 2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let G : ℂ → ℂ := fun s => s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
    let F : ℂ → ℂ := fun z => ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
    Differentiable ℂ F

/-- Non-vanishing of `F` on the line `re z = 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let G : ℂ → ℂ := fun s => s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
    let F : ℂ → ℂ := fun z => ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
    ∀ t : ℝ, F (1 + I * t) ≠ 0

/-- In every rational window there is a height `q` whose disk has no zero of `F` with
`re z < 1`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let G : ℂ → ℂ := fun s => s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
    let F : ℂ → ℂ := fun z => ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
    ∀ a b : ℚ, a < b →
      ∃ q : ℚ, a < q ∧ q < b ∧
        ∀ z ∈ closedBall (1 + I * (q : ℝ)) (1 / 2 : ℝ), z.re < 1 → F z ≠ 0

theorem gammaR_differentiableAt {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Gammaℝ w := by
  have h := (differentiable_Gammaℝ_inv w).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hw))
  simpa only [Pi.inv_def, inv_inv] using h

theorem gammaC_differentiableAt {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Gammaℂ w := by
  rw [show Gammaℂ = fun w => Gammaℝ w * Gammaℝ (w + 1) from
    funext fun w => (Gammaℝ_mul_Gammaℝ_add_one w).symm]
  have hw1 : 0 < (w + 1).re := by rw [add_re, one_re]; linarith
  exact (gammaR_differentiableAt hw).mul
    ((gammaR_differentiableAt hw1).comp w (differentiableAt_id.add_const 1))

/-- The unconditional half: on `re z > 1` the Taylor series equals `G` and does not vanish. -/
theorem ne_zero_of_one_lt (K : Type) [Field K] [NumberField K] :
    let G : ℂ → ℂ := fun s => s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
    let F : ℂ → ℂ := fun z => ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
    Differentiable ℂ F → ∀ z : ℂ, 1 < z.re → F z ≠ 0 := by
  intro G F hF z hz
  let U : Set ℂ := {w : ℂ | 1 < w.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hGd : ∀ w ∈ U, DifferentiableAt ℂ G w := by
    intro w hw
    have hw' : (1 : ℝ) < w.re := hw
    have hw0 : 0 < w.re := by linarith
    have hz : DifferentiableAt ℂ (dedekindZeta K) w :=
      (OMA.EulerSieveNonvanishing.analytic_right K hw').differentiableAt
    have he : DifferentiableAt ℂ
        (fun s : ℂ => Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ))) w :=
      (differentiableAt_id.mul_const _).cexp
    exact ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      ((he.mul ((gammaR_differentiableAt hw0).pow _)).mul
        ((gammaC_differentiableAt hw0).pow _))).mul hz
  have hGa : AnalyticOnNhd ℂ G U := fun w hw =>
    DifferentiableOn.analyticAt (fun v hv => (hGd v hv).differentiableWithinAt)
      (hUo.mem_nhds hw)
  have hFa : AnalyticOnNhd ℂ F U := fun w _ => hF.analyticAt w
  have hball : ball (2 : ℂ) 1 ⊆ U := by
    intro w hw
    have h1 : |(w - 2).re| < 1 := lt_of_le_of_lt (abs_re_le_norm _) (by rwa [← dist_eq])
    rw [sub_re] at h1
    change 1 < w.re
    have : (2 : ℂ).re = 2 := by norm_num
    rw [this] at h1
    linarith [(abs_lt.mp h1).1]
  have hloc : F =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [ball_mem_nhds (2 : ℂ) one_pos] with w hw
    exact Complex.taylorSeries_eq_on_ball' hw
      (fun v hv => (hGd v (hball hv)).differentiableWithinAt)
  have h2U : (2 : ℂ) ∈ U := by change (1 : ℝ) < (2 : ℂ).re; norm_num
  have hconv : Convex ℝ U := convex_halfSpace_re_gt 1
  have heq : Set.EqOn F G U :=
    hFa.eqOn_of_preconnected_of_eventuallyEq hGa hconv.isPreconnected h2U hloc
  rw [heq hz]
  have hz0 : 0 < z.re := by linarith
  have hs0 : z ≠ 0 := by intro h; rw [h, zero_re] at hz; linarith
  have hs1 : z - 1 ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h, one_re] at hz; linarith
  have hgC : Gammaℂ z ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    have hw1 : 0 < (z + 1).re := by rw [add_re, one_re]; linarith
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hz0) (Gammaℝ_ne_zero_of_re_pos hw1)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hz0))) (pow_ne_zero _ hgC)))
    (OMA.EulerSieveNonvanishing.zeta_ne_zero K hz)

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3.H2 := by
  intro h1 h2 h3 K _ _ G F a b hab
  have hF : Differentiable ℂ F := h1 K
  obtain ⟨q, haq, hqb, hq⟩ := h3 K a b hab
  refine ⟨q, haq, hqb, fun z hzb => ?_⟩
  rcases lt_trichotomy z.re 1 with hlt | heq | hgt
  · exact hq z hzb hlt
  · have hz : z = 1 + I * (z.im : ℝ) := by
      apply Complex.ext <;> simp [heq]
    rw [hz]
    exact h2 K z.im
  · exact ne_zero_of_one_lt K hF z hgt

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3_H2_R1
