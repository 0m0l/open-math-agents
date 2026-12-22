import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3
import Mathlib

/-!
# A single sequence of Euler-coefficient tests for the upper rank bound

For a polynomial q, the coefficient C q k is the normalized kth Taylor coefficient of
q times the Dirichlet series at 2. It uses only polynomial arithmetic and logarithmic
moments of the Euler coefficients. H2 asks for one such polynomial for which the
samples at 1 + 1/n, multiplied by n to the Mordell-Weil rank, do not tend to zero.
The witness may even vanish at 1. The conclusion applies to every admissible
polynomial which is a unit at 1, and gives eventual bounds in both cutoff variables.

H1 is proved below as convergence. The pointwise agreement in the definition of a
continuation forces the abscissa bound for any Dirichlet series with a nonzero value.
The Taylor translation and the Dirichlet cutoff calculation build on the merged
parent by @kasugan0-haruka, PR 156983. The arithmetic assertion in H2 remains open.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3_H2_R1

open Filter Topology
open scoped NNReal ENNReal

theorem polynomial_jet (q : Polynomial ℂ) (i : ℕ) :
    iteratedDeriv i (fun z => q.eval z) = fun z => (Polynomial.derivative^[i] q).eval z := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [Polynomial.deriv, Function.iterate_succ_apply']

theorem coefficient_eq (a : ℕ → ℂ) (q : Polynomial ℂ) (h : LSeries.abscissaOfAbsConv a < (2 : ℂ).re) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) * ((Polynomial.derivative^[i] q).eval 2) *
        ((-1 : ℂ)^(k-i) * LSeries (LSeries.logMul^[k-i] a) 2) = (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun z => q.eval z * LSeries a z) 2 := by
  rw [iteratedDeriv_fun_mul (q.differentiable.analyticAt (z := (2 : ℂ))).contDiffAt
    (LSeries_analyticOnNhd a (2 : ℂ) h).contDiffAt]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [polynomial_jet, LSeries_iteratedDeriv (k-i) h]

theorem abscissa_le_of_continuation (a : ℕ → ℂ) (L : ℂ → ℂ) (c : ℝ)
    (hm : Meromorphic L) (hL : ∀ z : ℂ, c < z.re → L z = LSeries a z)
    (hn : ∃ z, LSeries a z ≠ 0) : LSeries.abscissaOfAbsConv a ≤ (c : EReal) := by
  obtain ⟨z₀, hz₀⟩ := hn
  have hs₀ : LSeriesSummable a z₀ := by
    by_contra hn
    exact hz₀ (LSeries.eq_zero_of_not_LSeriesSummable a z₀ hn)
  have hnon : ∃ᶠ x : ℝ in atTop, LSeries a x ≠ 0 := by
    by_contra h
    have hzero : (fun x : ℝ => LSeries a x) =ᶠ[atTop] 0 := by
      change ∀ᶠ x : ℝ in atTop, LSeries a x = 0
      simpa only [Filter.not_frequently, not_not] using h
    rcases LSeries_eventually_eq_zero_iff'.mp hzero with hcoeff | htop
    · have heq : LSeries a z₀ = LSeries 0 z₀ :=
        LSeries_congr (fun {n} hn => hcoeff n hn) z₀
      exact hz₀ (by simpa [LSeries_zero] using heq)
    · exact (ne_top_of_le_ne_top (EReal.coe_ne_top _) hs₀.abscissaOfAbsConv_le) htop
  obtain ⟨w, hw, hwc, hw₀⟩ :=
    (hnon.and_eventually ((eventually_gt_atTop c).and (eventually_gt_atTop z₀.re))).exists
  have hcon : LSeries.abscissaOfAbsConv a < ((w : ℂ).re : EReal) :=
    hs₀.abscissaOfAbsConv_le.trans_lt (by exact_mod_cast hw₀)
  have hwL : L =ᶠ[𝓝 (w : ℂ)] LSeries a := by
    filter_upwards [(Complex.isOpen_re_gt c).mem_nhds (by simpa using hwc : (w : ℂ) ∈ {z : ℂ | c < z.re})] with s hs
    exact hL s hs
  have ha := (LSeries_analyticOnNhd a (w : ℂ) hcon).congr hwL.symm
  have hne : L (w : ℂ) ≠ 0 := by simpa [hL _ (by simpa using hwc : c < (w : ℂ).re)] using hw
  have hord : ∀ y : ℂ, meromorphicOrderAt L y ≠ ⊤ :=
    hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp
      ⟨(w : ℂ), by simp [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hne]⟩
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  let m : ℂ := ((c+y)/2 : ℝ)
  have hcm : c < m.re := by dsimp [m]; linarith
  have hmy : m.re < y := by dsimp [m]; linarith
  have hstrip : ∀ᶠ z in 𝓝[≠] m, c < z.re ∧ z.re < y :=
    by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [(Complex.isOpen_re_gt c).mem_nhds hcm, (Complex.isOpen_re_lt y).mem_nhds hmy] with z hz hz'
    exact ⟨hz, hz'⟩
  have hwit : ∃ᶠ z in 𝓝[≠] m, L z ≠ 0 := by
    simpa only [Filter.Frequently, not_not, Filter.EventuallyEq, Pi.zero_apply] using
      mt meromorphicOrderAt_eq_top_iff.mpr (hord m)
  obtain ⟨s, hs, hcs, hsy⟩ := (hwit.and_eventually hstrip).exists
  have hsum : LSeriesSummable a s := by
    by_contra hdiv
    exact hs ((hL s hcs).trans (LSeries.eq_zero_of_not_LSeriesSummable a s hdiv))
  exact hsum.of_re_le_re (by simpa using hsy.le)

theorem analytic_disk (a : ℕ → ℂ) {t : ℝ} (ht : 1 < t)
    (hs : Summable (fun n : ℕ => a n * (t : ℂ)^n)) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' k : ℕ, a k * (z-2)^k) (Metric.ball (2 : ℂ) t) := by
  let P := FormalMultilinearSeries.ofScalars ℂ a
  have ht₀ : 0 ≤ t := by linarith
  let u := NNReal.mk t ht₀
  have hr : (u : ℝ≥0∞) ≤ P.radius := by
    apply P.le_radius_of_summable_norm
    change Summable (fun n => ‖FormalMultilinearSeries.ofScalars ℂ a n‖ * t^n)
    simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀] using hs.norm
  intro z hz
  have hdist : edist (z - 2) 0 < ENNReal.ofReal t := edist_lt_ofReal.mpr (by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz)
  have hrad : ENNReal.ofReal t ≤ P.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal ht₀]
    exact hr
  have hsub : AnalyticAt ℂ (fun w : ℂ => w - 2) z := by fun_prop
  have hfun : (fun z : ℂ => ∑' k : ℕ, a k * (z-2)^k) = fun w => P.sum (w - 2) := by
    funext w
    exact (FormalMultilinearSeries.ofScalars_sum_eq a (w-2)).symm
  rw [hfun]
  exact (P.analyticOnNhd (z - 2) (hdist.trans_le hrad)).comp (f := fun w : ℂ => w - 2) hsub

theorem taylor_germ (G : ℂ → ℂ) (hG : AnalyticAt ℂ G 2) :
    (fun z : ℂ => ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * iteratedDeriv k G 2 * (z-2)^k) =ᶠ[𝓝 2] G := by
  obtain ⟨δ, hδ, hsmall⟩ := hG.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds (2 : ℂ) hδ] with z hz
  exact Complex.taylorSeries_eq_on_ball' hz hsmall.differentiableOn

theorem continue_to_center {F H : ℂ → ℂ} {t : ℝ} (ht : 1 < t)
    (hF : AnalyticOnNhd ℂ F (Metric.ball (2 : ℂ) t)) (hH : Meromorphic H)
    (hg : F =ᶠ[𝓝 2] H) : F =ᶠ[𝓝[≠] 1] H := by
  let U := Metric.ball (2 : ℂ) t
  have h1 : (1 : ℂ) ∈ U := by
    simpa [U, Metric.mem_ball, dist_eq_norm, show (1 : ℂ) - 2 = -1 by norm_num] using ht
  have h2 : (2 : ℂ) ∈ U := Metric.mem_ball_self (by linarith)
  let D := F - H
  have hD : MeromorphicOn D U := fun z hz => (hF z hz).meromorphicAt.sub (hH z)
  have hzero : meromorphicOrderAt D 2 = ⊤ := meromorphicOrderAt_eq_top_iff.mpr (by
    filter_upwards [hg.filter_mono (nhdsWithin_le_nhds (s := ({2} : Set ℂ)ᶜ))] with z hz
    exact sub_eq_zero.mpr hz)
  have hcenter : meromorphicOrderAt D 1 = ⊤ := by
    by_contra hc
    exact (hD.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball (2 : ℂ) t).isPreconnected h1 h2 hc) hzero
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hcenter] with z hz
  exact sub_eq_zero.mp hz

theorem sample_tendsto : Tendsto (fun n : ℕ => 1 + (n : ℂ)⁻¹) atTop (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    change 1 + (n : ℂ)⁻¹ ≠ 1
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simpa using hn'

theorem jet_of_samples (F : ℂ → ℂ) (r : ℕ) (ha : AnalyticAt ℂ F 1)
    (hw : ¬ Tendsto (fun n : ℕ => (n : ℂ)^r * F ((1 + (n : ℂ)⁻¹))) atTop (𝓝 0)) :
    ∃ j ≤ r, iteratedDeriv j F 1 ≠ 0 := by
  by_contra! h
  have horder := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha (n := r+1)).mpr
    (fun i hi => h i (by omega))
  obtain ⟨g, hg, hfac⟩ := (natCast_le_analyticOrderAt ha).mp horder
  have ht := sample_tendsto.mono_right nhdsWithin_le_nhds
  have hg' : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * g ((1 + (n : ℂ)⁻¹))) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).mul (hg.continuousAt.tendsto.comp ht)
  apply hw
  apply hg'.congr'
  filter_upwards [ht.eventually hfac, eventually_gt_atTop 0] with n hn hn₀
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
  rw [hn]
  simp only [add_sub_cancel_left, smul_eq_mul, pow_succ, inv_pow]
  field_simp

theorem cutoff_of_jet {R : ℝ} (hR : 1 < R) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball (2 : ℂ) R)) (b : ℕ → ℕ → ℂ)
    (hb : ∀ k, Tendsto (b k) atTop (𝓝 (iteratedDeriv k F 2)))
    (j : ℕ) (hj : iteratedDeriv j F 1 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      ε ≤ ‖∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * b (n+j) X * (-1 : ℂ)^n‖ := by
  have h1 : (1 : ℂ) ∈ Metric.ball (2 : ℂ) R := by
    simpa [Metric.mem_ball, dist_eq_norm, show (1 : ℂ) - 2 = -1 by norm_num] using hR
  have hd : DifferentiableOn ℂ (iteratedDeriv j F) (Metric.ball (2 : ℂ) R) :=
    fun z hz => by simpa only [iteratedDeriv_eq_iterate] using ((hF z hz).iterated_deriv j).differentiableAt.differentiableWithinAt (s := Metric.ball (2 : ℂ) R)
  have hTaylor : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      iteratedDeriv (n+j) F 2 * (-1 : ℂ)^n) (iteratedDeriv j F 1) := by
    refine (Complex.hasSum_taylorSeries_on_ball hd h1).congr_fun fun n => ?_
    have hiter : iteratedDeriv n (iteratedDeriv j F) = iteratedDeriv (n+j) F := by
      simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
    rw [hiter]
    simp only [smul_eq_mul, show (1 : ℂ) - 2 = -1 by norm_num]
    ring
  let ε := ‖iteratedDeriv j F 1‖ / 2
  have hpos := norm_pos_iff.mpr hj
  have heps : ε < ‖iteratedDeriv j F 1‖ := by dsimp [ε]; linarith
  refine ⟨ε, by dsimp [ε]; positivity, ?_⟩
  filter_upwards [(tendsto_order.mp hTaylor.tendsto_sum_nat.norm).1 ε heps] with N hN
  have hcol : Tendsto (fun X => ∑ n ∈ Finset.range N,
      (n.factorial : ℂ)⁻¹ * b (n+j) X * (-1 : ℂ)^n) atTop
      (𝓝 (∑ n ∈ Finset.range N,
        (n.factorial : ℂ)⁻¹ * iteratedDeriv (n+j) F 2 * (-1 : ℂ)^n)) :=
    tendsto_finsetSum _ fun n _ => ((hb (n+j)).const_mul _).mul_const _
  exact ((tendsto_order.mp hcol.norm).1 ε hN).mono fun _ h => h.le

def H1 : Prop :=
  ∀ (a : ℕ → ℂ) (L : ℂ → ℂ) (c : ℝ), Meromorphic L →
    (∀ z : ℂ, c < z.re → L z = LSeries a z) →
    (∃ z, LSeries a z ≠ 0) → LSeries.abscissaOfAbsConv a ≤ (c : EReal)

theorem convergence : H1 := abscissa_le_of_continuation

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ L, HasseWeil.HasMeromorphicContinuation E L) →
    (¬ E.LSeries =ᶠ[𝓝 2] (0 : ℂ → ℂ)) →
    let a := fun n : ℕ => (E.LFunction n : ℂ)
    let C (q : Polynomial ℂ) (k : ℕ) := (k.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) * ((Polynomial.derivative^[i] q).eval 2) *
        ((-1 : ℂ)^(k-i) * LSeries (LSeries.logMul^[k-i] a) 2)
    let eligible (q : Polynomial ℂ) :=
      ∃ t : ℝ, 1 < t ∧ Summable (fun k : ℕ => C q k * (t : ℂ)^k)
    (∃ p : Polynomial ℂ, p.eval 1 ≠ 0 ∧ eligible p) →
    ∃ q : Polynomial ℂ, eligible q ∧
      ¬ Tendsto (fun n : ℕ => (n : ℂ)^(Module.finrank ℤ E.Point) *
        ∑' k : ℕ, C q k * ((1 + (n : ℂ)⁻¹) - 2)^k) atTop (𝓝 0)

theorem coefficient_germ {a : ℕ → ℂ} {L : ℂ → ℂ} {q : Polynomial ℂ}
    {c : ℕ → ℂ} (hc : c = fun k => (k.factorial : ℂ)⁻¹ *
      iteratedDeriv k (fun z => q.eval z * LSeries a z) 2)
    (habs : LSeries.abscissaOfAbsConv a < (2 : ℂ).re)
    (hL : Meromorphic L) (hag : L =ᶠ[𝓝 2] LSeries a)
    (he : ∃ t : ℝ, 1 < t ∧ Summable (fun k : ℕ => c k * (t : ℂ)^k)) :
    (fun z : ℂ => ∑' k : ℕ, c k * (z-2)^k) =ᶠ[𝓝[≠] 1] fun z => q.eval z * L z := by
  obtain ⟨t, ht, hs⟩ := he
  have htwo : (fun z : ℂ => ∑' k : ℕ, c k * (z-2)^k) =ᶠ[𝓝 2]
      fun z => q.eval z * LSeries a z := by
    rw [hc]
    exact taylor_germ _ ((q.differentiable.analyticAt 2).mul (LSeries_analyticOnNhd a 2 habs))
  exact continue_to_center ht (analytic_disk _ ht hs)
    (fun z => (q.differentiable.analyticAt z).meromorphicAt.mul (hL z))
    (htwo.trans (Filter.EventuallyEq.rfl.mul hag.symm))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3.H2 := by
  intro conv witness K _ _ _ E _ hcont hseed p hp hrad
  obtain ⟨L,hL⟩ := hcont
  let a (n : ℕ) : ℂ := E.LFunction n
  let C (q : Polynomial ℂ) (k : ℕ) := (k.factorial : ℂ)⁻¹ * ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) * ((Polynomial.derivative^[i] q).eval 2) *
        ((-1 : ℂ)^(k-i) * LSeries (LSeries.logMul^[k-i] a) 2)
  let eligible (q : Polynomial ℂ) :=
    ∃ t : ℝ, 1 < t ∧ Summable (fun k : ℕ => C q k * (t : ℂ)^k)
  let S (q : Polynomial ℂ) (z : ℂ) := ∑' k : ℕ, C q k * (z-2)^k
  let sample (n : ℕ) : ℂ := 1 + (n : ℂ)⁻¹
  have hn : ∃ z, LSeries a z ≠ 0 := by
    by_contra! hz
    exact hseed (Filter.Eventually.of_forall fun z => hz z)
  have habs : LSeries.abscissaOfAbsConv a < (2 : ℂ).re :=
    (conv a L (3/2) hL.1 hL.2 hn).trans_lt (by norm_num)
  have ha : AnalyticAt ℂ E.LSeries 2 := LSeries_analyticOnNhd a 2 habs
  have hag : L =ᶠ[𝓝 2] LSeries a := by
    filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds
      (show (2 : ℂ) ∈ {s : ℂ | 3/2 < s.re} by norm_num)] with z hz
    exact hL.2 z hz
  have hcoef (u : Polynomial ℂ) : C u = fun k => (k.factorial : ℂ)⁻¹ *
      iteratedDeriv k (fun z => u.eval z * E.LSeries z) 2 := funext (coefficient_eq a u habs)
  have hep : eligible p := by simpa only [eligible, hcoef p] using hrad
  obtain ⟨q, heq, hw⟩ := witness K E ⟨L,hL⟩ hseed ⟨p,hp,hep⟩
  let F := S p
  have hp₁ := sample_tendsto.eventually (coefficient_germ (hcoef p) habs hL.1 hag hep)
  have hq₁ := sample_tendsto.eventually (coefficient_germ (hcoef q) habs hL.1 hag heq)
  let r := Module.finrank ℤ E.Point
  have ht := sample_tendsto.mono_right nhdsWithin_le_nhds
  have hpr : ContinuousAt (fun z : ℂ => q.eval z / p.eval z) 1 :=
    (q.continuous.continuousAt).div (p.continuous.continuousAt) hp
  have hnon : ¬ Tendsto (fun n : ℕ => (n : ℂ)^r * F (sample n)) atTop (𝓝 0) := by
    intro hz
    apply hw
    have hz' := hz.mul (hpr.tendsto.comp ht)
    rw [zero_mul] at hz'
    apply hz'.congr'
    filter_upwards [hp₁, hq₁, ht.eventually (p.continuous.continuousAt.eventually_ne hp)] with n h₁ h₂ h₃
    change (n : ℂ)^r * S p (sample n) *
      (q.eval (sample n) / p.eval (sample n)) = (n : ℂ)^r * S q (sample n)
    change S p (sample n) = p.eval (sample n) * L (sample n) at h₁
    change S q (sample n) = q.eval (sample n) * L (sample n) at h₂
    change p.eval (sample n) ≠ 0 at h₃
    rw [h₁,h₂]
    field_simp
  obtain ⟨t, ht₁, hsum⟩ := hep
  have hF : AnalyticOnNhd ℂ F (Metric.ball (2 : ℂ) t) := analytic_disk _ ht₁ hsum
  have hone : (1 : ℂ) ∈ Metric.ball (2 : ℂ) t := by
    simpa [Metric.mem_ball, dist_eq_norm, show (1 : ℂ) - 2 = -1 by norm_num] using ht₁
  obtain ⟨j,hjr,hj⟩ := jet_of_samples F r (hF 1 hone) hnon
  have hF₂ : F =ᶠ[𝓝 2] fun z => p.eval z * E.LSeries z := by
    dsimp only [F, S]
    rw [hcoef p]
    exact taylor_germ _ ((p.differentiable.analyticAt 2).mul ha)
  let u (k X : ℕ) := (-1 : ℂ)^k *
    ∑ d ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] a) 2 d
  let b (k X : ℕ) := ∑ i ∈ Finset.range (k+1),
    (k.choose i : ℂ) * iteratedDeriv i (fun z => p.eval z) 2 * u (k-i) X
  have hu (k : ℕ) : Tendsto (u k) atTop (𝓝 (iteratedDeriv k E.LSeries 2)) := by
    change Tendsto _ _ (𝓝 (iteratedDeriv k (LSeries a) 2))
    rw [LSeries_iteratedDeriv k habs]
    have hs : LSeriesSummable (LSeries.logMul^[k] a) 2 :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rwa [LSeries.absicssaOfAbsConv_logPowMul])
    exact hs.LSeriesHasSum.tendsto_sum_nat.const_mul _
  have hb (k : ℕ) : Tendsto (b k) atTop (𝓝 (iteratedDeriv k F 2)) := by
    rw [hF₂.iteratedDeriv_eq k, iteratedDeriv_fun_mul (p.differentiable.analyticAt (z := (2 : ℂ))).contDiffAt ha.contDiffAt]
    exact tendsto_finsetSum _ fun i _ => (hu (k-i)).const_mul _
  obtain ⟨ε, hε, hW⟩ := cutoff_of_jet ht₁ hF b hb j hj
  exact ⟨j, hjr, ε, hε, hW.frequently.mono fun _ hX => hX.frequently⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3_H2_R1
