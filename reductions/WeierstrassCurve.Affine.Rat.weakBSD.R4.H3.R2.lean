import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R4
import Mathlib

/-!
Test the central order by expanding the rank-normalized Dirichlet series at 2.
Geometric decay of its coefficients lets the series cross 1. Noncancellation
is only required on a subsequence of finite alternating sums. Neither test
involves the continuation, whose assigned value at 1 need not be canonical.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4_H3_R2

open Filter Metric
open scoped Topology

/-- Absolute convergence at a single point to the left of the expansion center. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    LSeriesSummable (fun n => (E.LFunction n : ℂ)) (7 / 4)

/-- A geometric bound for coefficients after dividing by the predicted factor. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point →
    let r := Module.finrank ℤ E.Point
    let F := fun z : ℂ => E.LSeries z / (z - 1) ^ r
    ∃ R : ℝ, 1 < R ∧ ∃ C : ℝ, ∀ n : ℕ, ‖iteratedDeriv n F 2 / n.factorial‖ * R ^ n ≤ C

/-- Arbitrarily long finite prefixes stay separated from zero at displacement -1. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point →
    let r := Module.finrank ℤ E.Point
    let F := fun z : ℂ => E.LSeries z / (z - 1) ^ r
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop,
      δ ≤ ‖∑ n ∈ Finset.range N, iteratedDeriv n F 2 / n.factorial * (-1 : ℂ) ^ n‖

/-- Transfer a germ at 2 to a punctured germ at 1 on a common disk. -/
private lemma transfer {L G : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hL : Meromorphic L)
    (hG : AnalyticOnNhd ℂ G (ball 2 R)) (seed : L =ᶠ[𝓝 2] G) :
    L =ᶠ[𝓝[≠] 1] G := by
  have hD : MeromorphicOn (L - G) (ball 2 R) :=
    fun z hz => (hL z).sub (hG z hz).meromorphicAt
  have pos : 0 < R := by linarith
  have hmem : (1 : ℂ) ∈ ball (2 : ℂ) R := by
    rw [mem_ball, dist_eq_norm, show (1 : ℂ) - 2 = -1 by norm_num, norm_neg, norm_one]
    exact hR
  have htwo : meromorphicOrderAt (L - G) 2 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr <|
      (seed.filter_mono nhdsWithin_le_nhds).mono fun _ hz => sub_eq_zero.mpr hz
  have hone : meromorphicOrderAt (L - G) 1 = ⊤ := by
    by_contra hn
    exact (hD.exists_meromorphicOrderAt_ne_top_iff_forall (isConnected_ball pos)).mp
      ⟨⟨1, hmem⟩, hn⟩ ⟨2, mem_ball_self pos⟩ htwo
  exact (meromorphicOrderAt_eq_top_iff.mp hone).mono fun _ hz => sub_eq_zero.mp hz

/-- A coefficient criterion for the exact order, allowing isolated changes of values. -/
lemma order_of_prefixes {L F : ℂ → ℂ} {r : ℕ} (hL : Meromorphic L)
    (hF : AnalyticAt ℂ F 2) (seed : L =ᶠ[𝓝 2] (fun z => (z - 1) ^ r * F z))
    (bound : ∃ R : ℝ, 1 < R ∧ ∃ C : ℝ, ∀ n : ℕ, ‖iteratedDeriv n F 2 / n.factorial‖ * R ^ n ≤ C)
    (sep : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop,
      δ ≤ ‖∑ n ∈ Finset.range N, iteratedDeriv n F 2 / n.factorial * (-1 : ℂ) ^ n‖) :
    meromorphicOrderAt L 1 = r := by
  obtain ⟨R, hR, C, hb⟩ := bound
  let a (n : ℕ) := iteratedDeriv n F 2 / n.factorial
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let S : ℂ → ℂ := fun z => p.sum (z - 2)
  let ρ : NNReal := ⟨R, by linarith⟩
  have hr : (ρ : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    unfold p
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact hb n
  have disk : ball (2 : ℂ) R ⊆ eball (2 : ℂ) p.radius := by
    rw [← Metric.eball_ofReal, show R = (ρ : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
    exact eball_subset_eball hr
  have hS : AnalyticOnNhd ℂ S (ball 2 R) :=
    (show AnalyticOnNhd ℂ S (eball 2 p.radius) by simpa [S] using p.analyticOnNhd.comp_sub 2).mono disk
  have hmem : (1 : ℂ) ∈ ball (2 : ℂ) R := by
    rw [mem_ball, dist_eq_norm, show (1 : ℂ) - 2 = -1 by norm_num, norm_neg, norm_one]
    exact hR
  have hsum : HasSum (fun n => a n * (-1 : ℂ) ^ n) (S 1) := by
    have hx : (1 : ℂ) - 2 ∈ eball 0 p.radius := by
      simpa [mem_eball, edist_eq_enorm_sub] using disk hmem
    have hs := p.hasSum hx
    change HasSum _ (p.sum (1 - 2))
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      show (1 : ℂ) - 2 = -1 by norm_num] using hs
  have hne : S 1 ≠ 0 := by
    intro hz
    obtain ⟨δ, hd, hf⟩ := sep
    have ht := hsum.tendsto_sum_nat.norm
    rw [hz, norm_zero] at ht
    obtain ⟨N, hN, hsmall⟩ := (hf.and_eventually (ht.eventually (gt_mem_nhds hd))).exists
    exact (not_lt_of_ge hN) hsmall
  let P := (fun z : ℂ => z - 1) ^ r
  have hP : AnalyticOnNhd ℂ P (ball 2 R) := fun _ _ => (analyticAt_id.sub analyticAt_const).pow _
  have heq : L =ᶠ[𝓝 2] P * S := by
    have hg : HasFPowerSeriesAt F p 2 := hF.hasFPowerSeriesAt
    filter_upwards [seed, hg.eventually_hasSum_sub] with z hz hs
    exact hz.trans (congrArg (fun w => (z - 1) ^ r * w) hs.tsum_eq.symm)
  have hgerm : L =ᶠ[𝓝[≠] 1] P * S := transfer hR hL (hP.mul hS) heq
  have hs1 := hS 1 hmem
  rw [meromorphicOrderAt_congr hgerm,
    meromorphicOrderAt_mul (hP 1 hmem).meromorphicAt hs1.meromorphicAt,
    hs1.meromorphicOrderAt_eq, hs1.analyticOrderAt_eq_zero.mpr hne]
  simp [P, meromorphicOrderAt_pow_id_sub_const]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.H3 := by
  intro h1 h2 h3 E _ hfin L hL
  have ha : AnalyticAt ℂ E.LSeries 2 := by
    apply LSeries_analyticOnNhd (fun n => (E.LFunction n : ℂ)) 2
    exact (h1 E).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))
  let r := Module.finrank ℤ E.Point
  have hp : AnalyticAt ℂ (fun z : ℂ => (z - 1) ^ r) 2 := (analyticAt_id.sub analyticAt_const).pow _
  have hden : (2 - 1 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  apply order_of_prefixes hL.1 (ha.div hp hden) _ (h2 E hfin) (h3 E hfin)
  filter_upwards [(Complex.isOpen_re_gt (3 / 2)).mem_nhds (by norm_num : (2 : ℂ) ∈ _)] with z hz
  have hn : z ≠ 1 := by
    rintro rfl
    norm_num at hz
  rw [hL.2 z hz, Pi.div_apply, mul_div_cancel₀ _ (pow_ne_zero r (sub_ne_zero.mpr hn))]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4_H3_R2
