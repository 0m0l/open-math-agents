import OMAStatements.S_mo_419957
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Two reflected balls obstruct local radial rearrangement

A smooth bump is one on one ball and zero on its reflection. Its energy on
their union is zero. The weak derivative condition forces a competitor to be
constant on the first ball, and radiality gives the same constant on the
second. Its second and fourth moments cannot both equal the volume of one ball.
-/

open MeasureTheory Metric Set Filter ContinuousLinearMap Function
open scoped Convolution ContDiff Topology

namespace OMA.S_mo_419957

section WeakRigidity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {u : V → ℝ} {G : V → V →L[ℝ] ℝ}

/-- A smooth averaging kernel has zero convolution derivative wherever its translated support
lies inside a ball on which all the distributional first derivatives vanish. -/
private theorem hasFDerivAt_average_zero
    (hum : LocallyIntegrable u μ) {a : V} {r : ℝ}
    (hweak : ∀ (ψ : V → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball a r → ∀ v : V, (∫ t, u t * fderiv ℝ ψ t v ∂μ) = 0)
    (φ : ContDiffBump (0 : V)) {x : V} (hx : x ∈ ball a (r - φ.rOut)) :
    HasFDerivAt ((φ.normed μ) ⋆[lsmul ℝ ℝ, μ] u) (0 : V →L[ℝ] ℝ) x := by
  let ψ : V → ℝ := fun t ↦ φ.normed μ (x - t)
  have hψ : ContDiff ℝ ∞ ψ :=
    φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hs : support ψ ⊆ closedBall x φ.rOut := by
    intro t ht
    have h : x - t ∈ support (φ.normed μ) := ht
    rw [φ.support_normed_eq, mem_ball_zero_iff] at h
    simpa [mem_closedBall, dist_eq_norm_sub'] using h.le
  have hts : tsupport ψ ⊆ ball a r := by
    apply (closure_minimal hs isClosed_closedBall).trans
    intro t ht
    have hdist := dist_triangle t x a
    rw [mem_ball] at hx ⊢
    rw [mem_closedBall] at ht
    linarith
  have hsub (t : V) : HasFDerivAt (fun y : V ↦ x - y) (-(ContinuousLinearMap.id ℝ V)) t := by
    exact (hasFDerivAt_id t).const_sub x
  have hder (t v : V) : fderiv ℝ ψ t v = -(fderiv ℝ (φ.normed μ) (x-t) v) := by
    have h := ((φ.contDiff_normed (μ := μ) (n := 1)).differentiable one_ne_zero
      (x - t)).hasFDerivAt.comp t (hsub t)
    change (fderiv ℝ ((φ.normed μ) ∘ fun y ↦ x - y) t) v = _
    rw [h.fderiv]
    simp
  rw [← convolution_flip]
  let L := (lsmul ℝ ℝ (E := ℝ)).flip
  have hsm : ContDiff ℝ 1 (φ.normed μ) := φ.contDiff_normed
  apply (φ.hasCompactSupport_normed.hasFDerivAt_convolution_right L hum hsm x).congr_fderiv
  ext v
  rw [convolution_precompR_apply L hum (φ.hasCompactSupport_normed.fderiv ℝ)
    (hsm.continuous_fderiv one_ne_zero)]
  have hi := hweak ψ hψ (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs)
    hts v
  simp only [hder, mul_neg, integral_neg, neg_eq_zero] at hi
  simpa [convolution_def, L, mul_comm] using hi

/-- A locally integrable real function whose weak derivative vanishes almost everywhere on a
ball is constant almost everywhere on that ball. The integral identity is the definition of the
weak derivative along all constant directions. -/
theorem ae_const_of_zero_on_ball
    (hu : ∀ (ψ : V → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ v : V,
      (∫ t, u t * fderiv ℝ ψ t v ∂μ) = -(∫ t, G t v * ψ t ∂μ))
    (hum : LocallyIntegrable u μ) (a : V) (r : ℝ) (hG : G =ᵐ[μ.restrict (ball a r)] 0) :
    ∃ c : ℝ, u =ᵐ[μ.restrict (ball a r)] fun _ ↦ c := by
  by_cases hr0 : r ≤ 0
  · exact ⟨0, by simp [ball_eq_empty.mpr hr0, Filter.EventuallyEq]⟩
  have hr := lt_of_not_ge hr0
  have hweak (ψ : V → ℝ) (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
      (hs : tsupport ψ ⊆ ball a r) (v : V) : (∫ t, u t * fderiv ℝ ψ t v ∂μ) = 0 := by
    rw [hu ψ hd hc v, neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hG] with t ht
    by_cases h : t ∈ ball a r
    · simp [ht h]
    · have hz : ψ t = 0 := notMem_support.mp (fun hh ↦ h (hs (subset_tsupport _ hh)))
      simp [hz]
  obtain ⟨s, -, hs, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  let φ : ℕ → ContDiffBump (0 : V) := fun n ↦ ⟨s n / 2, s n,
    half_pos (hs n).1, half_lt_self (hs n).1⟩
  let F : ℕ → V → ℝ := fun n ↦ (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] u
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (u x)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) (K := 2) hlim _ hum
    exact Eventually.of_forall fun n ↦ by change s n ≤ 2 * (s n / 2); linarith
  have heq (n : ℕ) {x y : V} (hx : x ∈ ball a (r - s n)) (hy : y ∈ ball a (r - s n)) :
      F n x = F n y := by
    have hd (z : V) (hz : z ∈ ball a (r - s n)) : HasFDerivAt (F n) (0 : V →L[ℝ] ℝ) z :=
      hasFDerivAt_average_zero hum hweak (φ n) hz
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball a _).isPreconnected
      (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hd z hz).fderiv) hx hy
  obtain ⟨y, hy, hfy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos μ a hr).ne' (ae_restrict_of_ae (s := ball a r) hconv)
  refine ⟨u y, (ae_restrict_iff' measurableSet_ball).mpr ?_⟩
  filter_upwards [hconv] with x hfx hx
  have hx' : dist x a < r := hx
  have hy' : dist y a < r := hy
  have hevent : (fun n ↦ F n x) =ᶠ[atTop] fun n ↦ F n y := by
    filter_upwards [(tendsto_order.1 hlim).2 (r - dist x a) (sub_pos.mpr hx'),
      (tendsto_order.1 hlim).2 (r - dist y a) (sub_pos.mpr hy')] with n hnx hny
    exact heq n (by rw [mem_ball]; linarith) (by rw [mem_ball]; linarith)
  exact tendsto_nhds_unique hfx (hfy.congr' hevent.symm)

end WeakRigidity

end OMA.S_mo_419957

namespace OMA.S_mo_419957.Counterexample

open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology

noncomputable def center : E 3 := EuclideanSpace.single 0 3

noncomputable abbrev positiveBall := ball center 1
noncomputable abbrev negativeBall := ball (-center) 1
noncomputable abbrev region := positiveBall ∪ negativeBall

noncomputable def bump : ContDiffBump center := ⟨1, 2, by norm_num, by norm_num⟩

private theorem dist_centers : dist center (-center) = 6 := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
  norm_num [center]

theorem balls_disjoint : Disjoint positiveBall negativeBall :=
  ball_disjoint_ball (by rw [dist_centers]; norm_num)

theorem bump_positive {x : E 3} (hx : x ∈ positiveBall) : bump x = 1 :=
  bump.one_of_mem_closedBall (ball_subset_closedBall hx)

theorem bump_negative {x : E 3} (hx : x ∈ negativeBall) : bump x = 0 := by
  apply bump.zero_of_le_dist
  change (2 : ℝ) ≤ dist x center
  have h := dist_triangle (-center) x center
  rw [dist_comm (-center) center, dist_centers, dist_comm (-center) x] at h
  have hx' : dist x (-center) < 1 := hx
  linarith

theorem bump_deriv_zero {x : E 3} (hx : x ∈ region) : fderiv ℝ bump x = 0 := by
  rcases hx with hx | hx
  · have h : (bump : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using bump_positive hy
    rw [h.fderiv_eq, fderiv_const_apply]
  · have h : (bump : E 3 → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using bump_negative hy
    rw [h.fderiv_eq, fderiv_const_apply]

/-- Integration by parts identifies the differential of the smooth witness
with its distributional differential. -/
theorem bump_weak : HasWeakDerivative bump (fderiv ℝ bump) := by
  intro φ hφ hφc v
  have hb : ContDiff ℝ ∞ (bump : E 3 → ℝ) := bump.contDiff
  have hdb : Continuous (fun x => fderiv ℝ bump x v) :=
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hdb.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  · exact (hb.continuous.mul hdφ).integrable_of_hasCompactSupport bump.hasCompactSupport.mul_right
  · exact (hb.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  · exact fun x _ => hb.differentiable (by simp) x
  · exact fun x _ => hφ.differentiable (by simp) x

theorem bump_mem : MemLp (bump : E 3 → ℝ) 6 volume :=
  bump.continuous.memLp_of_hasCompactSupport bump.hasCompactSupport

theorem bump_deriv_mem : MemLp (fderiv ℝ bump) 2 volume :=
  ((bump.contDiff : ContDiff ℝ ∞ _).continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    (bump.hasCompactSupport.fderiv ℝ)

theorem energy_bump : energy region (fderiv ℝ bump) = 0 := by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (isOpen_ball.union isOpen_ball).measurableSet] with x hx
  change ‖fderiv ℝ bump x‖ₑ ^ (2 : ℕ) = 0
  have h0 : ‖(0 : E 3 →L[ℝ] ℝ)‖ₑ = 0 := enorm_zero (E := E 3 →L[ℝ] ℝ)
  rw [bump_deriv_zero hx, h0, zero_pow (by decide : 2 ≠ 0)]

end OMA.S_mo_419957.Counterexample

namespace OMA.S_mo_419957.Counterexample

open MeasureTheory Metric Set Filter
open scoped ENNReal

private theorem neg_mem_positive_iff (x : E 3) : -x ∈ positiveBall ↔ x ∈ negativeBall := by
  change dist (-x) center < 1 ↔ dist x (-center) < 1
  rw [← dist_neg_neg x (-center), neg_neg]

theorem volume_negative : volume negativeBall = volume positiveBall := by
  have h : (Neg.neg : E 3 → E 3) ⁻¹' positiveBall = negativeBall :=
    Set.ext neg_mem_positive_iff
  rw [← h]
  exact (Measure.measurePreserving_neg (volume : Measure (E 3))).measure_preimage
    isOpen_ball.measurableSet.nullMeasurableSet

/-- Reflection transports the almost everywhere constant from one ball to its partner. -/
theorem const_negative {v : E 3 → ℝ} {c : ℝ}
    (hr : ∃ f : ℝ → ℝ, v =ᵐ[volume] fun x => f ‖x‖)
    (hc : v =ᵐ[volume.restrict positiveBall] fun _ => c) :
    v =ᵐ[volume.restrict negativeBall] fun _ => c := by
  obtain ⟨f, hf⟩ := hr
  have hn := (Measure.measurePreserving_neg (volume : Measure (E 3))).quasiMeasurePreserving.tendsto_ae
  have hc' := (ae_restrict_iff' isOpen_ball.measurableSet).mp hc
  apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
  filter_upwards [hf, hn hf, hn hc'] with x hx hxneg hconst hxmem
  change v (-x) = f ‖-x‖ at hxneg
  change -x ∈ positiveBall → v (-x) = c at hconst
  simpa [hx, hxneg, norm_neg] using hconst ((neg_mem_positive_iff x).2 hxmem)

private theorem moment_const_on {s : Set (E 3)} {v : E 3 → ℝ} {c : ℝ}
    (h : v =ᵐ[volume.restrict s] fun _ => c) (p : ℝ) :
    moment s v p = ‖c‖ₑ ^ p * volume s := by
  calc
    moment s v p = ∫⁻ _ in s, ‖c‖ₑ ^ p := lintegral_congr_ae
      (h.mono fun x hx => by simp only [hx])
    _ = _ := by simp

private theorem moment_union (v : E 3 → ℝ) (p : ℝ) :
    moment region v p = moment positiveBall v p + moment negativeBall v p :=
  lintegral_union isOpen_ball.measurableSet balls_disjoint

theorem moments_incompatible {v : E 3 → ℝ} {c : ℝ}
    (hp : v =ᵐ[volume.restrict positiveBall] fun _ => c)
    (hn : v =ᵐ[volume.restrict negativeBall] fun _ => c)
    (hm : ∀ p : ℝ, 1 < p → moment region v p = moment region bump p) : False := by
  have hb₁ : (bump : E 3 → ℝ) =ᵐ[volume.restrict positiveBall] fun _ => 1 :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hx => bump_positive hx
  have hb₀ : (bump : E 3 → ℝ) =ᵐ[volume.restrict negativeBall] fun _ => 0 :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hx => bump_negative hx
  have hvol₀ : volume positiveBall ≠ 0 := (measure_ball_pos volume center zero_lt_one).ne'
  have hvoltop : volume positiveBall ≠ ⊤ := measure_ball_lt_top.ne
  have hpow (p : ℝ) (hp' : 1 < p) : (2 : ℝ) * ‖c‖ ^ p = 1 := by
    have h := hm p hp'
    rw [moment_union, moment_union, moment_const_on hp, moment_const_on hn,
      moment_const_on hb₁, moment_const_on hb₀, volume_negative] at h
    have hpos : 0 < p := zero_lt_one.trans hp'
    have h' : (2 * ‖c‖ₑ ^ p) * volume positiveBall = 1 * volume positiveBall := by
      simpa [ENNReal.zero_rpow_of_pos hpos, two_mul, add_mul] using h
    have he := congrArg ENNReal.toReal ((ENNReal.mul_left_inj hvol₀ hvoltop).1 h')
    simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using he
  have h₂ := hpow 2 (by norm_num)
  have h₄ := hpow 4 (by norm_num)
  norm_num at h₂ h₄
  rw [show |c| ^ 4 = (|c| ^ 2) ^ 2 by ring, sq_abs] at h₄
  nlinarith [congrArg (fun t : ℝ => t ^ 2) h₂]

end OMA.S_mo_419957.Counterexample

open MeasureTheory Set Metric
open scoped ENNReal
open OMA.S_mo_419957 OMA.S_mo_419957.Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419957.main) := by
  intro h
  obtain ⟨v, H, hv, hH, hweak, -, hrad, henergy, hmom⟩ :=
    h 3 (by decide) region (isOpen_ball.union isOpen_ball).measurableSet bump (fderiv ℝ bump)
      bump_mem bump_deriv_mem bump_weak (Filter.Eventually.of_forall bump.nonneg')
  rw [energy_bump] at henergy
  have h0 := (lintegral_eq_zero_iff' (hH.1.restrict.enorm.pow_const (2 : ℕ))).1
    (le_antisymm henergy bot_le)
  have hz : H =ᵐ[volume.restrict region] 0 := by
    filter_upwards [h0] with x hx
    change ‖H x‖ₑ ^ (2 : ℕ) = 0 at hx
    exact (enorm_eq_zero (a := H x)).mp (eq_zero_of_pow_eq_zero hx)
  obtain ⟨c, hc⟩ := ae_const_of_zero_on_ball hweak (hv.locallyIntegrable (by norm_num))
    center 1 (ae_restrict_of_ae_restrict_of_subset subset_union_left hz)
  exact moments_incompatible hc (const_negative hrad hc) hmom
