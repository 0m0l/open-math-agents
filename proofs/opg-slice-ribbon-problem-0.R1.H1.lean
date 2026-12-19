import OMAReductions.R_opg_slice_ribbon_problem_0_R1
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open Filter Function InnerProductSpace MeasureTheory Set
open scoped Topology

namespace RadialMorse

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Arbitrarily small linear tilts remove all degenerate critical points in an open region. -/
theorem exists_small_tilt (g : Plane → ℝ) {u : Set Plane} (hu : IsOpen u)
    (hg : ContDiffOn ℝ 2 g u) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Plane, ‖a‖ < ε ∧ ∀ x ∈ u,
      fderiv ℝ (fun y => g y + ⟪a, y⟫_ℝ) x = 0 →
      Injective (fderiv ℝ (fderiv ℝ (fun y => g y + ⟪a, y⟫_ℝ)) x) := by
  let fromDual := (toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let gradNeg : Plane → Plane := fun x => -(fromDual (fderiv ℝ g x))
  let bad : Set Plane := {x ∈ u | ¬ Injective (fderiv ℝ (fderiv ℝ g) x)}
  let d (x : Plane) := -(fromDual.comp (fderiv ℝ (fderiv ℝ g) x))
  have hDiff (x : Plane) (hx : x ∈ u) : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.contDiffAt (hu.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)
  have hImage : volume (gradNeg '' bad) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := d)
      (fun x hx => ((fromDual.hasFDerivAt.comp x (hDiff x hx.1).hasFDerivAt).neg).hasFDerivWithinAt)
      (by
        intro x hx
        apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        intro hk
        apply hx.2
        intro y z hyz
        apply LinearMap.ker_eq_bot.mp hk
        change -(fromDual (fderiv ℝ (fderiv ℝ g) x y)) =
          -(fromDual (fderiv ℝ (fderiv ℝ g) x z))
        rw [hyz])
  obtain ⟨a, ha, haBad⟩ : ∃ a ∈ Metric.ball (0 : Plane) ε, a ∉ gradNeg '' bad := by
    by_contra! h
    have hm := measure_mono h (μ := (volume : Measure Plane))
    rw [hImage] at hm
    exact (Metric.measure_ball_pos volume (0 : Plane) hε).not_ge hm
  have hLinear (y : Plane) :
      HasFDerivAt (fun z => ⟪a, z⟫_ℝ) (innerSL ℝ a) y :=
    (innerSL ℝ a).hasFDerivAt
  have hFirst (y : Plane) (hy : y ∈ u) :
      fderiv ℝ (fun z => g z + ⟪a, z⟫_ℝ) y = fderiv ℝ g y + innerSL ℝ a :=
    (((hg.contDiffAt (hu.mem_nhds hy)).differentiableAt (by decide)).hasFDerivAt.add
      (hLinear y)).fderiv
  refine ⟨a, by simpa [Metric.mem_ball, dist_zero_right] using ha, ?_⟩
  intro x hx hzero
  have hSecond :
      fderiv ℝ (fderiv ℝ (fun z => g z + ⟪a, z⟫_ℝ)) x =
        fderiv ℝ (fderiv ℝ g) x := by
    apply HasFDerivAt.fderiv
    apply ((hDiff x hx).hasFDerivAt.add_const (innerSL ℝ a)).congr_of_eventuallyEq
    exact Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ u from hu.mem_nhds hx)
      (fun y hy => hFirst y hy)
  rw [hSecond]
  by_contra hBad
  apply haBad
  refine ⟨x, ⟨hx, hBad⟩, ?_⟩
  have hGradient : fderiv ℝ g x = -(innerSL ℝ a) :=
    eq_neg_of_add_eq_zero_left (hFirst x hx ▸ hzero)
  change -(fromDual (fderiv ℝ g x)) = a
  rw [hGradient, map_neg, neg_neg]
  exact (toDual ℝ Plane).symm_apply_apply a


end RadialMorse

open ContinuousLinearMap Filter Function Set
open OMA.S_opg_slice_ribbon_problem_0
open scoped ContDiff RealInnerProductSpace Topology

namespace RadialMorse

theorem zero_nondegenerate {f : Euclidean 2 → Euclidean 4} (hf : ContDiff ℝ 2 f)
    {x : Euclidean 2} (hx : f x = 0) (hi : Injective (fderiv ℝ f x)) :
    Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x) := by
  have hd := hf.differentiable (by decide)
  have hFirst : fderiv ℝ (radialHeight f) =
      fun y => (2 • innerSL ℝ (f y)).comp (fderiv ℝ f y) := by
    funext y
    exact ((hasStrictFDerivAt_norm_sq (f y)).hasFDerivAt.comp y
      (hd y).hasFDerivAt).fderiv
  let B : Euclidean 4 →L[ℝ] Euclidean 4 →L[ℝ] ℝ := 2 • innerSL ℝ
  have hD := (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  have hSecond := ((B.hasFDerivAt.comp x (hd x).hasFDerivAt).clm_comp hD.hasFDerivAt).fderiv
  rw [hFirst]
  change Injective (fderiv ℝ (fun y => (B (f y)).comp (fderiv ℝ f y)) x)
  simp only [Function.comp_apply] at hSecond
  rw [hSecond]
  rw [hx, map_zero]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hvv := DFunLike.congr_fun hv v
  have hNorm : 2 * ‖fderiv ℝ f x v‖ ^ 2 = 0 := by
    have hcomp : (compL ℝ (Euclidean 2) (Euclidean 4) ℝ) 0 = 0 := map_zero _
    rw [hcomp, zero_comp, zero_add] at hvv
    change (B (fderiv ℝ f x v)) (fderiv ℝ f x v) = 0 at hvv
    have heq (u : Euclidean 4) : (B u) u = 2 * ‖u‖ ^ 2 := by
      simp only [B, two_smul ℕ, add_apply]
      change ⟪u, u⟫ + ⟪u, u⟫ = 2 * ‖u‖ ^ 2
      rw [real_inner_self_eq_norm_sq, two_mul]
    rwa [heq] at hvv
  have hv0 : fderiv ℝ f x v = 0 := by
    by_contra hn
    exact (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos (norm_pos_iff.mpr hn) _)).ne' hNorm
  apply hi
  simpa using hv0

/-- Exponentiation preserves nondegeneracy at a critical point. -/
theorem exp_nondegenerate {g : Euclidean 2 → ℝ} {u : Set (Euclidean 2)} (hu : IsOpen u)
    (hg : ContDiffOn ℝ 2 g u) {x : Euclidean 2} (hx : x ∈ u)
    (hc : fderiv ℝ (fun y => Real.exp (g y)) x = 0)
    (h : fderiv ℝ g x = 0 → Injective (fderiv ℝ (fderiv ℝ g) x)) :
    Injective (fderiv ℝ (fderiv ℝ (fun y => Real.exp (g y))) x) := by
  have hD (y : Euclidean 2) (hy : y ∈ u) :
      DifferentiableAt ℝ g y := (hg.contDiffAt (hu.mem_nhds hy)).differentiableAt (by decide)
  have hFirst (y : Euclidean 2) (hy : y ∈ u) :
      fderiv ℝ (fun z => Real.exp (g z)) y = Real.exp (g y) • fderiv ℝ g y :=
    (hD y hy).hasFDerivAt.exp.fderiv
  have hpos := Real.exp_pos (g x)
  have hg0 : fderiv ℝ g x = 0 :=
    (smul_eq_zero.mp ((hFirst x hx).symm.trans hc)).resolve_left hpos.ne'
  have hD2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.contDiffAt (hu.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)
  have hExp := ((hD x hx).hasFDerivAt.exp.smul hD2.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ u from hu.mem_nhds hx)
      (fun y hy => hFirst y hy))
  rw [hExp.fderiv]
  intro v w hvw
  apply h hg0
  have heq : Real.exp (g x) • (fderiv ℝ (fderiv ℝ g) x v) =
      Real.exp (g x) • (fderiv ℝ (fderiv ℝ g) x w) := by
    simpa [hg0] using hvw
  exact (smul_right_injective _ hpos.ne') heq

noncomputable def radialTilt (φ : Euclidean 2 → ℝ) (a : Euclidean 2)
    (f : Euclidean 2 → Euclidean 4) (x : Euclidean 2) : Euclidean 4 :=
  Real.exp ((φ x * ⟪a, x⟫) / 2) • f x

theorem radialHeight_radialTilt (φ : Euclidean 2 → ℝ) (a : Euclidean 2)
    (f : Euclidean 2 → Euclidean 4) (x : Euclidean 2) :
    radialHeight (radialTilt φ a f) x =
      Real.exp (φ x * ⟪a, x⟫) * radialHeight f x := by
  unfold radialHeight radialTilt
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem radialHeight_tilt_eq_exp {φ : Euclidean 2 → ℝ} {a : Euclidean 2}
    {f : Euclidean 2 → Euclidean 4} {x : Euclidean 2} (hφ : φ x = 1) (hx : f x ≠ 0) :
    radialHeight (radialTilt φ a f) x =
      Real.exp (Real.log (radialHeight f x) + ⟪a, x⟫) := by
  rw [radialHeight_radialTilt, hφ, one_mul, Real.exp_add,
    Real.exp_log (show 0 < radialHeight f x from pow_pos (norm_pos_iff.mpr hx) _), mul_comm]


end RadialMorse

open Filter Function Set
open scoped ContDiff Topology

namespace RadialMorse

private theorem exists_injOn_nhds_of_strict {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {d : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f d x) (hd : Injective d) :
    ∃ s ∈ 𝓝 x, InjOn f s := by
  obtain ⟨K, hK, hAnti⟩ := d.injective_iff_antilipschitz.mp hd
  let c := K⁻¹ / 2
  have hc : 0 < c := half_pos (inv_pos.mpr hK)
  have hc' : c < K⁻¹ := half_lt_self (inv_pos.mpr hK)
  obtain ⟨s, hs, hApprox⟩ := hf.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨s, hs, ?_⟩
  have h := (hAnti.domRestrict s).add_lipschitzWith hApprox.lipschitz_sub hc'
  have heq : (fun z : s => d z + (f z - d z)) = s.domRestrict f := by
    funext z
    exact add_sub_cancel _ _
  change AntilipschitzWith _ (fun z : s => d z + (f z - d z)) at h
  rw [heq] at h
  exact injOn_iff_injective.mpr h.injective

private theorem slice_fderiv_eq {A E F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : A × E → F} {a : A} {x : E} (hG : DifferentiableAt ℝ G (a, x)) :
    fderiv ℝ (fun y => G (a, y)) x =
      (fderiv ℝ G (a, x)).comp (ContinuousLinearMap.inr ℝ A E) := by
  let j := ContinuousLinearMap.inr ℝ A E
  have hAffine : HasFDerivAt (fun y : E => (a, y)) j x := by
    simpa [j] using j.hasFDerivAt.const_add (a, (0 : E))
  exact (hG.hasFDerivAt.comp x hAffine).fderiv

/-- Compact slices of a smooth family stay injective near an injective immersed slice. -/
theorem eventually_injOn_slice {A E F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : A × E → F} {a₀ : A} {k : Set E}
    (hG : ContDiff ℝ 1 G) (hk : IsCompact k)
    (hInj : InjOn (fun x => G (a₀, x)) k)
    (hImm : ∀ x ∈ k, Injective (fderiv ℝ (fun y => G (a₀, y)) x)) :
    ∀ᶠ a in 𝓝 a₀, InjOn (fun x => G (a, x)) k := by
  let W := fun z : A × E => (z.1, G z)
  have hW : ContDiff ℝ 1 W := contDiff_fst.prodMk hG
  have hJoint (x : E) (hx : x ∈ k) : Injective (fderiv ℝ W (a₀, x)) := by
    let j := ContinuousLinearMap.inr ℝ A E
    have hdG := (hG.differentiable (by decide) (a₀, x)).hasFDerivAt
    have hFirst := (ContinuousLinearMap.fst ℝ A E).hasFDerivAt (x := (a₀, x))
    have hProd := (hFirst.prodMk hdG).fderiv
    change fderiv ℝ W (a₀, x) = _ at hProd
    rw [hProd]
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hvF : v.1 = 0 := congrArg Prod.fst hv
    have hvS : fderiv ℝ G (a₀, x) v = 0 := congrArg Prod.snd hv
    have hvJ : v = j v.2 := Prod.ext hvF rfl
    have hz : v.2 = 0 := by
      apply hImm x hx
      rw [slice_fderiv_eq hdG.differentiableAt, map_zero]
      change fderiv ℝ G (a₀, x) (j v.2) = 0
      rwa [← hvJ]
    exact Prod.ext hvF hz
  have hPairs : ∀ᶠ a in 𝓝 a₀, ∀ xy ∈ k ×ˢ k,
      G (a, xy.1) = G (a, xy.2) → xy.1 = xy.2 := by
    apply (hk.prod hk).eventually_forall_of_forall_eventually
    intro xy hxy
    by_cases hEq : xy.1 = xy.2
    · obtain ⟨x, y⟩ := xy
      change x = y at hEq
      subst y
      have hs := (hW.contDiffAt (x := (a₀, x))).hasStrictFDerivAt (by decide)
      obtain ⟨s, hs, hi⟩ := exists_injOn_nhds_of_strict hs (hJoint x hxy.1)
      let left := fun z : A × (E × E) => (z.1, z.2.1)
      let right := fun z : A × (E × E) => (z.1, z.2.2)
      have hL : Continuous left := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have hR : Continuous right := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      have hl := hL.continuousAt (x := (a₀, x, x)) hs
      have hr := hR.continuousAt (x := (a₀, x, x)) hs
      filter_upwards [hl, hr] with z hzL hzR he
      exact congrArg Prod.snd (hi hzL hzR (Prod.ext rfl he))
    · have hNe : G (a₀, xy.1) ≠ G (a₀, xy.2) :=
        fun he => hEq (hInj hxy.1 hxy.2 he)
      have hL : Continuous (fun z : A × (E × E) => G (z.1, z.2.1)) :=
        hG.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have hR : Continuous (fun z : A × (E × E) => G (z.1, z.2.2)) :=
        hG.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      have hn : ∀ᶠ z : A × (E × E) in 𝓝 (a₀, xy), G (z.1, z.2.1) ≠ G (z.1, z.2.2) :=
        (isOpen_ne_fun hL hR).mem_nhds (show (a₀, xy) ∈ _ from hNe)
      exact hn.mono fun _ hn he => (hn he).elim
  filter_upwards [hPairs] with a ha x hx y hy hxy
  exact ha (x, y) ⟨hx, hy⟩ hxy


end RadialMorse

open Filter Function Set
open OMA.S_opg_slice_ribbon_problem_0
open scoped ContDiff RealInnerProductSpace Topology

namespace RadialMorse

private theorem eventually_on_compact {A X Y : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    {k : Set X} (hk : IsCompact k) {a₀ : A} {q : A × X → Y}
    (hq : Continuous q) {V : Set Y} (hV : IsOpen V)
    (h : ∀ x ∈ k, q (a₀, x) ∈ V) :
    ∀ᶠ a in 𝓝 a₀, ∀ x ∈ k, q (a, x) ∈ V :=
  hk.eventually_forall_of_forall_eventually fun x hx => (hV.preimage hq).mem_nhds (h x hx)

private theorem continuous_slice_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Euclidean 2 × Euclidean 2 → F} (hG : ContDiff ℝ 1 G) :
    Continuous (fun z : Euclidean 2 × Euclidean 2 => fderiv ℝ (fun x => G (z.1, x)) z.2) := by
  have hSlice (z : Euclidean 2 × Euclidean 2) :
      fderiv ℝ (fun x => G (z.1, x)) z.2 =
        (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ (Euclidean 2) (Euclidean 2)) :=
    slice_fderiv_eq (hG.differentiable (by decide) z)
  simp_rw [hSlice]
  exact (hG.continuous_fderiv (by decide)).clm_comp continuous_const

private theorem exists_critical_core {f : Euclidean 2 → Euclidean 4}
    (hf : IsSliceDisk f) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ UnitDisk,
      x ∉ Metric.ball (0 : Euclidean 2) r → fderiv ℝ (radialHeight f) x ≠ 0 := by
  let C := UnitDisk ∩ {x | fderiv ℝ (radialHeight f) x = 0}
  have hRadial : ContDiff ℝ ∞ (radialHeight f) := hf.1.norm_sq ℝ
  have hC : IsCompact C := (isCompact_closedBall (0 : Euclidean 2) 1).inter_right
    (isClosed_eq (hRadial.continuous_fderiv (by simp)) continuous_const)
  have hLt {x : Euclidean 2} (hx : x ∈ C) : ‖x‖ < 1 := by
    have hLe : ‖x‖ ≤ 1 := by simpa [UnitDisk] using hx.1
    apply lt_of_le_of_ne hLe
    intro he
    exact ((hf.2.2 x hx.1).2.2.2 (by simpa [BoundaryCircle] using he)) hx.2
  by_cases hNonempty : C.Nonempty
  · obtain ⟨q, hq, hmax⟩ := hC.exists_isMaxOn hNonempty continuous_norm.continuousOn
    let r := (‖q‖ + 1) / 2
    have hqLt := hLt hq
    refine ⟨r, by dsimp [r]; positivity, by dsimp [r]; linarith, ?_⟩
    intro x hx hOut hx0
    have hXLe : ‖x‖ ≤ ‖q‖ := hmax (show x ∈ C from ⟨hx, hx0⟩)
    apply hOut
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [r]
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    exact fun x hx _ hx0 => hNonempty ⟨x, hx, hx0⟩

/-- A relative radial perturbation gives Morse height on a slice disk with the same boundary. -/
theorem exists_morse_slice {f : Euclidean 2 → Euclidean 4} (hf : IsSliceDisk f) :
    ∃ g : Euclidean 2 → Euclidean 4, IsSliceDisk g ∧ g '' BoundaryCircle = f '' BoundaryCircle ∧
      ∀ x ∈ Metric.ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight g) x = 0 →
        Injective (fderiv ℝ (fderiv ℝ (radialHeight g)) x) := by
  obtain ⟨r, hr, hr1, hCore⟩ := exists_critical_core hf
  let b : ContDiffBump (0 : Euclidean 2) :=
    ⟨r, (r + 1) / 2, hr, by linarith⟩
  have hb1 : b.rOut < 1 := by dsimp [b]; linarith
  let G := fun z : Euclidean 2 × Euclidean 2 => radialTilt b z.1 f z.2
  have hG : ContDiff ℝ ∞ G := by
    have hi : ContDiff ℝ ∞ (fun z : Euclidean 2 × Euclidean 2 => ⟪z.1, z.2⟫) :=
      ContDiff.inner ℝ contDiff_fst contDiff_snd
    exact ((((b.contDiff.comp contDiff_snd).mul hi).div_const 2).exp.smul
      (hf.1.comp contDiff_snd))
  have hAtZero : (fun x => G (0, x)) = f := by
    funext x
    simp [G, radialTilt]
  have hSmooth (a : Euclidean 2) : ContDiff ℝ ∞ (fun x => G (a, x)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  have hKeep {x : Euclidean 2} (hx : b.rOut < ‖x‖) (a : Euclidean 2) :
      (fun y => G (a, y)) =ᶠ[𝓝 x] f := by
    have h : ∀ᶠ y in 𝓝 x, b.rOut < ‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds
      (show x ∈ {y | b.rOut < ‖y‖} from hx)
    refine h.mono fun y hy => ?_
    have hb : b y = 0 := b.zero_of_le_dist (by simpa using hy.le)
    simp [G, radialTilt, hb]
  have hDiskCompact : IsCompact UnitDisk := isCompact_closedBall _ _
  have hInj : ∀ᶠ a in 𝓝 (0 : Euclidean 2), InjOn (fun x => G (a, x)) UnitDisk :=
    eventually_injOn_slice (hG.of_le (by simp)) hDiskCompact
      (hAtZero.symm ▸ hf.2.1) (by rw [hAtZero]; exact fun x hx => (hf.2.2 x hx).1)
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
  have hImm : ∀ᶠ a in 𝓝 (0 : Euclidean 2), ∀ x ∈ UnitDisk,
      Injective (fderiv ℝ (fun y => G (a, y)) x) := by
    have h0 (x : Euclidean 2) (hx : x ∈ UnitDisk) :
        Injective (fderiv ℝ (fun y => G (0, y)) x) := by
      rw [hAtZero]
      exact (hf.2.2 x hx).1
    exact eventually_on_compact hDiskCompact (continuous_slice_fderiv hG1)
      ContinuousLinearMap.isOpen_injective h0
  have hNorm : ∀ᶠ a in 𝓝 (0 : Euclidean 2),
      ∀ x ∈ Metric.closedBall (0 : Euclidean 2) b.rOut, ‖G (a, x)‖ < 1 := by
    have h0 (x : Euclidean 2) (hx : x ∈ Metric.closedBall (0 : Euclidean 2) b.rOut) :
        ‖G (0, x)‖ < 1 := by
      rw [congrFun hAtZero x]
      have hnx : ‖x‖ < 1 := (show ‖x‖ ≤ b.rOut by simpa using hx).trans_lt hb1
      have hd : x ∈ UnitDisk := by simpa [UnitDisk] using hnx.le
      exact lt_of_le_of_ne (hf.2.2 x hd).2.1 (fun he => hnx.ne (by
        simpa [BoundaryCircle] using (hf.2.2 x hd).2.2.1.mp he))
    exact eventually_on_compact (isCompact_closedBall (0 : Euclidean 2) b.rOut)
      hG.continuous.norm isOpen_Iio h0
  let R := fun z : Euclidean 2 × Euclidean 2 => ‖G z‖ ^ 2
  have hR : ContDiff ℝ ∞ R := hG.norm_sq ℝ
  have hCollarCompact : IsCompact (UnitDisk \ Metric.ball (0 : Euclidean 2) r) :=
    hDiskCompact.diff Metric.isOpen_ball
  have hCollar : ∀ᶠ a in 𝓝 (0 : Euclidean 2),
      ∀ x ∈ UnitDisk \ Metric.ball (0 : Euclidean 2) r,
        fderiv ℝ (radialHeight (fun y => G (a, y))) x ≠ 0 := by
    have hR1 : ContDiff ℝ 1 R := hR.of_le (by simp)
    have h0 (x : Euclidean 2) (hx : x ∈ UnitDisk \ Metric.ball 0 r) :
        fderiv ℝ (radialHeight (fun y => G (0, y))) x ≠ 0 := by
      rw [hAtZero]
      exact hCore x hx.1 hx.2
    exact eventually_on_compact hCollarCompact (continuous_slice_fderiv hR1)
      isClosed_singleton.isOpen_compl h0
  have hNear := ((hInj.and hImm).and hNorm).and hCollar
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let u := Metric.ball (0 : Euclidean 2) r ∩ {x | f x ≠ 0}
  have hu : IsOpen u := Metric.isOpen_ball.inter (isOpen_ne_fun hf.1.continuous continuous_const)
  let gLog := fun x => Real.log (radialHeight f x)
  have hBase2 : ContDiff ℝ 2 (radialHeight f) := (hf.1.norm_sq ℝ).of_le (by decide)
  have hLog : ContDiffOn ℝ 2 gLog u :=
    hBase2.contDiffOn.log fun x hx =>
      (pow_pos (norm_pos_iff.mpr hx.2) _).ne'
  obtain ⟨a, ha, hTilt⟩ := exists_small_tilt gLog hu hLog hε
  have haBall : a ∈ Metric.ball 0 ε := by simpa using ha
  obtain ⟨⟨⟨haInj, haImm⟩, haNorm⟩, haCollar⟩ := hBall haBall
  have hBoundary (x : Euclidean 2) (hx : x ∈ BoundaryCircle) : G (a, x) = f x :=
    (hKeep (hb1.trans_eq (show ‖x‖ = 1 by simpa [BoundaryCircle] using hx).symm) a).eq_of_nhds
  refine ⟨(fun x => G (a, x)), ⟨hSmooth a, haInj, ?_⟩, Set.image_congr hBoundary, ?_⟩
  · intro x hx
    refine ⟨haImm x hx, ?_⟩
    by_cases hB : x ∈ BoundaryCircle
    · have heq := (hf.2.2 x hx).2.2.1.mpr hB
      have heqX : ‖x‖ = 1 := by simpa [BoundaryCircle] using hB
      have hEventually := hKeep (hb1.trans_eq heqX.symm) a
      have hRad : radialHeight (fun y => G (a, y)) =ᶠ[𝓝 x] radialHeight f :=
        hEventually.mono fun y hy => by simp [radialHeight, hy]
      refine ⟨?_, ?_, ?_⟩
      · change ‖G (a, x)‖ ≤ 1
        rw [hBoundary x hB, heq]
      · change ‖G (a, x)‖ = 1 ↔ x ∈ BoundaryCircle
        rw [hBoundary x hB]
        exact (hf.2.2 x hx).2.2.1
      · rw [hRad.fderiv_eq]
        exact (hf.2.2 x hx).2.2.2
    · have hlt : ‖G (a, x)‖ < 1 := by
        by_cases hb : x ∈ Metric.closedBall (0 : Euclidean 2) b.rOut
        · exact haNorm x hb
        · have hOut : b.rOut < ‖x‖ := lt_of_not_ge (by simpa using hb)
          rw [(hKeep hOut a).eq_of_nhds]
          exact lt_of_le_of_ne (hf.2.2 x hx).2.1 (fun he => hB ((hf.2.2 x hx).2.2.1.mp he))
      exact ⟨hlt.le, ⟨fun he => (hlt.ne he).elim, fun hb => (hB hb).elim⟩, fun hy => (hB hy).elim⟩
  · intro x hx hcrit
    have hxD : x ∈ UnitDisk := Metric.ball_subset_closedBall hx
    by_cases hxR : x ∈ Metric.ball (0 : Euclidean 2) r
    · by_cases hfx : f x = 0
      · have hg2 : ContDiff ℝ 2 (fun y => G (a, y)) := (hSmooth a).of_le (by decide)
        exact zero_nondegenerate hg2 (by simp [G, radialTilt, hfx]) (haImm x hxD)
      · have hxU : x ∈ u := ⟨hxR, hfx⟩
        let w := fun y => gLog y + ⟪a, y⟫
        have hW : ContDiffOn ℝ 2 w u := hLog.add (innerSL ℝ a).contDiff.contDiffOn
        have hEq : radialHeight (fun y => G (a, y)) =ᶠ[𝓝 x] fun y => Real.exp (w y) := by
          refine Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ u from hu.mem_nhds hxU) ?_
          intro y hy
          exact radialHeight_tilt_eq_exp (b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.1)) hy.2
        rw [hEq.fderiv_eq] at hcrit
        rw [hEq.fderiv.fderiv_eq]
        exact exp_nondegenerate hu hW hxU hcrit (hTilt x hxU)
    · exact (haCollar x ⟨hxD, hxR⟩ hcrit).elim

end RadialMorse

theorem OMA.solution : OMA.R_opg_slice_ribbon_problem_0_R1.H1 := by
  intro K ⟨f, hf, hK⟩ _
  obtain ⟨g, hg, hgf, hm⟩ := RadialMorse.exists_morse_slice hf
  exact ⟨g, hg, hgf.trans hK, hm⟩
