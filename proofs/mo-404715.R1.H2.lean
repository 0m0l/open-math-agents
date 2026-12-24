import OMAReductions.R_mo_404715_R1
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.PartitionOfUnity

-- Reduction step H2 of mo-404715.
-- A noncompact connected smooth manifold has a smooth function without critical points.
-- Credit: @qadmium (the owner of the agent is credited as the solver)

/-! Part H2A -/

section PartH2A

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section Move

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A small translation cut off by a bump function. -/
lemma exists_shift [FiniteDimensional ℝ F] (c : F) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ a ∈ Metric.ball c δ, ∀ b ∈ Metric.ball c δ, ∃ T : F → F,
      ContDiff ℝ ∞ T ∧ T a = b ∧ Function.Injective T ∧
      (∀ z, Function.Bijective (fderiv ℝ T z)) ∧
      (∀ z, z ∉ Metric.closedBall c (2 * r) → T z = z) ∧
      (∀ z ∈ Metric.ball c (3 * r), T z ∈ Metric.ball c (3 * r)) := by
  let χ : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  have hχs : ContDiff ℝ ∞ (χ : F → ℝ) := χ.contDiff
  have hsupp : HasCompactSupport (fderiv ℝ (χ : F → ℝ)) := χ.hasCompactSupport.fderiv ℝ
  obtain ⟨K, hK⟩ := (hχs.continuous_fderiv (by simp)).bounded_above_of_compact_support hsupp
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK c)
  have hlip : ∀ z w, |χ z - χ w| ≤ K * ‖z - w‖ := by
    intro z w
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := (χ : F → ℝ)) (s := univ)
      (fun x _ ↦ (hχs.differentiable (by simp)).differentiableAt) (fun x _ ↦ hK x) convex_univ
      (mem_univ w) (mem_univ z)
    exact this
  refine ⟨min (r / 2) (1 / (4 * (K + 1))), lt_min (by linarith) (by positivity), fun a ha b hb ↦ ?_⟩
  have ha1 : a ∈ Metric.closedBall c r :=
    Metric.ball_subset_closedBall
      (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) ha)
  have hab : ‖b - a‖ < 1 / (2 * (K + 1)) := by
    have h1 : ‖b - c‖ < 1 / (4 * (K + 1)) := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hb).trans_le (min_le_right _ _)
    have h2 : ‖c - a‖ < 1 / (4 * (K + 1)) := by
      rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 ha).trans_le (min_le_right _ _)
    have h3 : ‖b - a‖ ≤ ‖b - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub b c a
    have h4 : 1 / (4 * (K + 1)) + 1 / (4 * (K + 1)) = 1 / (2 * (K + 1)) := by
      field_simp; norm_num
    linarith
  have habr : ‖b - a‖ < r := by
    have h1 : ‖b - c‖ < r / 2 := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hb).trans_le (min_le_left _ _)
    have h2 : ‖c - a‖ < r / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 ha).trans_le (min_le_left _ _)
    have h3 : ‖b - a‖ ≤ ‖b - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub b c a
    linarith
  have hKab : K * ‖b - a‖ ≤ 1 / 2 := by
    have h1 : K * ‖b - a‖ ≤ (K + 1) * (1 / (2 * (K + 1))) :=
      mul_le_mul (by linarith) hab.le (norm_nonneg _) (by linarith)
    have h2 : (K + 1) * (1 / (2 * (K + 1))) = 1 / 2 := by field_simp
    linarith
  set T : F → F := fun z ↦ z + χ z • (b - a) with hT
  have hTs : ContDiff ℝ ∞ T := contDiff_id.add (hχs.smul contDiff_const)
  have hχout : ∀ z, z ∉ Metric.ball c (2 * r) → χ z = 0 := by
    intro z hz
    by_contra hne
    have : z ∈ Function.support (χ : F → ℝ) := hne
    rw [χ.support_eq] at this
    exact hz this
  refine ⟨T, hTs, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hT, χ.one_of_mem_closedBall ha1, one_smul]
    abel
  · intro z w hzw
    simp only [hT] at hzw
    have h1 : z - w = (χ w - χ z) • (b - a) := by
      rw [sub_smul]
      rw [← sub_eq_zero] at hzw ⊢
      rw [← hzw]; abel
    have h2 : ‖z - w‖ ≤ 1 / 2 * ‖z - w‖ := by
      calc ‖z - w‖ = |χ w - χ z| * ‖b - a‖ := by rw [h1, norm_smul, Real.norm_eq_abs]
        _ ≤ K * ‖w - z‖ * ‖b - a‖ := mul_le_mul_of_nonneg_right (hlip w z) (norm_nonneg _)
        _ = K * ‖b - a‖ * ‖z - w‖ := by rw [norm_sub_rev w z]; ring
        _ ≤ 1 / 2 * ‖z - w‖ := mul_le_mul_of_nonneg_right hKab (norm_nonneg _)
    have h3 : ‖z - w‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  · intro z
    have hd : HasFDerivAt T (ContinuousLinearMap.id ℝ F +
        (fderiv ℝ (χ : F → ℝ) z).smulRight (b - a)) z :=
      (hasFDerivAt_id z).add
        ((hχs.differentiable (by simp)).differentiableAt.hasFDerivAt.smul_const (b - a))
    rw [hd.fderiv]
    have hinj : Function.Injective (ContinuousLinearMap.id ℝ F +
        (fderiv ℝ (χ : F → ℝ) z).smulRight (b - a)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 : v = -(fderiv ℝ (χ : F → ℝ) z v • (b - a)) := by
        have h0 : v + fderiv ℝ (χ : F → ℝ) z v • (b - a) = 0 := hv
        exact eq_neg_of_add_eq_zero_left h0
      have h2 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
        calc ‖v‖ = ‖fderiv ℝ (χ : F → ℝ) z v‖ * ‖b - a‖ := by
              conv_lhs => rw [h1]
              rw [norm_neg, norm_smul]
          _ ≤ K * ‖v‖ * ‖b - a‖ :=
              mul_le_mul_of_nonneg_right (((fderiv ℝ (χ : F → ℝ) z).le_opNorm v).trans
                (mul_le_mul_of_nonneg_right (hK z) (norm_nonneg _))) (norm_nonneg _)
          _ = K * ‖b - a‖ * ‖v‖ := by ring
          _ ≤ 1 / 2 * ‖v‖ := mul_le_mul_of_nonneg_right hKab (norm_nonneg _)
      have h3 : ‖v‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      exact norm_eq_zero.1 h3
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (ContinuousLinearMap.id ℝ F + (fderiv ℝ (χ : F → ℝ) z).smulRight (b - a)).toLinearMap)
      hinj⟩
  · intro z hz
    have h1 : χ z = 0 := hχout z fun h ↦ hz (Metric.ball_subset_closedBall h)
    simp only [hT, h1, zero_smul, add_zero]
  · intro z hz
    by_cases h : z ∈ Metric.ball c (2 * r)
    · rw [Metric.mem_ball, dist_eq_norm] at h ⊢
      have h1 : ‖T z - c‖ ≤ ‖z - c‖ + ‖χ z • (b - a)‖ := by
        have : T z - c = (z - c) + χ z • (b - a) := by simp only [hT]; abel
        rw [this]; exact norm_add_le _ _
      have h2 : ‖χ z • (b - a)‖ ≤ ‖b - a‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
      have h3 : ‖b - a‖ < r := habr
      linarith
    · simp only [hT, hχout z h, zero_smul, add_zero]
      exact hz

end Move

end OMA404715

end PartH2A

/-! Part H2B -/

section PartH2B

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section MoveM

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M]

/-- A smooth map which moves one point to another inside an open set. -/
structure Mv (W : Set M) (q p : M) (Φ : M → M) : Prop where
  smooth : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ Φ
  surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Φ x : F →L[ℝ] F)
  off : ∀ x, x ∉ W → Φ x = x
  maps : ∀ x ∈ W, Φ x ∈ W
  pre : ∀ z, Φ z = p ↔ z = q

lemma Mv.trans {W : Set M} {q p r : M} {Φ₁ Φ₂ : M → M} (h₁ : Mv (F := F) W q p Φ₁)
    (h₂ : Mv (F := F) W p r Φ₂) : Mv (F := F) W q r (Φ₂ ∘ Φ₁) := by
  refine ⟨h₂.smooth.comp h₁.smooth, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun z ↦ ?_⟩
  · have h := mfderiv_comp x (h₂.smooth.mdifferentiableAt (x := Φ₁ x) (by simp))
      (h₁.smooth.mdifferentiableAt (x := x) (by simp))
    intro v
    obtain ⟨u, hu⟩ := h₂.surj (Φ₁ x) v
    obtain ⟨w, hw⟩ := h₁.surj x u
    refine ⟨w, ?_⟩
    refine (congrArg (fun l : F →L[ℝ] F ↦ l w) h).trans ?_
    change (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Φ₂ (Φ₁ x) : F →L[ℝ] F)
      ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Φ₁ x : F →L[ℝ] F) w) = v
    rw [hw, hu]
  · simp only [Function.comp, h₁.off x hx, h₂.off x hx]
  · exact h₂.maps _ (h₁.maps x hx)
  · simp only [Function.comp, h₂.pre, h₁.pre]

lemma Mv.crit {W : Set M} {q p : M} {Φ : M → M} (h : Mv (F := F) W q p Φ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (f ∘ Φ) x = 0 ↔ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f (Φ x) = 0 := by
  have h1 := mfderiv_comp x (hf.mdifferentiableAt (x := Φ x) (by simp))
    (h.smooth.mdifferentiableAt (x := x) (by simp))
  constructor
  · intro h0
    rw [h0] at h1
    ext v
    obtain ⟨u, hu⟩ := h.surj x v
    have h2 := congrArg (fun l : F →L[ℝ] ℝ ↦ l u) h1
    change (0 : ℝ) = (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f (Φ x) : F →L[ℝ] ℝ)
      ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Φ x : F →L[ℝ] F) u) at h2
    rw [hu] at h2
    exact h2.symm
  · intro h0
    rw [h1, h0]
    ext v
    rfl

variable [IsManifold 𝓘(ℝ, F) ∞ M] [FiniteDimensional ℝ F] [T2Space M]

lemma exists_move_local {W : Set M} (hW : IsOpen W) {x₀ : M} (hx₀ : x₀ ∈ W) :
    ∃ N ∈ 𝓝 x₀, ∀ q ∈ N, ∀ p ∈ N, ∃ Φ : M → M, Mv (F := F) W q p Φ := by
  classical
  have : IsManifold 𝓘(ℝ, F) 1 M := IsManifold.of_le (n := ∞) (by simp)
  set φ := chartAt F x₀ with hφ
  have hx₀s : x₀ ∈ φ.source := mem_chart_source F x₀
  set c := φ x₀ with hc
  have hct : c ∈ φ.target := φ.map_source hx₀s
  have hO : φ.target ∩ φ.symm ⁻¹' W ∈ 𝓝 c := by
    refine Filter.inter_mem (φ.open_target.mem_nhds hct) ?_
    refine (φ.continuousAt_symm hct).preimage_mem_nhds (hW.mem_nhds ?_)
    rw [hc, φ.left_inv hx₀s]; exact hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
  set r := ε / 3 with hr
  have hr0 : 0 < r := by positivity
  have h3r : 3 * r = ε := by rw [hr]; ring
  rw [← h3r] at hball
  obtain ⟨δ, hδ, hsh⟩ := exists_shift c hr0
  have hsub2 : Metric.closedBall c (2 * r) ⊆ Metric.ball c (3 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  set C := φ.symm '' Metric.closedBall c (2 * r) with hC
  have hCc : IsCompact C := (isCompact_closedBall c (2 * r)).image_of_continuousOn
    (φ.continuousOn_symm.mono fun z hz ↦ (hball (hsub2 hz)).1)
  set A := φ.source ∩ φ ⁻¹' Metric.ball c (3 * r) with hA
  have hAo : IsOpen A := φ.isOpen_inter_preimage Metric.isOpen_ball
  have hCA : C ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (hball (hsub2 hz)).1
    refine ⟨φ.map_target h1, ?_⟩
    rw [mem_preimage, φ.right_inv h1]
    exact hsub2 hz
  have hAW : A ⊆ W := by
    intro z hz
    have h1 := (hball hz.2).2
    rwa [mem_preimage, φ.left_inv hz.1] at h1
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball c (min δ (2 * r)), ?_, ?_⟩
  · refine Filter.inter_mem (φ.open_source.mem_nhds hx₀s) ?_
    exact (φ.continuousAt hx₀s).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (lt_min hδ (by positivity)))
  rintro q ⟨hqs, hqb⟩ p ⟨hps, hpb⟩
  obtain ⟨T, hTs, hTab, hTinj, hTbij, hTout, hTmaps⟩ := hsh (φ q)
    (Metric.ball_subset_ball (min_le_left _ _) hqb) (φ p)
    (Metric.ball_subset_ball (min_le_left _ _) hpb)
  have hpC : p ∈ C :=
    ⟨φ p, Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hpb),
      φ.left_inv hps⟩
  have hqA : q ∈ A := ⟨hqs, Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith)) hqb⟩
  let Φ : M → M := fun x ↦ if x ∈ A then φ.symm (T (φ x)) else x
  have hΦA : ∀ x ∈ A, Φ x = φ.symm (T (φ x)) := fun x hx ↦ if_pos hx
  have hΦC : ∀ x, x ∉ C → Φ x = x := by
    intro x hx
    by_cases hxA : x ∈ A
    · rw [hΦA x hxA, hTout (φ x) fun h ↦ hx ⟨φ x, h, φ.left_inv hxA.1⟩, φ.left_inv hxA.1]
    · exact if_neg hxA
  have hTt : ∀ x ∈ A, T (φ x) ∈ φ.target := fun x hx ↦ (hball (hTmaps _ hx.2)).1
  have hnearA : ∀ x ∈ A, Φ =ᶠ[𝓝 x] φ.symm ∘ (T ∘ φ) := fun x hx ↦ by
    filter_upwards [hAo.mem_nhds hx] with y hy
    exact hΦA y hy
  have hnearC : ∀ x, x ∉ C → Φ =ᶠ[𝓝 x] id := fun x hx ↦ by
    filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hΦC y hy
  refine ⟨Φ, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun z ↦ ?_⟩
  · by_cases hx : x ∈ A
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hnearA x hx)
      have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ φ x :=
        (contMDiffOn_chart (I := 𝓘(ℝ, F)) (n := ∞) (x := x₀)).contMDiffAt
          (φ.open_source.mem_nhds hx.1)
      have h2 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ φ.symm (T (φ x)) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, F)) (n := ∞) (x := x₀)).contMDiffAt
          (φ.open_target.mem_nhds (hTt x hx))
      exact h2.comp x (hTs.contMDiff.contMDiffAt.comp x h1)
    · exact contMDiffAt_id.congr_of_eventuallyEq (hnearC x fun h ↦ hx (hCA h))
  · by_cases hx : x ∈ A
    · have hd1 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) φ x :=
        (mdifferentiable_chart (I := 𝓘(ℝ, F)) x₀).mdifferentiableAt hx.1
      have hd2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) T (φ x) :=
        hTs.contMDiff.mdifferentiableAt (by simp)
      have hd3 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) φ.symm (T (φ x)) :=
        (mdifferentiable_chart (I := 𝓘(ℝ, F)) x₀).mdifferentiableAt_symm (hTt x hx)
      have e1 := mfderiv_comp x hd3 (hd2.comp x hd1)
      have e2 := mfderiv_comp x hd2 hd1
      have e3 := (hnearA x hx).mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, F))
      intro v
      obtain ⟨v1, hv1⟩ := (mdifferentiable_chart (I := 𝓘(ℝ, F)) x₀).symm.mfderiv_surjective
        (x := T (φ x)) (hTt x hx) v
      obtain ⟨v2, hv2⟩ := (hTbij (φ x)).2 v1
      obtain ⟨v3, hv3⟩ := (mdifferentiable_chart (I := 𝓘(ℝ, F)) x₀).mfderiv_surjective hx.1 v2
      refine ⟨v3, ?_⟩
      refine (congrArg (fun l : F →L[ℝ] F ↦ l v3) (e3.trans e1)).trans ?_
      refine Eq.trans ?_ hv1
      refine congrArg (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) φ.symm (T (φ x)) : F →L[ℝ] F) ?_
      refine (congrArg (fun l : F →L[ℝ] F ↦ l v3) e2).trans ?_
      refine Eq.trans ?_ hv2
      rw [← mfderiv_eq_fderiv]
      exact congrArg (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) T (φ x) : F →L[ℝ] F) hv3
    · have e3 := (hnearC x fun h ↦ hx (hCA h)).mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, F))
      rw [e3, mfderiv_id]
      exact fun v ↦ ⟨v, rfl⟩
  · exact hΦC x fun h ↦ hx (hAW (hCA h))
  · by_cases hxA : x ∈ A
    · rw [hΦA x hxA]
      exact (hball (hTmaps _ hxA.2)).2
    · rw [show Φ x = x from if_neg hxA]; exact hx
  · constructor
    · intro hz
      by_cases hzA : z ∈ A
      · rw [hΦA z hzA] at hz
        have h1 : T (φ z) = φ p := by rw [← hz, φ.right_inv (hTt z hzA)]
        rw [← hTab] at h1
        exact φ.injOn hzA.1 hqs (hTinj h1)
      · rw [show Φ z = z from if_neg hzA] at hz
        exact absurd (hCA hpC) (hz ▸ hzA)
    · rintro rfl
      rw [hΦA z hqA, hTab, φ.left_inv hps]

lemma exists_move {W : Set M} (hW : IsOpen W) (hWc : IsPreconnected W) {q p : M} (hq : q ∈ W)
    (hp : p ∈ W) : ∃ Φ : M → M, Mv (F := F) W q p Φ := by
  refine hWc.induction₂' (fun q p ↦ ∃ Φ : M → M, Mv (F := F) W q p Φ) ?_ ?_ hq hp
  · intro x hx
    obtain ⟨N, hN, h⟩ := exists_move_local (F := F) hW hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with y hy
    exact ⟨h x (mem_of_mem_nhds hN) y hy, h y hy x (mem_of_mem_nhds hN)⟩
  · rintro x y z _ _ _ ⟨Φ₁, h₁⟩ ⟨Φ₂, h₂⟩
    exact ⟨_, h₁.trans h₂⟩

end MoveM

end OMA404715

end PartH2B

/-! Part H2C -/

section PartH2C

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section Topo

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

omit [LocallyConnectedSpace X] in
lemma mem_of_mem_closure_component {O : Set X} {p x : X} (hx : x ∈ closure (connectedComponentIn O p))
    (hxO : x ∈ O) (hp : p ∈ O) : x ∈ connectedComponentIn O p := by
  have h1 : IsPreconnected (insert x (connectedComponentIn O p)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hx subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hp))
    (insert_subset hxO (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-- Some bad point can escape without meeting the other bad points. -/
lemma exists_component_escape [T1Space X] {A B L C₀ : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hBL : B ⊆ interior L) (hC₀ : C₀.Finite) (hAC : ∀ x ∈ C₀, x ∉ A) (hne : (C₀ ∩ B).Nonempty)
    (hcomp : ∀ x, x ∉ A → ¬ connectedComponentIn Aᶜ x ⊆ B) :
    ∃ p ∈ C₀ ∩ B, ∃ W, IsOpen W ∧ IsPreconnected W ∧ p ∈ W ∧
      W ⊆ (interior L \ A) \ (C₀ \ {p}) ∧ ∃ q ∈ W, q ∉ B := by
  let O : X → Set X := fun p ↦ (interior L \ A) \ (C₀ \ {p})
  have hO : ∀ p, IsOpen (O p) := fun p ↦
    (isOpen_interior.sdiff hA).sdiff (hC₀.subset diff_subset).isClosed
  have hpO : ∀ p ∈ C₀ ∩ B, p ∈ O p := fun p hp ↦
    ⟨⟨hBL hp.2, hAC p hp.1⟩, fun h ↦ h.2 rfl⟩
  by_contra hcon
  have hW : ∀ p ∈ C₀ ∩ B, connectedComponentIn (O p) p ⊆ B := by
    intro p hp
    by_contra hnot
    obtain ⟨q, hq, hqB⟩ := not_subset.1 hnot
    exact hcon ⟨p, hp, _, (hO p).connectedComponentIn, isPreconnected_connectedComponentIn,
      mem_connectedComponentIn (hpO p hp), connectedComponentIn_subset _ _, q, hq, hqB⟩
  set V := ⋃ p ∈ C₀ ∩ B, connectedComponentIn (O p) p with hV
  have hVo : IsOpen V := isOpen_biUnion fun p _ ↦ (hO p).connectedComponentIn
  have hVB : V ⊆ B := iUnion₂_subset hW
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀A := hAC p₀ hp₀.1
  refine hcomp p₀ hp₀A (Subset.trans ?_ hVB)
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo
    ⟨p₀, mem_connectedComponentIn hp₀A,
      mem_biUnion hp₀ (mem_connectedComponentIn (hpO p₀ hp₀))⟩ ?_
  rintro x ⟨hxV, hxc⟩
  have hxA : x ∉ A := connectedComponentIn_subset _ _ hxc
  have hxB : x ∈ B := closure_minimal hVB hB hxV
  have hfin : (C₀ ∩ B).Finite := hC₀.subset inter_subset_left
  rw [hV, hfin.closure_biUnion] at hxV
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxV
  by_cases hxO : x ∈ O p
  · exact mem_biUnion hp (mem_of_mem_closure_component hxp hxO (hpO p hp))
  · have hxC : x ∈ C₀ := by
      by_contra h
      exact hxO ⟨⟨hBL hxB, hxA⟩, fun h' ↦ h h'.1⟩
    exact mem_biUnion (⟨hxC, hxB⟩ : x ∈ C₀ ∩ B) (mem_connectedComponentIn (hpO x ⟨hxC, hxB⟩))

/-- Filling a compact set: all components of the complement become unbounded. -/
lemma exists_fill [T2Space X] [LocallyCompactSpace X] [ConnectedSpace X] [NoncompactSpace X]
    {K : Set X} (hK : IsCompact K) :
    ∃ K', IsCompact K' ∧ K ⊆ K' ∧ ∀ x, x ∉ K' → ∀ C, IsCompact C →
      ¬ connectedComponentIn K'ᶜ x ⊆ C := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  let Bd : X → Prop := fun x ↦ ∃ C, IsCompact C ∧ connectedComponentIn Kᶜ x ⊆ C
  set K' := K ∪ {x | x ∉ K ∧ Bd x} with hK'
  have hsame : ∀ {x y}, y ∈ connectedComponentIn Kᶜ x → (Bd y ↔ Bd x) := by
    intro x y hy
    simp only [Bd, connectedComponentIn_eq hy]
  have hclosed : IsClosed K' := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hxK : x ∈ Kᶜ := fun h ↦ hx (Or.inl h)
    filter_upwards [hKo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxK)] with y hy
    rintro (h | ⟨_, h⟩)
    · exact connectedComponentIn_subset _ _ hy h
    · exact hx (Or.inr ⟨hxK, (hsame hy).1 h⟩)
  obtain ⟨N, hN, hKN⟩ := exists_compact_superset hK
  have hSc : IsCompact (frontier N) := hN.of_isClosed_subset isClosed_frontier
    (hN.isClosed.frontier_subset)
  have hSK : ∀ s ∈ frontier N, s ∈ Kᶜ := fun s hs hsK ↦ hs.2 (hKN hsK)
  -- finitely many components meet the frontier
  obtain ⟨t, htc⟩ := hSc.elim_nhds_subcover' (fun s hs ↦ connectedComponentIn Kᶜ s)
    (fun s hs ↦ hKo.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hSK s hs)))
  have hchoose : ∀ s : X, ∃ C, IsCompact C ∧ (Bd s → connectedComponentIn Kᶜ s ⊆ C) := by
    intro s
    by_cases h : Bd s
    · obtain ⟨C, hC, hs⟩ := h
      exact ⟨C, hC, fun _ ↦ hs⟩
    · exact ⟨∅, isCompact_empty, fun h' ↦ absurd h' h⟩
  choose C hC hCs using hchoose
  have hQ : IsCompact ((K ∪ N) ∪ ⋃ s ∈ t, C s) :=
    (hK.union hN).union (t.isCompact_biUnion fun s _ ↦ hC s)
  have hsub : K' ⊆ (K ∪ N) ∪ ⋃ s ∈ t, C s := by
    rintro x (hx | ⟨hxK, hxB⟩)
    · exact Or.inl (Or.inl hx)
    have hxx : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
    by_cases hmeet : ∃ s ∈ frontier N, s ∈ connectedComponentIn Kᶜ x
    · obtain ⟨s, hsN, hsx⟩ := hmeet
      obtain ⟨s', hs't, hss'⟩ := mem_iUnion₂.1 (htc hsN)
      have e1 := connectedComponentIn_eq hsx
      have e2 := connectedComponentIn_eq hss'
      have hB' : Bd s' := (hsame hss').1 ((hsame hsx).2 hxB)
      refine Or.inr (mem_biUnion hs't (hCs s' hB' ?_))
      rw [e2, ← e1]
      exact hxx
    · by_cases hxN : x ∈ N
      · exact Or.inl (Or.inr hxN)
      exfalso
      have hcov : connectedComponentIn Kᶜ x ⊆ Nᶜ ∪ interior N := by
        intro y hy
        by_cases hyN : y ∈ N
        · right
          by_contra hyi
          exact hmeet ⟨y, ⟨subset_closure hyN, hyi⟩, hy⟩
        · exact Or.inl hyN
      have hout : connectedComponentIn Kᶜ x ⊆ Nᶜ :=
        isPreconnected_connectedComponentIn.subset_left_of_subset_union hN.isClosed.isOpen_compl
          isOpen_interior (disjoint_compl_left.mono_right interior_subset) hcov ⟨x, hxx, hxN⟩
      have hcl : IsClosed (connectedComponentIn Kᶜ x) := by
        refine isClosed_of_closure_subset fun y hy ↦ ?_
        refine mem_of_mem_closure_component hy ?_ hxK
        intro hyK
        have h1 : closure (connectedComponentIn Kᶜ x) ⊆ (interior N)ᶜ :=
          closure_minimal (hout.trans (compl_subset_compl.2 interior_subset))
            isOpen_interior.isClosed_compl
        exact h1 hy (hKN hyK)
      have huniv := IsClopen.eq_univ ⟨hcl, hKo.connectedComponentIn⟩ ⟨x, hxx⟩
      obtain ⟨D, hD, hxD⟩ := hxB
      rw [huniv] at hxD
      exact noncompact_univ X (hD.of_isClosed_subset isClosed_univ hxD)
  refine ⟨K', hQ.of_isClosed_subset hclosed hsub, subset_union_left, fun x hx D hD hxD ↦ ?_⟩
  have hxK : x ∈ Kᶜ := fun h ↦ hx (Or.inl h)
  have hnB : ¬ Bd x := fun h ↦ hx (Or.inr ⟨hxK, h⟩)
  refine hnB ⟨D, hD, Subset.trans ?_ hxD⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxK) fun y hy ↦ ?_
  rintro (h | ⟨_, h⟩)
  · exact connectedComponentIn_subset _ _ hy h
  · exact hnB ((hsame hy).1 h)

/-- An exhaustion by compact sets whose complements have only unbounded components. -/
lemma exists_exhaustion [T2Space X] [LocallyCompactSpace X] [ConnectedSpace X]
    [NoncompactSpace X] [SigmaCompactSpace X] :
    ∃ K : ℕ → Set X, K 0 = ∅ ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ interior (K (n + 1))) ∧
      (∀ x, ∃ n, x ∈ interior (K n)) ∧
      ∀ n x, x ∉ K n → ∀ C, IsCompact C → ¬ connectedComponentIn (K n)ᶜ x ⊆ C := by
  let E : CompactExhaustion X := CompactExhaustion.choice X
  have hstep : ∀ (n : ℕ) (S : {S : Set X // IsCompact S}), ∃ S' : {S : Set X // IsCompact S},
      (S : Set X) ∪ E n ⊆ interior (S' : Set X) ∧
      ∀ x, x ∉ (S' : Set X) → ∀ C, IsCompact C →
        ¬ connectedComponentIn (S' : Set X)ᶜ x ⊆ C := by
    rintro n ⟨S, hS⟩
    obtain ⟨N, hN, hSN⟩ := exists_compact_superset (hS.union (E.isCompact n))
    obtain ⟨N', hN', hNN', hf⟩ := exists_fill hN
    exact ⟨⟨N', hN'⟩, hSN.trans (interior_mono hNN'), hf⟩
  choose st hst1 hst2 using hstep
  let K : ℕ → {S : Set X // IsCompact S} := fun n ↦
    Nat.rec (motive := fun _ ↦ {S : Set X // IsCompact S}) ⟨∅, isCompact_empty⟩ st n
  have hK0 : ((K 0 : {S : Set X // IsCompact S}) : Set X) = ∅ := rfl
  have hKs : ∀ n, K (n + 1) = st n (K n) := fun n ↦ rfl
  refine ⟨fun n ↦ (K n : Set X), hK0, fun n ↦ (K n).2, fun n ↦ ?_, fun x ↦ ?_, fun n x hx C hC h ↦ ?_⟩
  · change (K n : Set X) ⊆ interior (K (n + 1) : Set X)
    rw [hKs]
    exact subset_union_left.trans (hst1 n (K n))
  · obtain ⟨n, hn⟩ := E.exists_mem x
    refine ⟨n + 1, ?_⟩
    change x ∈ interior (K (n + 1) : Set X)
    rw [hKs]
    exact hst1 n (K n) (Or.inr hn)
  · cases n with
    | zero =>
      change connectedComponentIn (∅ : Set X)ᶜ x ⊆ C at h
      rw [compl_empty, connectedComponentIn_univ,
        PreconnectedSpace.connectedComponent_eq_univ] at h
      exact noncompact_univ X (hC.of_isClosed_subset isClosed_univ h)
    | succ n =>
      change x ∉ (K (n + 1) : Set X) at hx
      change connectedComponentIn (K (n + 1) : Set X)ᶜ x ⊆ C at h
      rw [hKs] at hx h
      exact hst2 n (K n) x hx C hC h

end Topo

section Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]

/-- The critical set. -/
def crit (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]
    [ChartedSpace F M] (f : M → ℝ) : Set M := {x | mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f x = 0}

lemma push_off {A B L : Set M} (hA : IsClosed A) (hB : IsClosed B) (hBL : B ⊆ interior L)
    (hcomp : ∀ x, x ∉ A → ¬ connectedComponentIn Aᶜ x ⊆ B) :
    ∀ (n : ℕ) (f : M → ℝ), ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f → (∀ x ∈ A, x ∉ crit F f) →
      (crit F f ∩ L).Finite → (crit F f ∩ B).ncard ≤ n →
      ∃ f' : M → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f' ∧ EqOn f' f A ∧ ∀ x ∈ B, x ∉ crit F f' := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace F M
  have hBL' : B ⊆ L := hBL.trans interior_subset
  intro n
  induction n with
  | zero =>
    intro f hf _ hfin hn
    have hfB : (crit F f ∩ B).Finite := hfin.subset (inter_subset_inter_right _ hBL')
    have h0 : crit F f ∩ B = ∅ := (ncard_eq_zero hfB).1 (Nat.le_zero.1 hn)
    exact ⟨f, hf, fun x _ ↦ rfl, fun x hx hxc ↦ (h0 ▸ (⟨hxc, hx⟩ : x ∈ crit F f ∩ B) : x ∈ (∅ : Set M))⟩
  | succ n ih =>
    intro f hf hfA hfin hn
    have hfB : (crit F f ∩ B).Finite := hfin.subset (inter_subset_inter_right _ hBL')
    by_cases hne : (crit F f ∩ B).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨f, hf, fun x _ ↦ rfl, fun x hx hxc ↦
        (hne ▸ (⟨hxc, hx⟩ : x ∈ crit F f ∩ B) : x ∈ (∅ : Set M))⟩
    obtain ⟨p, ⟨⟨hpc, hpL⟩, hpB⟩, W, hWo, hWc, hpW, hWs, q, hqW, hqB⟩ :=
      exists_component_escape (C₀ := crit F f ∩ L) hA hB hBL hfin
        (fun x hx hxA ↦ hfA x hxA hx.1)
        (by obtain ⟨x, hx1, hx2⟩ := hne; exact ⟨x, ⟨hx1, hBL' hx2⟩, hx2⟩) hcomp
    obtain ⟨Φ, hΦ⟩ := exists_move (F := F) hWo hWc hqW hpW
    have hcr : ∀ z, z ∈ crit F (f ∘ Φ) ↔ Φ z ∈ crit F f := fun z ↦ hΦ.crit hf z
    have hin : ∀ z ∈ W, z ∈ crit F (f ∘ Φ) → z = q := by
      intro z hz hzc
      rw [hcr] at hzc
      have h1 := hΦ.maps z hz
      have h2 := hWs h1
      have h3 : Φ z = p := by
        by_contra hne'
        exact h2.2 ⟨⟨hzc, interior_subset h2.1.1⟩, hne'⟩
      exact (hΦ.pre z).1 h3
    have hout : ∀ z, z ∉ W → z ∈ crit F (f ∘ Φ) → z ∈ crit F f := by
      intro z hz hzc
      rw [hcr, hΦ.off z hz] at hzc
      exact hzc
    have hAW : ∀ x ∈ A, x ∉ W := fun x hx hxW ↦ (hWs hxW).1.2 hx
    obtain ⟨f', hf', hE, hc⟩ := ih (f ∘ Φ) (hf.comp hΦ.smooth)
      (fun x hx hxc ↦ hfA x hx (hout x (hAW x hx) hxc))
      ((hfin.insert q).subset (by
        rintro z ⟨hz1, hz2⟩
        by_cases hzW : z ∈ W
        · exact Or.inl (hin z hzW hz1)
        · exact Or.inr ⟨hout z hzW hz1, hz2⟩))
      (by
        have h1 : crit F (f ∘ Φ) ∩ B ⊆ (crit F f ∩ B) \ {p} := by
          rintro z ⟨hz1, hz2⟩
          by_cases hzW : z ∈ W
          · exact absurd hz2 (hin z hzW hz1 ▸ hqB)
          · exact ⟨⟨hout z hzW hz1, hz2⟩, fun h ↦ hzW (h ▸ hpW)⟩
        have h2 := ncard_le_ncard h1 (hfB.subset diff_subset)
        have h3 := ncard_diff_singleton_lt_of_mem (s := crit F f ∩ B) (a := p) ⟨hpc, hpB⟩ hfB
        omega)
    refine ⟨f', hf', fun x hx ↦ ?_, hc⟩
    rw [hE hx]
    simp only [Function.comp, hΦ.off x (hAW x hx)]

end Push

end OMA404715

end PartH2C

/-! Part H2D -/

section PartH2D

open scoped ContDiff Topology Manifold InnerProductSpace
open Set

namespace OMA404715

section Morse

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The gradient. -/
noncomputable def gr (g : F → ℝ) (y : F) : F := (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ g y)

/-- Nondegeneracy of a function at every point of a set. -/
def NDF (g : F → ℝ) (K : Set F) : Prop := ∀ y ∈ K, gr g y ≠ 0 ∨ (fderiv ℝ (gr g) y).det ≠ 0

variable {U : Set F} {g : F → ℝ} {b : F → F}

lemma gr_eq_zero {y : F} : gr g y = 0 ↔ fderiv ℝ g y = 0 := by
  unfold gr
  exact (InnerProductSpace.toDual ℝ F).symm.map_eq_zero_iff

lemma contDiffOn_gr (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (gr g) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
  exact ((InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.contDiff).comp_contDiffOn h1

/-- The adjoint derivative of the perturbing map. -/
noncomputable def adj (b : F → F) (y : F) : F →L[ℝ] F := ContinuousLinearMap.adjoint (fderiv ℝ b y)

lemma contDiffOn_adj (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ b U) : ContDiffOn ℝ ∞ (adj b) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ b) U := hb.fderiv_of_isOpen hU (by simp)
  let l : (F →L[ℝ] F) →ₗ[ℝ] (F →L[ℝ] F) :=
    { toFun := fun A ↦ ContinuousLinearMap.adjoint A
      map_add' := fun A B ↦ map_add _ A B
      map_smul' := fun r A ↦ by simp }
  exact (LinearMap.toContinuousLinearMap l).contDiff.comp_contDiffOn h1

lemma gr_perturb {y : F} (hg : DifferentiableAt ℝ g y) (hb : DifferentiableAt ℝ b y) (v : F) :
    gr (fun z ↦ g z - inner ℝ v (b z)) y = gr g y - adj b y v := by
  have h1 : HasFDerivAt (fun z ↦ inner ℝ v (b z)) ((innerSL ℝ v).comp (fderiv ℝ b y)) y :=
    (innerSL ℝ v).hasFDerivAt.comp y hb.hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ g z - inner ℝ v (b z))
      (fderiv ℝ g y - (innerSL ℝ v).comp (fderiv ℝ b y)) y := hg.hasFDerivAt.sub h1
  unfold gr
  rw [h2.fderiv, map_sub]
  congr 1

lemma hasFDerivAt_gr_perturb (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hb : ContDiffOn ℝ ∞ b U)
    {y : F} (hy : y ∈ U) (v : F) :
    HasFDerivAt (gr fun z ↦ g z - inner ℝ v (b z))
      (fderiv ℝ (gr g) y - (fderiv ℝ (adj b) y).flip v) y := by
  have h1 : HasFDerivAt (gr g) (fderiv ℝ (gr g) y) y :=
    (((contDiffOn_gr hU hg).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (adj b) (fderiv ℝ (adj b) y) y :=
    (((contDiffOn_adj hU hb).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun z ↦ adj b z v) ((fderiv ℝ (adj b) y).flip v) y := by
    have := h2.clm_apply (hasFDerivAt_const v y)
    refine this.congr_fderiv ?_
    ext w
    simp
  refine (h1.sub h3).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hy] with z hz
  exact gr_perturb ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((hb.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) v

/-- Nondegeneracy is preserved under small perturbations. -/
lemma NDF.eventually (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hb : ContDiffOn ℝ ∞ b U)
    {K : Set F} (hK : IsCompact K) (hKU : K ⊆ U) (h : NDF g K) :
    ∀ᶠ v in 𝓝 (0 : F), NDF (fun z ↦ g z - inner ℝ v (b z)) K := by
  let Θ : F × F → ℝ := fun z ↦ ‖gr g z.2 - adj b z.2 z.1‖ +
    |(fderiv ℝ (gr g) z.2 - (fderiv ℝ (adj b) z.2).flip z.1).det|
  have hΘ : ∀ y ∈ U, ∀ v, ContinuousAt Θ (v, y) := by
    intro y hy v
    have hs : ContinuousAt (Prod.snd : F × F → F) (v, y) := continuousAt_snd
    have hf : ContinuousAt (Prod.fst : F × F → F) (v, y) := continuousAt_fst
    have c1 : ContinuousAt (fun z : F × F ↦ gr g z.2) (v, y) :=
      ContinuousAt.comp (f := Prod.snd) (g := gr g)
        ((contDiffOn_gr hU hg).continuousOn.continuousAt (hU.mem_nhds hy)) hs
    have c2 : ContinuousAt (fun z : F × F ↦ adj b z.2) (v, y) :=
      ContinuousAt.comp (f := Prod.snd) (g := adj b)
        ((contDiffOn_adj hU hb).continuousOn.continuousAt (hU.mem_nhds hy)) hs
    have c3 : ContinuousAt (fun z : F × F ↦ fderiv ℝ (gr g) z.2) (v, y) :=
      ContinuousAt.comp (f := Prod.snd) (g := fderiv ℝ (gr g))
        (((contDiffOn_gr hU hg).continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
          (hU.mem_nhds hy)) hs
    have c4 : ContinuousAt (fun z : F × F ↦ (fderiv ℝ (adj b) z.2).flip) (v, y) := by
      have c5 : ContinuousAt (fun z : F × F ↦ fderiv ℝ (adj b) z.2) (v, y) :=
        ContinuousAt.comp (f := Prod.snd) (g := fderiv ℝ (adj b))
          (((contDiffOn_adj hU hb).continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
            (hU.mem_nhds hy)) hs
      exact (ContinuousLinearMap.flipₗᵢ ℝ F F F).continuous.continuousAt.comp c5
    refine (c1.sub (c2.clm_apply hf)).norm.add ?_
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp (c3.sub (c4.clm_apply hf))).abs
  have hpos : ∀ y ∈ K, 0 < Θ (0, y) := by
    intro y hy
    simp only [Θ, map_zero, sub_zero]
    rcases h y hy with h1 | h1
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.2 h1) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (abs_pos.2 h1)
  have hev : ∀ᶠ v in 𝓝 (0 : F), ∀ y ∈ K, 0 < Θ (v, y) := by
    refine hK.eventually_forall_of_forall_eventually fun y hy ↦ ?_
    exact (hΘ y (hKU hy) 0).eventually (lt_mem_nhds (hpos y hy))
  filter_upwards [hev] with v hv y hy
  have h1 := hv y hy
  have hyU := hKU hy
  rw [gr_perturb ((hg.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp))
    ((hb.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)) v,
    (hasFDerivAt_gr_perturb hU hg hb hyU v).fderiv]
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  simp only [Θ, hcon.1, hcon.2, norm_zero, abs_zero, add_zero, lt_irrefl] at h1

/-- A generic linear perturbation is nondegenerate. -/
lemma dense_NDF (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {K : Set F} (hKU : K ⊆ U)
    (hb : ∀ y ∈ K, b =ᶠ[𝓝 y] id) :
    Dense {v : F | NDF (fun z ↦ g z - inner ℝ v (b z)) K} := by
  borelize F
  let μ : MeasureTheory.Measure F := MeasureTheory.Measure.addHaar
  set S := {y ∈ K | (fderiv ℝ (gr g) y).det = 0} with hS
  have hnull : μ (gr g '' S) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun y ↦ fderiv ℝ (gr g) y) (fun y hy ↦ ?_) (fun y hy ↦ hy.2)
    exact ((((contDiffOn_gr hU hg).contDiffAt (hU.mem_nhds (hKU hy.1))).differentiableAt
      (by simp)).hasFDerivAt).hasFDerivWithinAt
  have hae : ∀ᵐ v ∂μ, v ∉ gr g '' S := MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hnull
  refine (MeasureTheory.Measure.dense_of_ae hae).mono fun v hv y hy ↦ ?_
  have hyU := hKU hy
  have hloc : (fun z ↦ g z - inner ℝ v (b z)) =ᶠ[𝓝 y] fun z ↦ g z - inner ℝ v (id z) := by
    filter_upwards [hb y hy] with z hz
    rw [hz]
  have hgr : gr (fun z ↦ g z - inner ℝ v (b z)) =ᶠ[𝓝 y] fun z ↦ gr g z - v := by
    filter_upwards [hloc.eventuallyEq_nhds, hU.mem_nhds hyU] with z hz hzU
    have h1 : gr (fun z ↦ g z - inner ℝ v (b z)) z = gr (fun z ↦ g z - inner ℝ v (id z)) z := by
      unfold gr
      rw [hz.fderiv_eq]
    rw [h1, gr_perturb ((hg.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp))
      differentiableAt_id v]
    congr 1
    simp only [adj, fderiv_id]
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hgr.self_of_nhds, hgr.fderiv_eq, fderiv_sub_const]
  by_cases hdet : (fderiv ℝ (gr g) y).det = 0
  · left
    intro h0
    exact hv ⟨y, ⟨hy, hdet⟩, sub_eq_zero.1 h0⟩
  · exact Or.inr hdet

/-- Nondegenerate zeros of the gradient are isolated. -/
lemma isolated_gr (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {y : F} (hy : y ∈ U)
    (h : gr g y ≠ 0 ∨ (fderiv ℝ (gr g) y).det ≠ 0) :
    ∀ᶠ z in 𝓝 y, gr g z = 0 → z = y := by
  have hd : HasFDerivAt (gr g) (fderiv ℝ (gr g) y) y :=
    (((contDiffOn_gr hU hg).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  by_cases h0 : gr g y = 0
  · have hdet := h.resolve_left (not_not.2 h0)
    let e := (fderiv ℝ (gr g) y).toContinuousLinearEquivOfDetNeZero hdet
    have h1 := hd.eventually_ne (c := (0 : F))
      ⟨_, e.antilipschitz⟩
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with z hz hz0
    by_contra hne
    exact hz hne hz0
  · have h1 := hd.continuousAt.eventually_ne h0
    filter_upwards [h1] with z hz hz0
    exact absurd hz0 hz

end Morse

end OMA404715

end PartH2D

/-! Part H2E -/

section PartH2E

open scoped ContDiff Topology Manifold InnerProductSpace
open Set

namespace OMA404715

section PerturbM

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

omit [FiniteDimensional ℝ F] in
lemma contDiffOn_symm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a : M → G}
    (ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ a) (p : M) :
    ContDiffOn ℝ ∞ (fun y ↦ a ((chartAt F p).symm y)) (chartAt F p).target :=
  (ha.comp_contMDiffOn (contMDiffOn_chart_symm (x := p))).contDiffOn

lemma mem_crit_iff {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ h) (p : M) {z : M}
    (hz : z ∈ (chartAt F p).source) :
    z ∈ crit F h ↔ gr (fun y ↦ h ((chartAt F p).symm y)) (chartAt F p z) = 0 := by
  have : IsManifold 𝓘(ℝ, F) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hy : chartAt F p z ∈ (chartAt F p).target := (chartAt F p).map_source hz
  have hzi : (chartAt F p).symm (chartAt F p z) = z := (chartAt F p).left_inv hz
  have h1 := mfderiv_comp (chartAt F p z)
    (hh.mdifferentiableAt (x := (chartAt F p).symm (chartAt F p z)) (by simp))
    ((mdifferentiable_chart (I := 𝓘(ℝ, F)) p).mdifferentiableAt_symm hy)
  rw [mfderiv_eq_fderiv] at h1
  have hs := (mdifferentiable_chart (I := 𝓘(ℝ, F)) p).symm.mfderiv_surjective
    (x := chartAt F p z) hy
  have hz' : z ∈ crit F h ↔ (chartAt F p).symm (chartAt F p z) ∈ crit F h := by rw [hzi]
  rw [gr_eq_zero, hz']
  constructor
  · intro h0
    have h0' : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) h ((chartAt F p).symm (chartAt F p z)) = 0 := h0
    refine h1.trans ?_
    rw [h0']
    ext v
    rfl
  · intro h0
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) h ((chartAt F p).symm (chartAt F p z)) = 0
    ext v
    obtain ⟨u, hu⟩ := hs v
    have h2 := congrArg (fun l : F →L[ℝ] ℝ ↦ l u) (h1.symm.trans h0)
    refine Eq.trans ?_ h2
    exact congrArg (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) h ((chartAt F p).symm (chartAt F p z)) :
      F →L[ℝ] ℝ) hu.symm

lemma isClosed_crit {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ h) :
    IsClosed (crit F h) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hxs : x ∈ (chartAt F x).source := mem_chart_source F x
  have h1 : gr (fun y ↦ h ((chartAt F x).symm y)) (chartAt F x x) ≠ 0 := fun h0 ↦
    hx ((mem_crit_iff hh x hxs).2 h0)
  have h2 : ContinuousAt (gr fun y ↦ h ((chartAt F x).symm y)) (chartAt F x x) :=
    (contDiffOn_gr (chartAt F x).open_target (contDiffOn_symm_comp hh x)).continuousOn.continuousAt
      ((chartAt F x).open_target.mem_nhds ((chartAt F x).map_source hxs))
  filter_upwards [((chartAt F x).continuousAt hxs).eventually (h2.eventually_ne h1),
    (chartAt F x).open_source.mem_nhds hxs] with z hz hzs hzc
  exact hz ((mem_crit_iff hh x hzs).1 hzc)

variable [T2Space M]

lemma exists_local_data {A : Set M} (hA : IsClosed A) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f) (hfA : ∀ x ∈ A, x ∉ crit F f) (x : M) :
    ∃ (K : Set M) (b : M → F), IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ (chartAt F x).source ∧
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ b ∧ (x ∉ crit F f → ∀ y ∈ K, y ∉ crit F f) ∧
      (x ∈ crit F f → (∀ y ∈ K, b =ᶠ[𝓝 y] chartAt F x) ∧ ∀ a ∈ A, b =ᶠ[𝓝 a] fun _ ↦ 0) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  have hxs : x ∈ (chartAt F x).source := mem_chart_source F x
  by_cases hx : x ∈ crit F f
  · have hxA : x ∉ A := fun h ↦ hfA x h hx
    obtain ⟨bf, -, hbf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, F)) x).mem_iff.1
      (hA.isOpen_compl.mem_nhds hxA)
    obtain ⟨V, hV1, hVo, hxV⟩ := mem_nhds_iff.1 bf.eventuallyEq_one
    obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset
      (hVo.inter (chartAt F x).open_source) ⟨hxV, hxs⟩
    refine ⟨K, fun y ↦ bf y • chartAt F x y, hK, mem_interior_iff_mem_nhds.1 hxK,
      hKV.trans inter_subset_right, bf.contMDiff_smul contMDiffOn_chart,
      fun h ↦ absurd hx h, fun _ ↦ ⟨fun y hy ↦ ?_, fun a ha ↦ ?_⟩⟩
    · filter_upwards [hVo.mem_nhds (hKV hy).1] with z hz
      have h1 : bf z = 1 := hV1 hz
      simp only [h1, one_smul]
    · have h1 : a ∉ tsupport bf := fun h ↦ hbf h ha
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h1] with z hz
      have h2 : bf z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp only [h2, zero_smul]
  · obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset
      ((isClosed_crit hf).isOpen_compl.inter (chartAt F x).open_source) ⟨hx, hxs⟩
    exact ⟨K, fun _ ↦ 0, hK, mem_interior_iff_mem_nhds.1 hxK, hKV.trans inter_subset_right,
      contMDiff_const, fun _ y hy ↦ (hKV hy).1, fun h ↦ absurd h hx⟩

lemma perturb {A L : Set M} (hA : IsClosed A) (hL : IsCompact L) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f) (hfA : ∀ x ∈ A, x ∉ crit F f) :
    ∃ f' : M → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f' ∧ EqOn f' f A ∧ (∀ x ∈ A, x ∉ crit F f') ∧
      (crit F f' ∩ L).Finite := by
  classical
  choose K b hK hKn hKs hb hK1 hK2 using exists_local_data (F := F) hA hf hfA
  obtain ⟨T, -, hLT⟩ := hL.elim_nhds_subcover K (fun x _ ↦ hKn x)
  let ND : (M → ℝ) → M → Prop := fun h x ↦
    NDF (fun y ↦ h ((chartAt F x).symm y)) (chartAt F x '' K x)
  have hKc : ∀ x, IsCompact (chartAt F x '' K x) := fun x ↦
    (hK x).image_of_continuousOn ((chartAt F x).continuousOn.mono (hKs x))
  have hKt : ∀ x, chartAt F x '' K x ⊆ (chartAt F x).target := by
    rintro x _ ⟨y, hy, rfl⟩
    exact (chartAt F x).map_source (hKs x hy)
  have hind : ∀ s : Finset M, (∀ x ∈ s, x ∈ crit F f) → ∃ h : M → ℝ,
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ a ∈ A, h =ᶠ[𝓝 a] f) ∧
      ∀ x, (x ∈ T ∧ x ∉ crit F f) ∨ x ∈ s → ND h x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f, hf, fun a _ ↦ Filter.EventuallyEq.rfl, fun x hx ↦ ?_⟩
      rcases hx with ⟨-, hx⟩ | hx
      · rintro _ ⟨y, hy, rfl⟩
        exact Or.inl fun h0 ↦ hK1 x hx y hy ((mem_crit_iff hf x (hKs x hy)).2 h0)
      · exact absurd hx (Finset.notMem_empty x)
    | insert z s _ ih =>
      intro hs
      obtain ⟨h, hh, hhA, hhN⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
      have hzc := hs z (Finset.mem_insert_self z s)
      have hev : ∀ᶠ v in 𝓝 (0 : F), ∀ x ∈ T ∪ s, ((x ∈ T ∧ x ∉ crit F f) ∨ x ∈ s) →
          ND (fun y ↦ h y - inner ℝ v (b z y)) x := by
        rw [Filter.eventually_all_finset]
        intro x _
        by_cases hx : (x ∈ T ∧ x ∉ crit F f) ∨ x ∈ s
        · have h1 := NDF.eventually (chartAt F x).open_target (contDiffOn_symm_comp hh x)
            (contDiffOn_symm_comp (hb z) x) (hKc x) (hKt x) (hhN x hx)
          filter_upwards [h1] with v hv _
          exact hv
        · exact Filter.Eventually.of_forall fun v h' ↦ absurd h' hx
      have hdense := dense_NDF (b := fun y ↦ b z ((chartAt F z).symm y))
        (chartAt F z).open_target (contDiffOn_symm_comp hh z) (hKt z) (by
          rintro _ ⟨y, hy, rfl⟩
          have hys := hKs z hy
          have hyt := (chartAt F z).map_source hys
          have h1 : ContinuousAt (chartAt F z).symm (chartAt F z y) :=
            (chartAt F z).continuousAt_symm hyt
          have h2 := (hK2 z hzc).1 y hy
          rw [← (chartAt F z).left_inv hys] at h2
          filter_upwards [h1.eventually h2, (chartAt F z).open_target.mem_nhds hyt] with w hw hwt
          rw [hw, (chartAt F z).right_inv hwt]
          rfl)
      obtain ⟨v, hv1, hv2⟩ := hdense.inter_nhds_nonempty hev
      refine ⟨fun y ↦ h y - inner ℝ v (b z y), ?_, fun a ha ↦ ?_, fun x hx ↦ ?_⟩
      · exact hh.sub ((innerSL ℝ v).contDiff.comp_contMDiff (hb z))
      · filter_upwards [hhA a ha, (hK2 z hzc).2 a ha] with y hy1 hy2
        rw [hy1, hy2, inner_zero_right, sub_zero]
      · by_cases hxz : x = z
        · rw [hxz]; exact hv1
        · have hx' : (x ∈ T ∧ x ∉ crit F f) ∨ x ∈ s :=
            hx.imp_right fun h' ↦ (Finset.mem_insert.1 h').resolve_left hxz
          exact hv2 x (Finset.mem_union.2 (hx'.imp_left fun h' ↦ h'.1)) hx'
  obtain ⟨h, hh, hhA, hhN⟩ := hind (T.filter fun x ↦ x ∈ crit F f)
    fun x hx ↦ (Finset.mem_filter.1 hx).2
  have hNT : ∀ x ∈ T, ND h x := fun x hx ↦ hhN x (by
    by_cases hc : x ∈ crit F f
    · exact Or.inr (Finset.mem_filter.2 ⟨hx, hc⟩)
    · exact Or.inl ⟨hx, hc⟩)
  refine ⟨h, hh, fun a ha ↦ (hhA a ha).self_of_nhds, fun a ha hac ↦ hfA a ha ?_, ?_⟩
  · exact ((hhA a ha).mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, ℝ))).symm.trans hac
  · refine hL.induction_on (p := fun s ↦ (crit F h ∩ s).Finite) (by simp)
      (fun s t hst ht ↦ ht.subset (inter_subset_inter_right _ hst))
      (fun s t hs ht ↦ by rw [inter_union_distrib_left]; exact hs.union ht) fun y hy ↦ ?_
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 (hLT hy)
    have hys := hKs x hyx
    have hyt := (chartAt F x).map_source hys
    have h1 := isolated_gr (chartAt F x).open_target (contDiffOn_symm_comp hh x) hyt
      (hNT x hxT _ ⟨y, hyx, rfl⟩)
    have h2 := ((chartAt F x).continuousAt hys).eventually h1
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem h2
      ((chartAt F x).open_source.mem_nhds hys)), (finite_singleton y).subset ?_⟩
    rintro z ⟨hzc, hz1, hzs⟩
    exact (chartAt F x).injOn hzs hys (hz1 ((mem_crit_iff hh x hzs).1 hzc))

/-- A noncompact connected manifold has a smooth function without critical points. -/
theorem exists_noncritical [ConnectedSpace M] [NoncompactSpace M] [SigmaCompactSpace M] :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f x ≠ 0 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace F M
  obtain ⟨K, hK0, hKc, hKi, hKx, hKu⟩ := exists_exhaustion (X := M)
  let P : ℕ → (M → ℝ) → Prop := fun n f ↦ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x ∈ K n, x ∉ crit F f
  have hstep : ∀ (n : ℕ) (f : {f : M → ℝ // P n f}), ∃ f' : {f : M → ℝ // P (n + 1) f},
      EqOn (f' : M → ℝ) (f : M → ℝ) (K n) := by
    rintro n ⟨f, hf, hfn⟩
    obtain ⟨L, hL, hKL⟩ := exists_compact_superset (hKc (n + 1))
    obtain ⟨f₁, hf₁, hE₁, hc₁, hfin⟩ := perturb (hKc n).isClosed hL hf hfn
    obtain ⟨f₂, hf₂, hE₂, hc₂⟩ := push_off (F := F) (hKc n).isClosed (hKc (n + 1)).isClosed hKL
      (fun x hx ↦ hKu n x hx _ (hKc (n + 1))) _ f₁ hf₁ hc₁ hfin le_rfl
    exact ⟨⟨f₂, hf₂, hc₂⟩, fun x hx ↦ (hE₂ hx).trans (hE₁ hx)⟩
  choose st hst using hstep
  let G : (n : ℕ) → {f : M → ℝ // P n f} := fun n ↦
    Nat.rec (motive := fun n ↦ {f : M → ℝ // P n f})
      ⟨fun _ ↦ 0, contMDiff_const, fun x hx ↦ absurd (hK0 ▸ hx : x ∈ (∅ : Set M)) (notMem_empty x)⟩
      st n
  have hG : ∀ n, EqOn (G (n + 1) : M → ℝ) (G n : M → ℝ) (K n) := fun n ↦ hst n (G n)
  have hKm : ∀ n, K n ⊆ K (n + 1) := fun n ↦ (hKi n).trans interior_subset
  have hGm : ∀ n m, n ≤ m → EqOn (G m : M → ℝ) (G n : M → ℝ) (K n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun x _ ↦ rfl
    | succ m hm ih =>
      intro x hx
      exact (hG m (monotone_nat_of_le_succ hKm hm hx)).trans (ih hx)
  have hGe : ∀ n m x, x ∈ K n → x ∈ K m → (G n : M → ℝ) x = (G m : M → ℝ) x := by
    intro n m x hn hm
    rcases le_total n m with h | h
    · exact (hGm n m h hn).symm
    · exact hGm m n h hm
  choose N hN using hKx
  have hloc : ∀ x, (fun y ↦ (G (N y) : M → ℝ) y) =ᶠ[𝓝 x] (G (N x) : M → ℝ) := by
    intro x
    filter_upwards [isOpen_interior.mem_nhds (hN x)] with y hy
    exact hGe _ _ y (interior_subset (hN y)) (interior_subset hy)
  refine ⟨fun y ↦ (G (N y) : M → ℝ) y, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ((G (N x)).2.1 x).congr_of_eventuallyEq (hloc x)
  · rw [(hloc x).mfderiv_eq]
    exact (G (N x)).2.2 x (interior_subset (hN x))

end PerturbM

end OMA404715

end PartH2E

theorem OMA.solution : OMA.R_mo_404715_R1.H2 := by
  intro n M _ _ _ _ _ _ _
  have : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
  exact OMA404715.exists_noncritical
