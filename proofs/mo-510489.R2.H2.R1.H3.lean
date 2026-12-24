import OMAReductions.R_mo_510489_R2_H2_R1

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UniformSpace.HeineCantor

-- Credit: @yizhizhangxiu. Compactness lemmas adapted from PR #226957.
-- Uses the given sequences directly, with no Jordan enclosure hypothesis.

section BundlePart001





/-!
# Crosscut geometry and transfer

These lemmas use the registered definitions. The final transfer lemma isolates
the geometric inputs needed for the reduction to domains with no half-plane.
-/

open Set
open scoped BigOperators NNReal

namespace Mo510489

open OMA.S_mo_510489

private theorem sum_partition_sub (n : ℕ) (t : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (t i.succ - t i.castSucc)) = t (Fin.last n) - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (fun i => t i.succ)
    simp only [Fin.succ_last] at ht
    simp only [Fin.castSucc_zero, Fin.castSucc_succ]
    rw [ht]
    ring

/-- The registered polygonal-partition length bound follows from an interval Lipschitz bound. -/
theorem length_le_of_lipschitz {γ : Curve} {K : ℝ≥0}
    (h : LipschitzOnWith K γ interval) : LengthLE γ K := by
  intro n t hmono ht0 ht1
  have hmem (i : Fin (n + 1)) : t i ∈ interval := by
    exact ⟨ht0 ▸ hmono.monotone (Fin.zero_le i),
      ht1 ▸ hmono.monotone (Fin.le_last i)⟩
  calc
    (∑ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ))) ≤
        ∑ i : Fin n, (K : ℝ) * (t i.succ - t i.castSucc) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hmono (Fin.castSucc_lt_succ (i := i))
      simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.le), neg_sub] using
        h.dist_le_mul _ (hmem i.castSucc) _ (hmem i.succ)
    _ = K := by rw [← Finset.mul_sum, sum_partition_sub, ht0, ht1]; ring

/-- Lipschitz maps multiply the registered upper length bound. -/
theorem length_le_comp {f : Plane → Plane} {K : ℝ≥0} (hf : LipschitzWith K f)
    {γ : Curve} {b : ℝ} (hγ : LengthLE γ b) :
    LengthLE (f ∘ γ) ((K : ℝ) * b) := by
  intro n t hmono ht0 ht1
  calc
    (∑ i : Fin n, dist ((f ∘ γ) (t i.castSucc)) ((f ∘ γ) (t i.succ))) ≤
        ∑ i : Fin n, (K : ℝ) * dist (γ (t i.castSucc)) (γ (t i.succ)) :=
      Finset.sum_le_sum fun i _ => hf.dist_le_mul _ _
    _ ≤ (K : ℝ) * b := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hγ n t hmono ht0 ht1) K.2

theorem isPath_map {f : Plane → Plane} (hf : Continuous f)
    {U : Set Plane} {x y : Plane} {γ : Curve} (h : IsPath U x y γ) :
    IsPath (f '' U) (f x) (f y) (f ∘ γ) :=
  ⟨hf.comp_continuousOn h.1, fun _ ht => ⟨γ _, h.2.1 ht, rfl⟩,
    congrArg f h.2.2.1, congrArg f h.2.2.2⟩

theorem crosscut_map (e : Plane ≃ₜ Plane)
    {U : Set Plane} {γ : Curve} (h : IsCrosscut U γ) :
    IsCrosscut (e '' U) (e ∘ γ) := by
  refine ⟨e.continuous.comp_continuousOn h.1, ?_, ?_, ?_, ?_⟩
  · exact fun _ hx _ hy eq => h.2.1 hx hy (e.injective eq)
  · rw [← e.image_frontier]
    exact ⟨γ 0, h.2.2.1, rfl⟩
  · rw [← e.image_frontier]
    exact ⟨γ 1, h.2.2.2.1, rfl⟩
  · exact fun _ ht => ⟨γ _, h.2.2.2.2 ht, rfl⟩

/-- Homeomorphisms preserve the based-loop definition used by this problem. -/
theorem simplyConnected_image (e : Plane ≃ₜ Plane) {U : Set Plane}
    (hU : OMA.S_mo_510489.IsSimplyConnected U) : OMA.S_mo_510489.IsSimplyConnected (e '' U) := by
  refine ⟨hU.1.image e, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨γ, hγ⟩ := hU.2.1 x hx y hy
    exact ⟨e ∘ γ, isPath_map e.continuous hγ⟩
  · rintro _ ⟨x, hx, rfl⟩ γ hγ
    have hback : IsPath U x x (e.symm ∘ γ) := by
      simpa [Set.image_image, Function.comp_def] using isPath_map e.symm.continuous hγ
    obtain ⟨H, hH, hHU, hh, hv⟩ := hU.2.2 x hx (e.symm ∘ γ) hback
    refine ⟨e ∘ H, e.continuous.comp_continuousOn hH,
      fun _ ht => ⟨H _, hHU ht, rfl⟩, ?_, ?_⟩
    · intro s hs
      obtain ⟨h0, h1⟩ := hh s hs
      exact ⟨by simp [h0], congrArg e h1⟩
    · intro t ht
      obtain ⟨h0, h1⟩ := hv t ht
      exact ⟨congrArg e h0, congrArg e h1⟩

/-- A common Lipschitz constant for a homeomorphism and its inverse squares
the quasiconvexity constant when the paths are transported. -/
theorem componentsQuasiconvex_image (e : Plane ≃ₜ Plane) {K : ℝ≥0}
    (hK : 0 < K) (he : LipschitzWith K e) (hi : LipschitzWith K e.symm)
    {U : Set Plane} {C : ℝ} (hC : 0 ≤ C) (hU : ComponentsQuasiconvex U C) :
    ComponentsQuasiconvex (e '' U) ((K : ℝ) ^ 2 * C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨γ, hγ⟩ ε hε
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hback : ∃ δ : Curve, IsPath U x y δ :=
    ⟨e.symm ∘ γ, by
      simpa [Set.image_image, Function.comp_def] using isPath_map e.symm.continuous hγ⟩
  obtain ⟨δ, hδ, hlen⟩ := hU x hx y hy hback (ε / K) (div_pos hε hKreal)
  refine ⟨e ∘ δ, isPath_map e.continuous hδ, ?_⟩
  have hb := length_le_comp he hlen
  have hdist := mul_le_mul_of_nonneg_left (hi.dist_le_mul (e x) (e y)) (mul_nonneg K.2 hC)
  simp only [e.symm_apply_apply] at hdist
  have hcancel : (K : ℝ) * (ε / K) = ε := by field_simp
  intro n t hmono ht0 ht1
  refine (hb n t hmono ht0 ht1).trans ?_
  rw [mul_add, hcancel]
  calc
    (K : ℝ) * (C * dist x y) + ε ≤ (K : ℝ) * C * ((K : ℝ) * dist (e x) (e y)) + ε := by
      rw [← mul_assoc]
      exact add_le_add_left hdist ε
    _ = _ := by ring

/-- The remainder of an image decomposition is the image of the original remainder. -/
theorem remainder_image (e : Plane ≃ₜ Plane) (U : Set Plane) (cuts : Set Curve) :
    remainder (e '' U) ((fun γ : Curve => e ∘ γ) '' cuts) = e '' remainder U cuts := by
  have hUnion :
      (⋃ δ ∈ (fun γ : Curve => e ∘ γ) '' cuts, δ '' Ioo (0 : ℝ) 1) =
        e '' (⋃ γ ∈ cuts, γ '' Ioo (0 : ℝ) 1) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨δ, ⟨γ, hγ, rfl⟩, t, ht, rfl⟩
      exact ⟨γ t, ⟨γ, hγ, t, ht, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨γ, hγ, t, ht, rfl⟩, rfl⟩
      exact ⟨e ∘ γ, ⟨γ, hγ, rfl⟩, t, ht, rfl⟩
  unfold remainder
  rw [hUnion, Set.image_sdiff e.injective]

/-- A decomposition of one domain with a specified quasiconvexity constant. -/
def Decomposes (U : Set Plane) (C : ℝ) : Prop :=
  ∃ cuts : Set Curve,
    cuts.Countable ∧ (∀ γ ∈ cuts, IsCrosscut U γ) ∧
    (∀ γ ∈ cuts, ∀ δ ∈ cuts, γ ≠ δ → Disjoint (γ '' Ioo 0 1) (δ '' Ioo 0 1)) ∧
    IsOpen (remainder U cuts) ∧ ComponentsQuasiconvex (remainder U cuts) C

theorem decomposes_image (e : Plane ≃ₜ Plane) {K : ℝ≥0}
    (hK : 0 < K) (he : LipschitzWith K e) (hi : LipschitzWith K e.symm)
    {U : Set Plane} {C : ℝ} (hC : 0 ≤ C) (hU : Decomposes U C) :
    Decomposes (e '' U) ((K : ℝ) ^ 2 * C) := by
  obtain ⟨cuts, hcount, hcut, hdisj, hopen, hquasi⟩ := hU
  refine ⟨(fun γ : Curve => e ∘ γ) '' cuts, hcount.image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact crosscut_map e (hcut γ hγ)
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨δ, hδ, rfl⟩ hne
    have hγδ : γ ≠ δ := fun h => hne (congrArg (fun g : Curve => e ∘ g) h)
    simpa only [Set.image_comp] using disjoint_image_of_injective e.injective (hdisj γ hγ δ hδ hγδ)
  · rw [remainder_image]
    exact e.isOpenMap _ hopen
  · rw [remainder_image]
    exact componentsQuasiconvex_image e hK he hi hC hquasi

/-- Convex open domains need no cuts. -/
theorem decomposes_convex {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U) :
    Decomposes U 1 := by
  refine ⟨∅, countable_empty, by simp, by simp, ?_, ?_⟩
  · simpa [remainder] using ho
  · have hr : remainder U ∅ = U := by simp [remainder]
    rw [hr]
    intro x hx y hy _ ε hε
    let γ : Curve := fun t => x + t • (y - x)
    refine ⟨γ, ⟨(continuous_const.add (continuous_id.smul continuous_const)).continuousOn,
      ?_, by simp [γ], by simp [γ]⟩, ?_⟩
    · intro t ht
      have h := hc hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
      convert h using 1
      dsimp [γ]
      module
    · let K : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
      have hγ : LipschitzOnWith K γ interval := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro s _ t _
        have h : γ s - γ t = (s - t) • (y - x) := by
          dsimp [γ]
          module
        rw [dist_eq_norm, h, norm_smul, ← dist_eq_norm y x, dist_comm y x, Real.dist_eq]
        change |s - t| * dist x y ≤ dist x y * |s - t|
        exact le_of_eq (mul_comm _ _)
      have hb := length_le_of_lipschitz hγ
      intro n t ht h0 h1
      exact (hb n t ht h0 h1).trans (by change dist x y ≤ 1 * dist x y + ε; linarith)

/-- The exact registered goal follows from the bounded-geometry result and a
bi-Lipschitz normalization into its domain of applicability. -/
theorem crosscutDecomposition_of_normalization
    (Good : Set Plane → Prop) (A : ℝ) (hA : 1 ≤ A)
    (restricted : ∀ V : Set Plane, IsOpen V → OMA.S_mo_510489.IsSimplyConnected V → Good V → Decomposes V A)
    (normalize : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      U ≠ univ → ∃ e : Plane ≃ₜ Plane,
        LipschitzWith 2 e ∧ LipschitzWith 2 e.symm ∧ Good (e '' U)) :
    CrosscutDecomposition := by
  refine ⟨4 * A, by linarith, ?_⟩
  intro U ho hs
  change Decomposes U (4 * A)
  by_cases hU : U = univ
  · subst U
    obtain ⟨cuts, hcount, hcut, hdisj, hopen, hq⟩ := decomposes_convex isOpen_univ convex_univ
    refine ⟨cuts, hcount, hcut, hdisj, hopen, ?_⟩
    intro x hx y hy hpath ε hε
    obtain ⟨γ, hγ, hl⟩ := hq x hx y hy hpath ε hε
    refine ⟨γ, hγ, ?_⟩
    intro n t ht h0 h1
    have hc : (1 : ℝ) ≤ 4 * A := by linarith
    exact (hl n t ht h0 h1).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hc dist_nonneg) ε)
  · obtain ⟨e, he, hi, hg⟩ := normalize U ho hs hU
    have h := restricted (e '' U) (e.isOpenMap _ ho) (simplyConnected_image e hs) hg
    have result := decomposes_image e.symm (K := 2) (by norm_num) hi
      (by simpa using he) (by linarith : 0 ≤ A) h
    simpa [Set.image_image, Function.comp_def, show (2 : ℝ) ^ 2 = 4 by norm_num] using result

end Mo510489
end BundlePart001


/- Source module: Mo510489.Twist -/
section BundlePart002




/-!
# The metric estimate for the logarithmic radial twist

This treats an arbitrary 1-Lipschitz angle function. The choice of angles
sending a given unbounded complement into the desired configuration is separate.
-/

namespace Mo510489

noncomputable section

open OMA.S_mo_510489

/-- Multiplying by a unit complex number rotates each circle independently.
Mathlib defines `Real.log 0 = 0`; the factor `z` makes the twist fix zero. -/
def radialTwist (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (Complex.I * (φ (Real.log ‖z‖) : ℂ))

@[simp] theorem norm_radialTwist (φ : ℝ → ℝ) (z : ℂ) : ‖radialTwist φ z‖ = ‖z‖ := by
  simp [radialTwist, Complex.norm_exp_I_mul_ofReal]

private theorem phase_dist_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have he : Complex.exp (Complex.I * (a : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [he, ← mul_sub_one, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

private theorem radialTwist_bound_of_norm_le (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ)
    (z w : ℂ) (hle : ‖w‖ ≤ ‖z‖) :
    ‖radialTwist φ z - radialTwist φ w‖ ≤ 2 * ‖z - w‖ := by
  by_cases hw : w = 0
  · subst w
    simpa [radialTwist, norm_mul, Complex.norm_exp_I_mul_ofReal] using
      (show ‖z‖ ≤ 2 * ‖z‖ by linarith [norm_nonneg z])
  let a := φ (Real.log ‖z‖)
  let b := φ (Real.log ‖w‖)
  let u := Complex.exp (Complex.I * (a : ℂ))
  let v := Complex.exp (Complex.I * (b : ℂ))
  have hu : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal a
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hzpos : 0 < ‖z‖ := hwpos.trans_le hle
  have hlog : Real.log ‖w‖ ≤ Real.log ‖z‖ := Real.log_le_log hwpos hle
  have hangle : |a - b| ≤ Real.log ‖z‖ - Real.log ‖w‖ := by
    have hd := hφ.dist_le_mul (Real.log ‖z‖) (Real.log ‖w‖)
    simpa [a, b, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlog)] using hd
  have hratio : ‖w‖ * (Real.log ‖z‖ - Real.log ‖w‖) ≤ ‖z‖ - ‖w‖ := by
    rw [← Real.log_div hzpos.ne' hwpos.ne']
    calc
      _ ≤ ‖w‖ * (‖z‖ / ‖w‖ - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hzpos hwpos)) hwpos.le
      _ = ‖z‖ - ‖w‖ := by field_simp
  calc
    ‖radialTwist φ z - radialTwist φ w‖ = ‖(z - w) * u + w * (u - v)‖ := by
      change ‖z * u - w * v‖ = _
      congr 1
      ring
    _ ≤ ‖(z - w) * u‖ + ‖w * (u - v)‖ := norm_add_le _ _
    _ = ‖z - w‖ + ‖w‖ * ‖u - v‖ := by rw [norm_mul, norm_mul, hu, mul_one]
    _ ≤ ‖z - w‖ + ‖w‖ * (Real.log ‖z‖ - Real.log ‖w‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left ((phase_dist_le a b).trans hangle) hwpos.le) _
    _ ≤ ‖z - w‖ + (‖z‖ - ‖w‖) := add_le_add_right hratio _
    _ ≤ 2 * ‖z - w‖ := by linarith [norm_sub_norm_le z w]

/-- The forward radial twist has Lipschitz constant at most 2. -/
theorem lipschitz_radialTwist {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) :
    LipschitzWith 2 (radialTwist φ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  rcases le_total ‖w‖ ‖z‖ with h | h
  · exact radialTwist_bound_of_norm_le φ hφ z w h
  · simpa only [norm_sub_rev] using radialTwist_bound_of_norm_le φ hφ w z h

private theorem radialTwist_neg_radialTwist (φ : ℝ → ℝ) (z : ℂ) :
    radialTwist (-φ) (radialTwist φ z) = z := by
  rw [radialTwist, norm_radialTwist]
  rw [show (-φ) (Real.log ‖z‖) = -(φ (Real.log ‖z‖)) from rfl]
  rw [radialTwist]
  rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, mul_neg, add_neg_cancel,
    Complex.exp_zero, mul_one]

/-- The twist and its inverse form a homeomorphism of the complex plane. -/
def radialTwistHomeomorph (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) : ℂ ≃ₜ ℂ where
  toFun := radialTwist φ
  invFun := radialTwist (-φ)
  left_inv := radialTwist_neg_radialTwist φ
  right_inv z := by simpa using radialTwist_neg_radialTwist (-φ) z
  continuous_toFun := (lipschitz_radialTwist hφ).continuous
  continuous_invFun := (lipschitz_radialTwist hφ.neg).continuous

/-- Transfer the metric bound to the exact `Plane` used by the statement. -/
theorem exists_plane_radialTwist (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) :
    ∃ e : Plane ≃ₜ Plane, LipschitzWith 2 e ∧ LipschitzWith 2 e.symm ∧
      ∀ z, Complex.orthonormalBasisOneI.repr.symm (e z) =
        radialTwist φ (Complex.orthonormalBasisOneI.repr.symm z) := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  let twist := radialTwistHomeomorph φ hφ
  refine ⟨i.toHomeomorph.trans (twist.trans i.symm.toHomeomorph), ?_, ?_, ?_⟩
  · change LipschitzWith 2 (fun z : Plane => i.symm (radialTwist φ (i z)))
    simpa only [one_mul, mul_one, Function.comp_def] using
      i.symm.isometry.lipschitz.comp ((lipschitz_radialTwist hφ).comp i.isometry.lipschitz)
  · change LipschitzWith 2 (fun z : Plane => i.symm (radialTwist (-φ) (i z)))
    simpa only [one_mul, mul_one, Function.comp_def] using
      i.symm.isometry.lipschitz.comp ((lipschitz_radialTwist hφ.neg).comp i.isometry.lipschitz)
  · intro z
    change i (i.symm (radialTwist φ (i z))) = _
    exact i.apply_symm_apply _

end

end Mo510489
end BundlePart002


/- Source module: Mo510489.Normalization -/
section BundlePart003




/-!
# Normalizing domains with unbounded complement

Use sparse logarithmic radii so the principal arguments already form
1-Lipschitz data. Mathlib's real-valued Lipschitz extension fills the gaps.
-/

namespace Mo510489

open Set
open scoped InnerProductSpace ComplexConjugate
open OMA.S_mo_510489

private theorem exists_separated_log_radii {E : Set ℂ} (hE : ¬ Bornology.IsBounded E) :
    ∃ z : ℕ → ℂ, (∀ n, z n ∈ E) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ ‖z n‖) ∧
      ∀ n, Real.log ‖z n‖ + 2 * Real.pi ≤ Real.log ‖z (n + 1)‖ := by
  classical
  have hex (r : ℝ) : ∃ w ∈ E, r < ‖w‖ := by
    by_contra! h
    exact hE (isBounded_iff_forall_norm_le.mpr ⟨r, h⟩)
  choose pick hpE hp using hex
  let bound (w : ℂ) := max (‖w‖ + 1) (Real.exp (Real.log ‖w‖ + 2 * Real.pi))
  let z : ℕ → ℂ := Nat.rec (pick 1) (fun _ w => pick (bound w))
  have hmem (n : ℕ) : z n ∈ E := by
    cases n with
    | zero => exact hpE 1
    | succ n => exact hpE (bound (z n))
  have hgrow (n : ℕ) : ‖z n‖ + 1 < ‖z (n + 1)‖ :=
    (le_max_left _ _).trans_lt (hp (bound (z n)))
  have hnorm (n : ℕ) : (n : ℝ) + 1 ≤ ‖z n‖ := by
    induction n with
    | zero => simpa [z] using (hp 1).le
    | succ n hn =>
      push_cast
      linarith [hgrow n]
  refine ⟨z, hmem, hnorm, fun n => ?_⟩
  have h := (le_max_right (‖z n‖ + 1)
    (Real.exp (Real.log ‖z n‖ + 2 * Real.pi))).trans_lt (hp (bound (z n)))
  have hlog := Real.log_le_log (Real.exp_pos _) h.le
  simpa only [Real.log_exp] using hlog

private theorem exists_lipschitz_log_interpolant {t a : ℕ → ℝ}
    (hgap : ∀ n, t n + 2 * Real.pi ≤ t (n + 1))
    (ha : ∀ n, |a n| ≤ Real.pi) :
    ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧ ∀ n, φ (t n) = a n := by
  classical
  have hπ := Real.pi_pos
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun n => by linarith [hgap n]
  let f (x : ℝ) : ℝ := if h : x ∈ range t then a (Classical.choose h) else 0
  have hf (n : ℕ) : f (t n) = a n := by
    dsimp only [f]
    rw [dif_pos (mem_range_self n)]
    exact congrArg a (hmono.injective (Classical.choose_spec (mem_range_self n)))
  have hpair (m n : ℕ) (hmn : m < n) : dist (a n) (a m) ≤ dist (t n) (t m) := by
    have hs := hmono.monotone (Nat.succ_le_of_lt hmn)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hmn).le)]
    have hb := abs_sub (a n) (a m)
    linarith [hgap m, ha n, ha m]
  have hlip : LipschitzOnWith 1 f (range t) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    rw [hf n, hf m, NNReal.coe_one, one_mul]
    rcases lt_trichotomy m n with h | rfl | h
    · exact hpair m n h
    · simp
    · rw [dist_comm (a n), dist_comm (t n)]
      exact hpair n m h
  obtain ⟨φ, hφ, heq⟩ := hlip.extend_real
  exact ⟨φ, hφ, fun n => (heq (mem_range_self n)).symm.trans (hf n)⟩

private theorem radialTwist_of_phase {φ : ℝ → ℝ} {z d : ℂ} (hz : z ≠ 0) (hd : ‖d‖ = 1)
    (hφ : φ (Real.log ‖z‖) = Complex.arg (d * conj z)) :
    radialTwist φ z = (‖z‖ : ℂ) * d := by
  have hnorm : ‖d * conj z‖ = ‖z‖ := by simp [hd]
  have hphase := Complex.norm_mul_exp_arg_mul_I (d * conj z)
  rw [hnorm, mul_comm (_ : ℂ) Complex.I] at hphase
  have hprod : z * conj z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]
  have hne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  apply (mul_right_inj' hne).mp
  rw [radialTwist, hφ]
  let p := Complex.exp (Complex.I * (Complex.arg (d * conj z) : ℂ))
  change (‖z‖ : ℂ) * (z * p) = _
  calc
    (‖z‖ : ℂ) * (z * p) = z * ((‖z‖ : ℂ) * p) := by ring
    _ = z * (d * conj z) := by rw [hphase]
    _ = d * (z * conj z) := by ring
    _ = (‖z‖ : ℂ) * ((‖z‖ : ℂ) * d) := by rw [hprod]; ring

/-- Prescribe arbitrary unit directions at a sequence of points in an unbounded set. -/
theorem exists_twist_on_rays {E : Set ℂ} (hE : ¬ Bornology.IsBounded E)
    (d : ℕ → ℂ) (hd : ∀ n, ‖d n‖ = 1) :
    ∃ (φ : ℝ → ℝ) (z : ℕ → ℂ), LipschitzWith 1 φ ∧
      (∀ n, z n ∈ E) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ ‖z n‖) ∧
      ∀ n, radialTwist φ (z n) = (‖z n‖ : ℂ) * d n := by
  obtain ⟨z, hmem, hnorm, hgap⟩ := exists_separated_log_radii hE
  obtain ⟨φ, hφ, hval⟩ := exists_lipschitz_log_interpolant hgap
    (fun n => Complex.abs_arg_le_pi (d n * conj (z n)))
  refine ⟨φ, z, hφ, hmem, hnorm, fun n => radialTwist_of_phase ?_ (hd n) (hval n)⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact norm_pos_iff.mp (by linarith [hnorm n])

private def axisDirection : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

private theorem norm_axisDirection (j : Fin 4) : ‖axisDirection j‖ = 1 := by
  fin_cases j <;> simp [axisDirection]

private theorem exists_axis_inner_pos {v : ℂ} (hv : v ≠ 0) :
    ∃ j : Fin 4, 0 < ⟪axisDirection j, v⟫_ℝ := by
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have hre : v.re = 0 := by
    norm_num [axisDirection, Complex.inner, Complex.mul_re] at h₀ h₁
    linarith
  have him : v.im = 0 := by
    rw [show axisDirection (2 : Fin 4) = Complex.I from rfl] at h₂
    rw [show axisDirection (3 : Fin 4) = -Complex.I from rfl] at h₃
    norm_num [Complex.inner, Complex.mul_re] at h₂ h₃
    linarith
  exact hv (Complex.ext (by simpa using hre) (by simpa using him))

private theorem exists_twist_meets_halfPlanes {E : Set ℂ} (hE : ¬ Bornology.IsBounded E) :
    ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧
      ∀ v : ℂ, v ≠ 0 → ∀ b : ℝ, ∃ w ∈ E, b < ⟪radialTwist φ w, v⟫_ℝ := by
  let j (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
  obtain ⟨φ, z, hφ, hz, hnorm, hval⟩ :=
    exists_twist_on_rays hE (fun n => axisDirection (j n)) (fun n => norm_axisDirection (j n))
  refine ⟨φ, hφ, fun v hv b => ?_⟩
  obtain ⟨k, hk⟩ := exists_axis_inner_pos hv
  obtain ⟨N, hN⟩ := exists_nat_gt (b / ⟪axisDirection k, v⟫_ℝ)
  let n : ℕ := 4 * N + k.val
  have hnk : j n = k := by
    apply Fin.ext
    change (4 * N + k.val) % 4 = k.val
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt k.isLt]
  have hNn : (N : ℝ) ≤ (n : ℝ) := by
    dsimp [n]
    norm_cast
    omega
  refine ⟨z n, hz n, ?_⟩
  rw [hval, hnk]
  change b < ⟪‖z n‖ • axisDirection k, v⟫_ℝ
  rw [real_inner_smul_left]
  exact ((div_lt_iff₀ hk).mp hN).trans_le
    (mul_le_mul_of_nonneg_right (by linarith [hnorm n]) hk.le)

/-- Every open half-plane meets the image of an unbounded planar set under
some homeomorphism with forward and inverse Lipschitz constants at most 2. -/
theorem exists_bilipschitz_meets_halfPlanes {E : Set Plane} (hE : ¬ Bornology.IsBounded E) :
    ∃ e : Plane ≃ₜ Plane, LipschitzWith 2 e ∧ LipschitzWith 2 e.symm ∧
      ∀ v : Plane, v ≠ 0 → ∀ b : ℝ, ∃ z ∈ e '' E, b < ⟪z, v⟫_ℝ := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  have himg : ¬ Bornology.IsBounded (i '' E) := by
    intro h
    obtain ⟨R, hR⟩ := h.exists_norm_le
    apply hE
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun z hz => ?_⟩
    simpa only [i.norm_map] using hR (i z) (mem_image_of_mem i hz)
  obtain ⟨φ, hφ, hhit⟩ := exists_twist_meets_halfPlanes himg
  obtain ⟨e, he, hei, heq⟩ := exists_plane_radialTwist φ hφ
  refine ⟨e, he, hei, fun v hv b => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := hhit (i v) (fun h => hv (i.injective (by simpa using h))) b
  refine ⟨e z, mem_image_of_mem e hz, ?_⟩
  rw [show ⟪e z, v⟫_ℝ = ⟪i (e z), i v⟫_ℝ from (i.inner_map_map _ _).symm, heq z]
  exact hlt

end Mo510489
end BundlePart003


/- Source module: Mo510489.Complement -/
section BundlePart004




/-!
# Unboundedness of the complement and the reduction to half-plane-free domains
-/

namespace Mo510489

open Set
open scoped InnerProductSpace
open OMA.S_mo_510489 hiding IsSimplyConnected

/-- The registered path and based homotopy condition implies Mathlib's
simply connectedness of the same domain. -/
theorem simplyConnected_of_registered {U : Set Plane}
    (hs : OMA.S_mo_510489.IsSimplyConnected U) : IsSimplyConnected U := by
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  constructor
  · obtain ⟨x, hx⟩ := hs.1
    refine ⟨x, hx, fun y hy => ?_⟩
    obtain ⟨γ, hγ⟩ := hs.2.1 x hx y hy
    let p : Path x y :=
      ⟨⟨fun t => γ t, hγ.1.domRestrict⟩, hγ.2.2.1, hγ.2.2.2⟩
    exact ⟨p, fun t => hγ.2.1 t.property⟩
  · intro x p hp
    have hpath : IsPath U x x p.extend := by
      refine ⟨p.continuous_extend.continuousOn, ?_, p.extend_zero, p.extend_one⟩
      intro s hs
      rw [p.extend_apply hs]
      exact hp ⟨s, hs⟩
    obtain ⟨H, hHc, hHU, hends, hbased⟩ := hs.2.2 x (by simpa using hp 0) p.extend hpath
    let valPair (p : unitInterval × unitInterval) : ℝ × ℝ := (p.1.val, p.2.val)
    have hc : Continuous valPair :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    let F : p.Homotopy (Path.refl x) :=
      { toFun := H ∘ valPair
        continuous_toFun := hHc.comp_continuous hc (fun t => ⟨t.1.property, t.2.property⟩)
        map_zero_left := fun s => (hends s s.property).1.trans (p.extend_apply s.property)
        map_one_left := fun s => (hends s s.property).2
        prop' := by
          intro t s hs
          rcases hs with hs | hs
          · have he : s = 0 := hs
            subst s
            exact (hbased t t.property).1.trans p.source.symm
          · have he : s = 1 := hs
            subst s
            exact (hbased t t.property).2.trans p.target.symm }
    exact ⟨F, fun t => hHU (show valPair t ∈ interval ×ˢ interval from ⟨t.1.property, t.2.property⟩)⟩

private theorem unbounded_complement_complex {U : Set ℂ} (hopen : IsOpen U)
    (hs : IsSimplyConnected U) {a : ℂ} (ha : a ∉ U) : ¬ Bornology.IsBounded Uᶜ := by
  intro hbounded
  obtain ⟨M, hM⟩ := hbounded.exists_norm_le
  let R : ℝ := max M 0 + ‖a‖ + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [le_max_right M (0 : ℝ), norm_nonneg a]
  let p (t : ℝ) : ℂ := t * Complex.I
  let loop (t : ℝ) : ℂ := a + (R : ℂ) * Complex.exp (p t)
  have hp : Continuous p := Complex.continuous_ofReal.mul continuous_const
  have hloop : Continuous loop :=
    continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp hp))
  have hsub (t : ℝ) : loop t - a = (R : ℂ) * Complex.exp (p t) := by simp [loop]
  have hmem (t : ℝ) : loop t ∈ U := by
    by_contra h
    have hb := hM (loop t) h
    have htriangle := norm_sub_le (loop t) a
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Complex.norm_exp_ofReal_mul_I, mul_one] at htriangle
    dsimp [R] at htriangle
    linarith [le_max_left M (0 : ℝ)]
  obtain ⟨f, hfc, hf⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hopen
    (continuous_id.sub continuous_const).continuousOn (g := fun z => z - a) (by
      rintro ⟨z, hz, hza⟩
      exact ha ((sub_eq_zero.mp hza) ▸ hz))
  have hexp (t : ℝ) : Complex.exp (f (loop t)) = (R : ℂ) * Complex.exp (p t) :=
    (hf (hmem t)).trans (hsub t)
  let l (t : ℝ) := f (loop t) - f (loop 0)
  have hl : Continuous l := (hfc.comp_continuous hloop hmem).sub continuous_const
  have hpzero : p 0 = 0 := by simp [p]
  let expLift (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have heq : expLift ∘ l = expLift ∘ p := by
    funext t
    apply Subtype.ext
    change Complex.exp (f (loop t) - f (loop 0)) = Complex.exp (p t)
    rw [Complex.exp_sub, hexp, hexp, hpzero, Complex.exp_zero, mul_one, mul_div_cancel_left₀]
    exact_mod_cast hR.ne'
  have hlp : l = p :=
    Complex.isCoveringMap_exp.eq_of_comp_eq hl hp heq 0 (by simp [l, hpzero])
  have hturn : loop (2 * Real.pi) = loop 0 := by
    have hexpturn : Complex.exp (p (2 * Real.pi)) = 1 := by
      simp [p, Complex.exp_two_pi_mul_I]
    simp [loop, hexpturn, hpzero]
  have hzero : p (2 * Real.pi) = 0 := by
    rw [← hlp]
    simp [l, hturn]
  have hne : (↑(2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  exact (mul_ne_zero hne Complex.I_ne_zero) hzero

/-- A proper simply connected open domain has unbounded complement. -/
theorem unbounded_complement_of_registered {U : Set Plane} (hopen : IsOpen U)
    (hs : OMA.S_mo_510489.IsSimplyConnected U) (hproper : U ≠ univ) :
    ¬ Bornology.IsBounded Uᶜ := by
  intro hbounded
  let i := Complex.orthonormalBasisOneI.repr.symm
  have hne : Uᶜ.Nonempty := by
    by_contra h
    exact hproper (by simpa using Set.not_nonempty_iff_eq_empty.mp h)
  obtain ⟨a, ha⟩ := hne
  have hia : i a ∉ i '' U := by
    rintro ⟨b, hb, hab⟩
    exact ha (i.injective hab ▸ hb)
  have hc : (i '' U)ᶜ = i '' Uᶜ := by
    ext z
    obtain ⟨x, rfl⟩ := i.surjective z
    simp only [mem_compl_iff, i.injective.mem_set_image]
  have himg : Bornology.IsBounded ((i '' U)ᶜ) := by
    rw [hc]
    exact i.isometry.lipschitz.isBounded_image hbounded
  exact unbounded_complement_complex (i.toHomeomorph.isOpenMap _ hopen)
    ((i.toHomeomorph.isSimplyConnected_image (s := U)).mpr (simplyConnected_of_registered hs)) hia himg

/-- Every open half-plane contains a point of the complement. -/
def ComplementMeetsOpenHalfPlanes (U : Set Plane) : Prop :=
  ∀ v : Plane, v ≠ 0 → ∀ b : ℝ, ∃ z ∉ U, b < ⟪z, v⟫_ℝ

/-- The normalization is fully supplied for the half-plane condition in the proof. -/
theorem crosscutDecomposition_of_halfPlane_restriction (A : ℝ) (hA : 1 ≤ A)
    (restricted : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      ComplementMeetsOpenHalfPlanes U → Decomposes U A) :
    CrosscutDecomposition := by
  apply crosscutDecomposition_of_normalization ComplementMeetsOpenHalfPlanes A hA restricted
  intro U hopen hs hproper
  obtain ⟨e, he, hei, hhit⟩ :=
    exists_bilipschitz_meets_halfPlanes (unbounded_complement_of_registered hopen hs hproper)
  refine ⟨e, he, hei, fun v hv b => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := hhit v hv b
  exact ⟨e z, fun ⟨w, hw, heq⟩ => hz (e.injective heq ▸ hw), hlt⟩

end Mo510489
end BundlePart004


/- Source module: Mo510489.PolygonWinding -/
section BundlePart005





/-!
# Logarithmic increments on straight edges

The principal logarithm of the endpoint quotient measures the change of any
continuous logarithm along the edge. Consequently an oriented polygonal chain
in a simply connected domain has zero winding about points outside the domain.
-/

namespace Mo510489

open Set
open scoped Topology BigOperators

noncomputable section

/-- Change in the logarithm along an edge, when the excluded point is off it. -/
def edgeLog (p a b : ℂ) : ℂ := Complex.log ((b - p) / (a - p))

private theorem lineMap_sub_div (p a b : ℂ) (t : ℝ) (ha : a - p ≠ 0) :
    (AffineMap.lineMap (k := ℝ) a b t - p) / (a - p) =
      (1 - (t : ℂ)) + (t : ℂ) * ((b - p) / (a - p)) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [ha]
  ring

theorem edgeQuotient_mem_slitPlane {p a b : ℂ} {t : ℝ}
    (hp : p ∉ segment ℝ a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    (AffineMap.lineMap (k := ℝ) a b t - p) / (a - p) ∈ Complex.slitPlane := by
  have ha : a - p ≠ 0 := sub_ne_zero.mpr fun e => hp (e ▸ left_mem_segment ℝ a b)
  let w := (b - p) / (a - p)
  have hw : w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! hn
    obtain ⟨hr, hi⟩ := hn
    have hden : 0 < 1 - w.re := by linarith
    let s : ℝ := (1 - w.re)⁻¹
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr hden).le,
      inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 - w.re)⟩
    have he : (1 - (s : ℂ)) + (s : ℂ) * w = 0 := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
        dsimp [s]
        field_simp
        ring
      · simp [Complex.mul_im, hi]
    have hz : AffineMap.lineMap (k := ℝ) a b s = p := by
      have hq := (lineMap_sub_div p a b s ha).trans he
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hq).resolve_right ha)
    exact hp (hz ▸ lineMap_mem_segment ℝ a b hs)
  rw [lineMap_sub_div p a b t ha, Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    simp
  rcases Complex.mem_slitPlane_iff.mp hw with hreal | him
  · left
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hreal)
  · right
    simpa [Complex.mul_im] using mul_ne_zero h.ne' him

/-- Any continuous logarithm on an ambient set changes by the principal
endpoint log quotient on a straight edge in that set. -/
theorem edgeLog_eq_sub_of_continuous_log {U : Set ℂ} {p a b : ℂ} {F : ℂ → ℂ}
    (hF : ContinuousOn F U) (hexp : ∀ z ∈ U, Complex.exp (F z) = z - p)
    (hp : p ∉ U) (hseg : segment ℝ a b ⊆ U) :
    edgeLog p a b = F b - F a := by
  let seg (t : unitInterval) := AffineMap.lineMap (k := ℝ) a b (t : ℝ)
  have hsegc : Continuous seg := by
    unfold seg
    fun_prop
  have hsegIn (t : unitInterval) : seg t ∈ U := hseg (lineMap_mem_segment ℝ a b t.property)
  have ha : a ∈ U := hseg (left_mem_segment ℝ a b)
  have hap : a - p ≠ 0 := sub_ne_zero.mpr (fun e => hp (e ▸ ha))
  let q (t : unitInterval) := (seg t - p) / (a - p)
  have hqslit (t : unitInterval) : q t ∈ Complex.slitPlane :=
    edgeQuotient_mem_slitPlane (fun h => hp (hseg h)) t.property
  let G (t : unitInterval) := Complex.log (q t)
  let L (t : unitInterval) := F (seg t) - F a
  have hL : Continuous L := (hF.comp_continuous hsegc hsegIn).sub continuous_const
  have hq : Continuous q := (hsegc.sub continuous_const).div_const _
  have hG : Continuous G := hq.clog hqslit
  let e (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have heq : e ∘ L = e ∘ G := by
    funext t
    apply Subtype.ext
    change Complex.exp (F (seg t) - F a) = Complex.exp (Complex.log (q t))
    rw [Complex.exp_sub, hexp _ (hsegIn t), hexp _ ha,
      Complex.exp_log (Complex.slitPlane_ne_zero (hqslit t))]
  have hconn : PreconnectedSpace unitInterval :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hzero : L 0 = G 0 := by simp [L, G, q, seg, hap]
  have hLG : L = G := Complex.isCoveringMap_exp.eq_of_comp_eq hL hG heq 0 hzero
  simpa [L, G, q, seg, edgeLog] using (congrFun hLG 1).symm

/-- The edge contribution reverses sign when the orientation is reversed. -/
theorem edgeLog_reverse {p a b : ℂ} (hp : p ∉ segment ℝ a b) :
    edgeLog p b a = -edgeLog p a b := by
  have ha : a - p ≠ 0 := sub_ne_zero.mpr fun e => hp (e ▸ left_mem_segment ℝ a b)
  have hb : b - p ≠ 0 := sub_ne_zero.mpr fun e => hp (e ▸ right_mem_segment ℝ a b)
  have hslit : (b - p) / (a - p) ∈ Complex.slitPlane := by
    simpa using edgeQuotient_mem_slitPlane hp (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rw [edgeLog, edgeLog, ← inv_div]
  apply Complex.log_inv
  exact (Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hslit).imp
    (fun h => h.le) id)).ne

/-- Finite oriented edges with zero boundary have zero logarithmic increment
in a simply connected open set, about any point outside it. -/
theorem sum_edgeLog_eq_zero {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (w : ι → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U) {p : ℂ} (hp : p ∉ U)
    (hseg : ∀ i ∈ s, segment ℝ (a i) (b i) ⊆ U)
    (hbalance : ∀ F : ℂ → ℂ, ∑ i ∈ s, w i * (F (b i) - F (a i)) = 0) :
    ∑ i ∈ s, w i * edgeLog p (a i) (b i) = 0 := by
  obtain ⟨F, hF, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hU
    (g := fun z => z - p) (continuous_id.sub continuous_const).continuousOn (by
      rintro ⟨z, hz, he⟩
      exact hp ((sub_eq_zero.mp he) ▸ hz))
  rw [← hbalance F]
  apply Finset.sum_congr rfl
  intro i hi
  rw [edgeLog_eq_sub_of_continuous_log hF (fun z hz => hexp hz) hp (hseg i hi)]

end

end Mo510489
end BundlePart005


/- Source module: Mo510489.Compactness -/
section BundlePart006






/-!
# Local convergence of cuts and compactness of paths

The two sequential conditions are the outputs needed from the geometric
diagonal extraction. The path limit itself uses Mathlib's Arzelà–Ascoli theorem.
-/

open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace Mo510489

open OMA.S_mo_510489

/-- Interior limits of points on the approximating cuts belong to the limit cuts. -/
def NoStrayCutLimits (U S : Set Plane) (cuts : ℕ → Set Plane) : Prop :=
  ∀ (ns : ℕ → ℕ), StrictMono ns → ∀ (points : ℕ → Plane) (z : Plane),
    (∀ i, points i ∈ cuts (ns i)) → Tendsto points atTop (𝓝 z) → z ∈ U → z ∈ S

/-- A compact set in a nested open exhaustion eventually lies in one member. -/
theorem eventually_subset_of_exhaustion {Q U : Set Plane} (hQ : IsCompact Q)
    (hQU : Q ⊆ U) {P : ℕ → Set Plane} (hopen : ∀ n, IsOpen (P n))
    (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n) :
    ∀ᶠ n in atTop, Q ⊆ P n := by
  obtain ⟨n, hn⟩ := hQ.elim_directed_cover P hopen (hQU.trans hcover)
    (fun i j => ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩)
  exact (eventually_ge_atTop n).mono fun m hm => hn.trans (hmono hm)

/-- SAFE: no cuts can meet a fixed compact subset of the limit remainder
infinitely often, provided the cut sequence has no stray limits in the domain. -/
theorem eventually_subset_remainders {Q U S : Set Plane} (hQ : IsCompact Q)
    (hQU : Q ⊆ U \ S) {P cuts : ℕ → Set Plane}
    (hP : ∀ᶠ n in atTop, Q ⊆ P n)
    (no_stray : NoStrayCutLimits U S cuts) :
    ∀ᶠ n in atTop, Q ⊆ P n \ cuts n := by
  classical
  by_contra hSafe
  have hfreq : ∃ᶠ n in atTop, ∃ z ∈ Q, z ∈ cuts n := by
    change ¬ ∀ᶠ n in atTop, ¬ (∃ z ∈ Q, z ∈ cuts n)
    intro havoid
    apply hSafe
    filter_upwards [hP, havoid] with n hPn hn using
      fun z hz => ⟨hPn hz, fun h => hn ⟨z, hz, h⟩⟩
  obtain ⟨ns, hns, points_exist⟩ := extraction_of_frequently_atTop hfreq
  choose points hmem hcut using points_exist
  obtain ⟨z, hz, subseq, hsubseq, hlim⟩ := hQ.isSeqCompact hmem
  exact (hQU hz).2 (no_stray (ns ∘ subseq) (hns.comp hsubseq) (points ∘ subseq) z
    (fun i => hcut (subseq i)) hlim (hQU hz).1)

/-- A crosscut's open-interval image is relatively closed in its open domain. -/
theorem crosscut_interior_relClosed {U : Set Plane} (hU : IsOpen U)
    {γ : Curve} (hγ : IsCrosscut U γ) :
    IsClosed ((Subtype.val : U → Plane) ⁻¹' (γ '' Ioo 0 1)) := by
  have hdisjoint := disjoint_frontier_iff_isOpen.mpr hU
  have hclosed : IsClosed (γ '' interval) := (isCompact_Icc.image_of_continuousOn hγ.1).isClosed
  have heq : (Subtype.val : U → Plane) ⁻¹' (γ '' Ioo 0 1) =
      (Subtype.val : U → Plane) ⁻¹' (γ '' interval) := by
    ext z
    constructor
    · rintro ⟨t, ht, eq⟩
      exact ⟨t, mem_Icc_of_Ioo ht, eq⟩
    · rintro ⟨t, ht, eq⟩
      change t ∈ Icc (0 : ℝ) 1 at ht
      have h0 : t ≠ 0 := by
        rintro rfl
        have hx : γ 0 ∈ U := eq ▸ z.property
        exact (Set.disjoint_left.mp hdisjoint hγ.2.2.1) hx
      have h1 : t ≠ 1 := by
        rintro rfl
        have hx : γ 1 ∈ U := eq ▸ z.property
        exact (Set.disjoint_left.mp hdisjoint hγ.2.2.2.1) hx
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩, eq⟩
  rw [heq]
  exact hclosed.preimage continuous_subtype_val

/-- A family locally finite inside the domain has open remainder. -/
theorem isOpen_remainder_of_locallyFinite {U : Set Plane} (hU : IsOpen U)
    {cuts : Set Curve} (hcut : ∀ γ ∈ cuts, IsCrosscut U γ)
    (hloc : LocallyFinite
      (fun γ : cuts => (Subtype.val : U → Plane) ⁻¹' (γ.val '' Ioo 0 1))) :
    IsOpen (remainder U cuts) := by
  let removed : Set U := ⋃ γ : cuts, (Subtype.val : U → Plane) ⁻¹' (γ.val '' Ioo 0 1)
  have hc : IsClosed removed := hloc.isClosed_iUnion fun γ =>
    crosscut_interior_relClosed hU (hcut γ.val γ.property)
  have heq : (Subtype.val : U → Plane) '' removedᶜ = remainder U cuts := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.property, ?_⟩
      intro hm
      rcases mem_iUnion.mp hm with ⟨γ, hγ⟩
      rcases mem_iUnion.mp hγ with ⟨hc, hzγ⟩
      exact hz (mem_iUnion.mpr ⟨⟨γ, hc⟩, hzγ⟩)
    · rintro ⟨hz, hnot⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      intro hz'
      rcases mem_iUnion.mp hz' with ⟨γ, hzγ⟩
      exact hnot (mem_iUnion.mpr ⟨γ.val, mem_iUnion.mpr ⟨γ.property, hzγ⟩⟩)
  rw [← heq]
  exact hU.isOpenMap_subtype_val _ hc.isOpen_compl

/-- The path length and clearance output (UP) of the polygonal input. -/
def UniformPath (G : Set Plane) (A : ℝ≥0) (x y : Plane) : Prop :=
  ∃ γ : Curve, IsPath G x y γ ∧
    LipschitzOnWith (A * ⟨dist x y, dist_nonneg⟩) γ interval ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∉ G,
      dist x y / (A : ℝ) * min t (1 - t) ≤ dist (γ t) z

private theorem exists_path_subsequence (γs : ℕ → Curve) (x : Plane) (K : ℝ≥0)
    (hγ : ∀ n, LipschitzOnWith K (γs n) interval) (h0 : ∀ n, γs n 0 = x) :
    ∃ (γ : Curve) (ns : ℕ → ℕ), StrictMono ns ∧ LipschitzOnWith K γ interval ∧
      ∀ t ∈ interval, Tendsto (fun n => γs (ns n) t) atTop (𝓝 (γ t)) := by
  classical
  have : CompactSpace interval := isCompact_iff_compactSpace.mp
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  let paths : ℕ → interval →ᵇ Plane := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => γs n t, (hγ n).continuousOn.domRestrict⟩
  have hpathsLip (n : ℕ) : LipschitzWith K (paths n) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    exact (hγ n).dist_le_mul _ s.property _ t.property
  have hrange : ∀ (f : interval →ᵇ Plane) (t : interval),
      f ∈ range paths → f t ∈ closedBall x K := by
    rintro _ t ⟨n, rfl⟩
    have ht : dist (t : ℝ) 0 ≤ 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
      exact t.property.2
    have h := (hγ n).dist_le_mul _ t.property _ (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
    rw [h0] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left ht K.2)
  have heq : Equicontinuous ((↑) : range paths → interval → Plane) :=
    (LipschitzWith.uniformEquicontinuous _ K (fun f => by
      obtain ⟨n, hn⟩ := f.property
      exact hn ▸ (hpathsLip n)) : UniformEquicontinuous ((↑) : range paths → interval → Plane)).equicontinuous
  have hcompact := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall x K) _
    hrange heq
  obtain ⟨g, _, ns, hns, hlim⟩ := hcompact.isSeqCompact
    (fun n => subset_closure (mem_range_self n))
  let clipped (t : ℝ) : interval := ⟨max 0 (min t 1), le_max_left _ _,
    max_le zero_le_one (min_le_right _ _)⟩
  let γ : Curve := fun t => g (clipped t)
  have clip_eq (t : ℝ) (ht : t ∈ interval) : clipped t = ⟨t, ht⟩ := by
    apply Subtype.ext
    exact (max_eq_right (le_min ht.1 zero_le_one)).trans (min_eq_left ht.2)
  have heval (t : ℝ) (ht : t ∈ interval) :
      Tendsto (fun n => γs (ns n) t) atTop (𝓝 (γ t)) := by
    have ev : Continuous (fun f : interval →ᵇ Plane => f ⟨t, ht⟩) :=
      (BoundedContinuousFunction.lipschitz_eval_const (⟨t, ht⟩ : interval)).continuous
    have hcomp : ((fun f : interval →ᵇ Plane => f ⟨t, ht⟩) ∘ (paths ∘ ns)) =
        (fun n => γs (ns n) t) := by
      funext n
      rfl
    change Tendsto _ atTop (𝓝 (g (clipped t)))
    rw [clip_eq t ht, ← hcomp]
    exact (ev.tendsto g).comp hlim
  refine ⟨γ, ns, hns, lipschitzOnWith_iff_dist_le_mul.mpr ?_, heval⟩
  intro s hs t ht
  exact le_of_tendsto ((heval s hs).dist (heval t ht)) <|
    Eventually.of_forall fun n => (hγ (ns n)).dist_le_mul _ hs _ ht

/-- The uniform paths survive in the limit when every forbidden point is
approximated by forbidden points of the exhausting sets. -/
theorem path_in_limit_of_uniformPaths {W : Set Plane} {G : ℕ → Set Plane}
    {A : ℝ≥0} (hA : 0 < A) {x y : Plane} (hx : x ∈ W) (hy : y ∈ W)
    (hpaths : ∀ n, UniformPath (G n) A x y)
    (obstacles : ∀ z ∉ W, ∃ p : ℕ → Plane,
      (∀ᶠ n in atTop, p n ∉ G n) ∧ Tendsto p atTop (𝓝 z)) :
    ∃ γ : Curve, IsPath W x y γ ∧ LengthLE γ ((A : ℝ) * dist x y) := by
  classical
  by_cases hxy : x = y
  · subst y
    refine ⟨fun _ => x, ⟨continuousOn_const, fun _ _ => hx, rfl, rfl⟩, ?_⟩
    intro n t _ _ _
    simp
  · choose γs hp hlip hgap using hpaths
    obtain ⟨γ, ns, hns, hγ, hlim⟩ := exists_path_subsequence γs x _ hlip
      (fun n => (hp n).2.2.1)
    have hn := hns.tendsto_atTop
    have h0 : γ 0 = x := by
      have ht := hlim 0 (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
      rw [show (fun n => γs (ns n) 0) = fun _ => x from funext fun n => (hp (ns n)).2.2.1] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have h1 : γ 1 = y := by
      have ht := hlim 1 (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩)
      rw [show (fun n => γs (ns n) 1) = fun _ => y from funext fun n => (hp (ns n)).2.2.2] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    refine ⟨γ, ⟨hγ.continuousOn, ?_, h0, h1⟩, length_le_of_lipschitz hγ⟩
    intro t ht
    by_cases ht0 : t = 0
    · simpa [ht0, h0] using hx
    by_cases ht1 : t = 1
    · simpa [ht1, h1] using hy
    change t ∈ Icc (0 : ℝ) 1 at ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    by_contra hz
    obtain ⟨p, havoid, hpLim⟩ := obstacles (γ t) hz
    have hdist := (hlim t ht).dist (hpLim.comp hn)
    have hbound := ge_of_tendsto hdist <| (hn.eventually havoid).mono fun n hpn =>
      hgap (ns n) t ht' (p (ns n)) hpn
    rw [dist_self] at hbound
    have hpositive : 0 < dist x y / (A : ℝ) * min t (1 - t) :=
      mul_pos (div_pos (dist_pos.mpr hxy) (by exact_mod_cast hA))
        (lt_min ht'.1 (sub_pos.mpr ht'.2))
    exact hpositive.not_ge hbound

/-- The limit remainder has quasiconvex path components when both directions
of local cut convergence and the uniform polygonal path estimate hold. -/
theorem componentsQuasiconvex_of_cut_exhaustion {U S : Set Plane}
    {P cuts : ℕ → Set Plane} {A : ℝ≥0} (hA : 0 < A)
    (hopen : ∀ n, IsOpen (P n)) (hmono : Monotone P)
    (hcover : U ⊆ ⋃ n, P n) (hsubset : ∀ n, P n ⊆ U)
    (no_stray : NoStrayCutLimits U S cuts)
    (recover : ∀ z ∈ S, ∃ p : ℕ → Plane,
      (∀ᶠ n in atTop, p n ∈ cuts n) ∧ Tendsto p atTop (𝓝 z))
    (uniform : ∀ n x y, (∃ γ : Curve, IsPath (P n \ cuts n) x y γ) →
      UniformPath (P n \ cuts n) A x y) :
    ComponentsQuasiconvex (U \ S) (A : ℝ) := by
  intro x hx y hy ⟨σ, hσ⟩ ε hε
  let Q := σ '' interval
  have hcompact : IsCompact Q := isCompact_Icc.image_of_continuousOn hσ.1
  have hQU : Q ⊆ U \ S := image_subset_iff.mpr hσ.2.1
  have hP := eventually_subset_of_exhaustion hcompact (fun _ hz => (hQU hz).1)
    hopen hmono hcover
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_subset_remainders hcompact hQU hP no_stray)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  have hpaths (n : ℕ) : UniformPath (P (n + N) \ cuts (n + N)) A x y :=
    uniform (n + N) x y ⟨σ, hσ.1, fun t ht => hN _ (Nat.le_add_left N n) ⟨t, ht, rfl⟩,
      hσ.2.2⟩
  have hobstacles (z : Plane) (hz : z ∉ U \ S) : ∃ p : ℕ → Plane,
      (∀ᶠ n in atTop, p n ∉ P (n + N) \ cuts (n + N)) ∧ Tendsto p atTop (𝓝 z) := by
    by_cases hzS : z ∈ S
    · obtain ⟨p, hcut, hlim⟩ := recover z hzS
      exact ⟨fun n => p (n + N), (hshift.eventually hcut).mono fun _ hp hg => hg.2 hp,
        hlim.comp hshift⟩
    · have hzU : z ∉ U := fun h => hz ⟨h, hzS⟩
      exact ⟨fun _ => z, Eventually.of_forall fun n hg => hzU (hsubset (n + N) hg.1),
        tendsto_const_nhds⟩
  obtain ⟨γ, hγ, hlength⟩ := path_in_limit_of_uniformPaths hA hx hy hpaths hobstacles
  exact ⟨γ, hγ, fun n t hmono h0 h1 =>
    (hlength n t hmono h0 h1).trans (le_add_of_nonneg_right hε.le)⟩

/-- Assemble the limit crosscuts into the registered decomposition of a domain.
Local finiteness also supplies countability, since the open plane domain is
sigma-compact and each crosscut has a nonempty interior image. -/
theorem decomposes_of_cut_exhaustion {U : Set Plane} {C : Set Curve}
    {P cuts : ℕ → Set Plane} {A : ℝ≥0} (hA : 0 < A)
    (hU : IsOpen U) (hcross : ∀ γ ∈ C, IsCrosscut U γ)
    (hdisjoint : ∀ γ ∈ C, ∀ η ∈ C, γ ≠ η →
      Disjoint (γ '' Ioo 0 1) (η '' Ioo 0 1))
    (hloc : LocallyFinite
      (fun γ : C => (Subtype.val : U → Plane) ⁻¹' (γ.val '' Ioo 0 1)))
    (hopen : ∀ n, IsOpen (P n)) (hmono : Monotone P)
    (hcover : U ⊆ ⋃ n, P n) (hsubset : ∀ n, P n ⊆ U)
    (no_stray : NoStrayCutLimits U (⋃ γ ∈ C, γ '' Ioo 0 1) cuts)
    (recover : ∀ z ∈ (⋃ γ ∈ C, γ '' Ioo 0 1), ∃ p : ℕ → Plane,
      (∀ᶠ n in atTop, p n ∈ cuts n) ∧ Tendsto p atTop (𝓝 z))
    (uniform : ∀ n x y, (∃ γ : Curve, IsPath (P n \ cuts n) x y γ) →
      UniformPath (P n \ cuts n) A x y) :
    Decomposes U (A : ℝ) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hnonempty (γ : C) :
      ((Subtype.val : U → Plane) ⁻¹' (γ.val '' Ioo 0 1)).Nonempty := by
    have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    exact ⟨⟨γ.val (1 / 2), (hcross γ.val γ.property).2.2.2.2 ht⟩, ⟨1 / 2, ht, rfl⟩⟩
  have count : Countable C := Set.countable_univ_iff.mp (hloc.countable_univ hnonempty)
  refine ⟨C, count.to_set, hcross, hdisjoint, isOpen_remainder_of_locallyFinite hU hcross hloc, ?_⟩
  exact componentsQuasiconvex_of_cut_exhaustion hA hopen hmono hcover hsubset
    no_stray recover uniform

end Mo510489
end BundlePart006


/- Source module: Mo510489.Exhaustion -/
section BundlePart007




/-!
# Relatively compact planar exhaustions

Finite unions of axis-aligned open squares give a concrete inner
approximation. A separate refinement hypothesis yields Jordan polygons.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 hiding IsSimplyConnected

/-- An open square in the two Euclidean coordinates. -/
def openSquare (c : Plane) (r : ℝ) : Set Plane :=
  {z | ∀ i : Fin 2, dist (z i) (c i) < r}

/-- The coordinate inequalities defining a square are strict. -/
theorem isOpen_openSquare (c : Plane) (r : ℝ) : IsOpen (openSquare c r) := by
  have heq : openSquare c r = ⋂ i : Fin 2, (fun z : Plane => z i) ⁻¹' ball (c i) r := by
    ext z
    simp [openSquare, mem_ball]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_ball.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i))

private theorem mem_openSquare_self (c : Plane) {r : ℝ} (hr : 0 < r) :
    c ∈ openSquare c r := fun i => by simpa using hr

theorem openSquare_subset_closedBall (c : Plane) {r : ℝ} (hr : 0 < r) :
    openSquare c r ⊆ closedBall c (2 * r) := by
  intro z hz
  have h0 := hz 0
  have h1 := hz 1
  have h0sq := pow_le_pow_left₀ (dist_nonneg (x := z 0) (y := c 0)) h0.le 2
  have h1sq := pow_le_pow_left₀ (dist_nonneg (x := z 1) (y := c 1)) h1.le 2
  have hs : dist z c ^ 2 ≤ (2 * r) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [sq_nonneg r]
  exact mem_closedBall.mpr ((sq_le_sq₀ dist_nonneg (by positivity)).mp hs)

theorem isPathConnected_openSquare (c : Plane) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (openSquare c r) := by
  apply Convex.isPathConnected _ ⟨c, mem_openSquare_self c hr⟩
  intro z hz w hw a b ha hb hab i
  have hs := convex_ball (c i) r (show z i ∈ ball (c i) r from hz i)
    (show w i ∈ ball (c i) r from hw i) ha hb hab
  simpa only [PiLp.add_apply, PiLp.smul_apply, mem_ball] using hs

/-- A finite open union of axis-aligned squares. -/
def FiniteSquareUnion (P : Set Plane) : Prop :=
  ∃ s : Finset (Plane × ℝ), (∀ q ∈ s, 0 < q.2) ∧
    P = ⋃ q ∈ s, openSquare q.1 q.2

private theorem exists_finite_square_neighborhood {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ s : Finset (Plane × ℝ), (∀ q ∈ s, q.1 ∈ K ∧ 0 < q.2) ∧
      K ⊆ (⋃ q ∈ s, openSquare q.1 q.2) ∧
      IsCompact (closure (⋃ q ∈ s, openSquare q.1 q.2)) ∧
      closure (⋃ q ∈ s, openSquare q.1 q.2) ⊆ U := by
  classical
  have hr (c : K) : ∃ r > 0, closedBall c.val (2 * r) ⊆ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU c.val (hKU c.property)
    refine ⟨ε / 4, by positivity, fun _ hz => hεU (mem_ball.mpr ?_)⟩
    exact (mem_closedBall.mp hz).trans_lt (by linarith)
  choose r hrpos hrU using hr
  let boxes (c : K) := openSquare c.val (r c)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover boxes
    (fun c => isOpen_openSquare c.val (r c))
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_openSquare_self z (hrpos ⟨z, hz⟩)⟩)
  let f (c : K) : Plane × ℝ := (c.val, r c)
  let W := ⋃ q ∈ t.image f, openSquare q.1 q.2
  let C := ⋃ c ∈ t, closedBall c.val (2 * r c)
  have hcompact : IsCompact C := t.isCompact_biUnion (fun c _ => isCompact_closedBall _ _)
  have hWC : W ⊆ C := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨q, hq⟩
    rcases mem_iUnion.mp hq with ⟨hqt, hzq⟩
    rcases Finset.mem_image.mp hqt with ⟨c, hc, rfl⟩
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, openSquare_subset_closedBall _ (hrpos c) hzq⟩⟩
  have hcl : closure W ⊆ C := closure_minimal hWC hcompact.isClosed
  refine ⟨t.image f, ?_, ?_, hcompact.of_isClosed_subset isClosed_closure hcl, hcl.trans ?_⟩
  · intro q hq
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨c.property, hrpos c⟩
  · intro z hz
    rcases mem_iUnion.mp (ht hz) with ⟨c, hc⟩
    rcases mem_iUnion.mp hc with ⟨hct, hzc⟩
    exact mem_iUnion.mpr ⟨f c, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hct, hzc⟩⟩
  · intro z hz
    rcases mem_iUnion.mp hz with ⟨c, hc⟩
    rcases mem_iUnion.mp hc with ⟨_, hzc⟩
    exact hrU c hzc

/-- Take a compact subset of a path-connected open domain and attach finitely many
paths and closed balls to place it in a compact path-connected subset. -/
theorem exists_compact_pathConnected_superset {U K : Set Plane}
    (hU : IsOpen U) (hpc : IsPathConnected U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ T : Set Plane, K ⊆ T ∧ T ⊆ U ∧ IsCompact T ∧ IsPathConnected T := by
  classical
  obtain ⟨x, hx⟩ := hpc.nonempty
  have hlocal (z : K) : ∃ r > 0, closedBall z.val r ⊆ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU z.val (hKU z.property)
    exact ⟨ε / 2, by positivity, fun _ hz => hεU (mem_ball.mpr
      ((mem_closedBall.mp hz).trans_lt (by linarith)))⟩
  choose r hr hball using hlocal
  have hJoin (z : K) : JoinedIn U x z.val := hpc.joinedIn x hx z.val (hKU z.property)
  choose path hpath using hJoin
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K => ball z.val (r z))
    (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩)
  let part (z : K) : Set Plane := range (path z) ∪ closedBall z.val (r z)
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected
      ⟨0, le_rfl, zero_le_one⟩)
  have hxpart (z : K) : x ∈ part z := Or.inl ⟨0, (path z).source⟩
  have hpartpc (z : K) : IsPathConnected (part z) :=
    (isPathConnected_range (path z).continuous).union
      ((convex_closedBall z.val (r z)).isPathConnected
        ⟨z.val, mem_closedBall_self (hr z).le⟩)
      ⟨z.val, ⟨1, (path z).target⟩, mem_closedBall_self (hr z).le⟩
  let T := {x} ∪ ⋃ z ∈ s, part z
  refine ⟨T, ?_, ?_, isCompact_singleton.union (s.isCompact_biUnion (fun z _ =>
    (isCompact_range (path z).continuous).union (isCompact_closedBall _ _))), ?_⟩
  · intro w hw
    rcases mem_iUnion.mp (hs hw) with ⟨z, hz⟩
    rcases mem_iUnion.mp hz with ⟨hzs, hwz⟩
    exact Or.inr (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzs, Or.inr (ball_subset_closedBall hwz)⟩⟩)
  · rintro w (hw | hw)
    · exact (mem_singleton_iff.mp hw).symm ▸ hx
    · rcases mem_iUnion.mp hw with ⟨z, hz⟩
      rcases mem_iUnion.mp hz with ⟨_, hwz⟩
      rcases hwz with ⟨t, rfl⟩ | hwz
      · exact hpath z t
      · exact hball z hwz
  · refine ⟨x, Or.inl rfl, ?_⟩
    rintro w (hw | hw)
    · have he : w = x := hw
      subst w
      exact JoinedIn.refl (Or.inl rfl)
    · rcases mem_iUnion.mp hw with ⟨z, hz⟩
      rcases mem_iUnion.mp hz with ⟨hzs, hwz⟩
      exact ((hpartpc z).joinedIn x (hxpart z) w hwz).mono
        (fun _ hp => Or.inr (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzs, hp⟩⟩))

/-- A relatively compact, path-connected finite square union around any given
compact subset. Every square center lies in a common path-connected subset. -/
theorem exists_pathConnected_square_neighborhood {U K : Set Plane}
    (hU : IsOpen U) (hpc : IsPathConnected U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ P : Set Plane, FiniteSquareUnion P ∧ IsPathConnected P ∧ IsOpen P ∧
      K ⊆ P ∧ IsCompact (closure P) ∧ closure P ⊆ U := by
  obtain ⟨T, hKT, hTU, hTc, hTpc⟩ := exists_compact_pathConnected_superset hU hpc hK hKU
  obtain ⟨s, hcenters, hTP, hcl, hclU⟩ := exists_finite_square_neighborhood hU hTc hTU
  let P := ⋃ q ∈ s, openSquare q.1 q.2
  refine ⟨P, ⟨s, fun q hq => (hcenters q hq).2, rfl⟩, ?_,
    isOpen_iUnion (fun q => isOpen_iUnion (fun _ => isOpen_openSquare q.1 q.2)),
    hKT.trans hTP, hcl, hclU⟩
  obtain ⟨x, hx⟩ := hTpc.nonempty
  refine ⟨x, hTP hx, fun y hy => ?_⟩
  rcases mem_iUnion.mp hy with ⟨q, hq⟩
  rcases mem_iUnion.mp hq with ⟨hqs, hyq⟩
  obtain ⟨hqT, hqr⟩ := hcenters q hqs
  exact ((hTpc.joinedIn x hx q.1 hqT).mono hTP).trans
    (((isPathConnected_openSquare q.1 hqr).joinedIn q.1
      (mem_openSquare_self _ hqr) y hyq).mono
      (fun _ hw => mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqs, hw⟩⟩))

/-- A cofinal supply of relatively compact open refinements can be made into
a nested exhaustion. This handles the sequence bookkeeping for Jordan polygons. -/
theorem exists_nested_exhaustion_of_compact_refinement {U : Set Plane} (hU : IsOpen U)
    (Good : Set Plane → Prop)
    (refineK : ∀ K : Set Plane, IsCompact K → K ⊆ U →
      ∃ P : Set Plane, Good P ∧ IsOpen P ∧ K ⊆ P ∧
        IsCompact (closure P) ∧ closure P ⊆ U) :
    ∃ P : ℕ → Set Plane, (∀ n, Good (P n) ∧ IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
      (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U := by
  classical
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (n : ℕ) : Set Plane := Subtype.val '' compactCovering U n
  have hKc (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hKcover (x : Plane) (hx : x ∈ U) : ∃ n, x ∈ K n := by
    let z : U := ⟨x, hx⟩
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp (iUnion_compactCovering U) z
    exact ⟨n, z, hn, rfl⟩
  let State := {P : Set Plane // Good P ∧ IsOpen P ∧
    IsCompact (closure P) ∧ closure P ⊆ U}
  have hex (n : ℕ) (L : Set Plane) (hL : IsCompact L) (hLU : L ⊆ U) :
      ∃ p : State, K n ∪ L ⊆ p.val := by
    obtain ⟨P, hG, hPo, hsub, hPc, hPU⟩ :=
      refineK (K n ∪ L) ((hKc n).union hL) (union_subset (hKU n) hLU)
    exact ⟨⟨P, hG, hPo, hPc, hPU⟩, hsub⟩
  let state : ℕ → State := Nat.rec (Classical.choose (hex 0 ∅ isCompact_empty (empty_subset U)))
    (fun n p => Classical.choose (hex (n + 1) (closure p.val) p.property.2.2.1 p.property.2.2.2))
  have hnest (n : ℕ) : K (n + 1) ∪ closure (state n).val ⊆ (state (n + 1)).val :=
    Classical.choose_spec (hex (n + 1) (closure (state n).val)
      (state n).property.2.2.1 (state n).property.2.2.2)
  refine ⟨fun n => (state n).val, fun n => ⟨(state n).property.1, (state n).property.2.1,
    (state n).property.2.2.1⟩, fun n => subset_union_right.trans (hnest n), ?_⟩
  apply subset_antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (state n).property.2.2.2 (subset_closure hn)
  · intro x hx
    obtain ⟨n, hn⟩ := hKcover x hx
    refine mem_iUnion.mpr ⟨n, ?_⟩
    cases n with
    | zero => exact (Classical.choose_spec (hex 0 ∅ isCompact_empty (empty_subset U))) (Or.inl hn)
    | succ n => exact hnest n (Or.inl hn)

/-- Every simply connected open domain has an inner exhaustion by
path-connected finite unions of open squares with compact closures. -/
theorem exists_nested_pathConnected_square_exhaustion {U : Set Plane}
    (hU : IsOpen U) (hs : OMA.S_mo_510489.IsSimplyConnected U) :
    ∃ P : ℕ → Set Plane, (∀ n, (FiniteSquareUnion (P n) ∧ IsPathConnected (P n)) ∧
      IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
      (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U := by
  apply exists_nested_exhaustion_of_compact_refinement hU
    (fun P => FiniteSquareUnion P ∧ IsPathConnected P)
  intro K hK hKU
  obtain ⟨P, hsquares, hpath, ho, hsub, hc, hCU⟩ :=
    exists_pathConnected_square_neighborhood hU (simplyConnected_of_registered hs).isPathConnected hK hKU
  exact ⟨P, ⟨hsquares, hpath⟩, ho, hsub, hc, hCU⟩

end Mo510489
end BundlePart007


/- Source module: Mo510489.BishopInput -/
section BundlePart008






/-!
# Quantitative inputs from the polygonal decomposition

The construction on the medial axis and the chord-arc-to-uniform-domain
theorem are external geometric inputs. This file states the required data
and proves their downstream Euclidean and length estimates.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology NNReal BigOperators InnerProductSpace
open OMA.S_mo_510489

/-- A bounded open domain with a simple, piecewise straight boundary.
Each partition segment is traversed by a continuous injective loop. -/
def JordanPolygon (P : Set Plane) : Prop :=
  IsOpen P ∧ Bornology.IsBounded P ∧ OMA.S_mo_510489.IsSimplyConnected P ∧
    ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧
      γ '' interval = frontier P ∧
      ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (γ (t i.castSucc)) (γ (t i.succ)))

/-- Each relatively compact connected square union can be surrounded by
a Jordan polygon with closure inside the domain. -/
def JordanEnclosure (U : Set Plane) : Prop :=
  ∀ W : Set Plane, FiniteSquareUnion W → IsPathConnected W →
    IsCompact (closure W) → closure W ⊆ U →
    ∃ P : Set Plane, JordanPolygon P ∧ closure W ⊆ P ∧
      IsCompact (closure P) ∧ closure P ⊆ U

/-- Jordan enclosure allows the sequence of polygons to be chosen nested. -/
theorem exists_nested_jordan_polygons_of_enclosure {U : Set Plane}
    (hU : IsOpen U) (hs : OMA.S_mo_510489.IsSimplyConnected U) (enclose : JordanEnclosure U) :
    ∃ P : ℕ → Set Plane, (∀ n, JordanPolygon (P n) ∧ IsOpen (P n) ∧
      IsCompact (closure (P n))) ∧ (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U := by
  apply exists_nested_exhaustion_of_compact_refinement hU JordanPolygon
  intro K hK hKU
  obtain ⟨W, hW, hWpc, _, hKW, hWc, hWU⟩ :=
    exists_pathConnected_square_neighborhood hU
      (simplyConnected_of_registered hs).isPathConnected hK hKU
  obtain ⟨P, hP, hWP, hPc, hPU⟩ := enclose W hW hWpc hWc hWU
  exact ⟨P, hP, hP.1, hKW.trans (subset_closure.trans hWP), hPc, hPU⟩

def cutInterior (γ : Curve) : Set Plane := γ '' Ioo 0 1

def cutsMeeting (K : Set Plane) (C : Set Curve) : Set Curve :=
  {γ ∈ C | (K ∩ cutInterior γ).Nonempty}

def cutUnion (C : Set Curve) : Set Plane := ⋃ γ ∈ C, cutInterior γ

/-- Crosscuts are separated on any region with a common interior ball radius. -/
def CutSeparation (P : Set Plane) (C : Set Curve) (b : ℝ) : Prop :=
  ∀ γ ∈ C, ∀ η ∈ C, γ ≠ η → ∀ x ∈ cutInterior γ, ∀ y ∈ cutInterior η,
    ∀ r > 0, ball x r ⊆ P → ball y r ⊆ P → b * r ≤ dist x y

/-- The Euclidean separation estimate from a hyperbolic lower bound and a
short-chord upper bound in an interior disk. The latter is the input from
hyperbolic density comparison. -/
theorem cutSeparation_of_shortChord {P : Set Plane} {C : Set Curve}
    {ρ : Plane → Plane → ℝ} {η : ℝ}
    (hsep : ∀ γ ∈ C, ∀ σ ∈ C, γ ≠ σ → ∀ x ∈ cutInterior γ,
      ∀ y ∈ cutInterior σ, η ≤ ρ x y)
    (hshort : ∀ (x y : Plane) (r : ℝ), 0 < r → ball x r ⊆ P →
      dist x y < r / 2 → ρ x y ≤ 4 * dist x y / r) :
    CutSeparation P C (min (1 / 2) (η / 4)) := by
  intro γ hγ σ hσ hne x hx y hy r hr hball _
  by_cases h : dist x y < r / 2
  · have hle := (hsep γ hγ σ hσ hne x hx y hy).trans (hshort x y r hr hball h)
    have hprod := (le_div_iff₀ hr).mp hle
    have hmin := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (η / 4)) hr.le
    linarith
  · have hmin := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (η / 4)) hr.le
    linarith [le_of_not_gt h]

/-- An arc-length-normalized cigar path satisfies the uniform path condition.
The hypotheses spell out the length and boundary clearance estimates. -/
theorem uniformPath_of_arclength_cigar {G : Set Plane} {A L : ℝ≥0} (hA : 0 < A)
    {x y : Plane} {γ : Curve} (hγ : IsPath G x y γ)
    (hlip : LipschitzOnWith L γ interval) (hL : (L : ℝ) ≤ (A : ℝ) * dist x y)
    (hcigar : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∉ G,
      (L : ℝ) * min t (1 - t) ≤ (A : ℝ) * dist (γ t) z) :
    UniformPath G A x y := by
  have hdist := hlip.dist_le_mul _ (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
    _ (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩)
  rw [hγ.2.2.1, hγ.2.2.2, Real.dist_eq, zero_sub, abs_neg, abs_one, mul_one] at hdist
  refine ⟨γ, hγ, hlip.weaken (by exact_mod_cast hL), fun t ht z hz => ?_⟩
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hp : 0 ≤ min t (1 - t) := le_min ht.1.le (sub_nonneg.mpr ht.2.le)
  calc
    dist x y / (A : ℝ) * min t (1 - t) =
        (dist x y * min t (1 - t)) / (A : ℝ) := by ring
    _ ≤ dist (γ t) z := (div_le_iff₀ hA').mpr
      ((mul_le_mul_of_nonneg_right hdist hp).trans (by simpa [mul_comm] using hcigar t ht z hz))

/-- Quantitative support-disk geometry in Bishop's construction. The projection
of the cut tangent on the support radius equals the normalized sine of
the angle between the two tangents. -/
def BishopSupportedCut (P : Set Plane) (γ : Curve) (M κ : ℝ) : Prop :=
  ∃ S : EuclideanGeometry.Sphere Plane,
    ball S.center S.radius ⊆ P ∧ γ 0 ∈ S ∧ γ 1 ∈ S ∧
    MapsTo γ (Ioo 0 1) (ball S.center S.radius) ∧
    (MapsTo γ interval (segment ℝ (γ 0) (γ 1)) ∨
      ∃ T : EuclideanGeometry.Sphere Plane, ∀ t ∈ interval, γ t ∈ T) ∧
    LengthLE γ (M * dist (γ 0) (γ 1)) ∧
    ∃ v : Plane, v ≠ 0 ∧ HasDerivWithinAt γ v interval 0 ∧
      κ * ‖v‖ * S.radius ≤ |⟪v, γ 0 - S.center⟫_ℝ|

/-- The finite-domain geometric theorem needed from Bishop and the quantitative
uniform-domain characterization. The polygon has finitely many sides; this
formulation only needs local finiteness of its cuts, derived from separation. -/
def BishopPolygonInput : Prop :=
  ∃ (A : ℝ≥0) (b M κ : ℝ), 1 ≤ A ∧ 0 < b ∧ 0 < M ∧ 0 < κ ∧
    ∀ P : Set Plane, JordanPolygon P →
      ∃ C : Set Curve, (∀ γ ∈ C, IsCrosscut P γ ∧ BishopSupportedCut P γ M κ) ∧
        CutSeparation P C b ∧
        ∀ x y, (∃ γ : Curve, IsPath (remainder P C) x y γ) →
          UniformPath (remainder P C) A x y

/-- The length-to-chord estimate gives an endpoint gap directly from the
three-point partition, even when the curve is a circular arc. -/
theorem endpoint_separation_of_length_bound {γ : Curve} {M δ t : ℝ} (ht : t ∈ Ioo 0 1)
    (hM : 0 < M) (hL : LengthLE γ (M * dist (γ 0) (γ 1)))
    (h₀ : δ ≤ dist (γ t) (γ 0)) (h₁ : δ ≤ dist (γ t) (γ 1)) :
    2 * δ / M ≤ dist (γ 0) (γ 1) := by
  let s : Fin 3 → ℝ := ![0, t, 1]
  have hmono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr (fun i => by
    fin_cases i
    · exact ht.1
    · exact ht.2)
  have hsum := hL 2 s hmono rfl rfl
  rw [Fin.sum_univ_two] at hsum
  change dist (γ 0) (γ t) + dist (γ t) (γ 1) ≤ _ at hsum
  rw [dist_comm (γ 0)] at hsum
  apply (div_le_iff₀ hM).mpr
  linarith

/-- A fixed compact set acquires a uniform interior ball radius in a nested
open exhaustion. This is independent of the geometry of the approximants. -/
theorem eventually_uniform_ball_clearance {U K : Set Plane} {P : ℕ → Set Plane}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hopen : ∀ n, IsOpen (P n)) (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ x ∈ K, ball x r ⊆ P n := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨r, hr, (eventually_subset_of_exhaustion hK.cthickening hsub hopen hmono hcover).mono ?_⟩
  exact fun _ hp _ hx => (ball_subset_thickening hx r).trans
    ((thickening_subset_cthickening r K).trans hp)

/-- A compact set meets a uniformly bounded number of separated cuts. The
bound is the number of balls in a fixed finite cover of the compact set. -/
theorem eventually_finite_cutsMeeting {U K : Set Plane} {P : ℕ → Set Plane}
    {C : ℕ → Set Curve} {b : ℝ} (hb : 0 < b)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hopen : ∀ n, IsOpen (P n)) (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n)
    (hsep : ∀ n, CutSeparation (P n) (C n) b) :
    ∃ N : ℕ, ∀ᶠ n in atTop, (cutsMeeting K (C n)).Finite ∧
      Nat.card (cutsMeeting K (C n)) ≤ N := by
  classical
  obtain ⟨r, hr, hball⟩ := eventually_uniform_ball_clearance hU hK hKU hopen hmono hcover
  have hbr : 0 < b * r := mul_pos hb hr
  let B (x : K) := ball x.val (b * r / 3)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by positivity)⟩)
  refine ⟨s.card, hball.mono fun n hn => ?_⟩
  let I := cutsMeeting K (C n)
  have hpoint (γ : I) : ∃ x ∈ K, x ∈ cutInterior γ.val := γ.property.2
  choose x hxK hxC using hpoint
  have hex (γ : I) : ∃ q : s, x γ ∈ B q.val := by
    rcases mem_iUnion.mp (hs (hxK γ)) with ⟨q, hq⟩
    rcases mem_iUnion.mp hq with ⟨hqs, hxq⟩
    exact ⟨⟨q, hqs⟩, hxq⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro γ σ he
    by_contra hne
    have hsep' := hsep n γ.val γ.property.1 σ.val σ.property.1
      (fun heq => hne (Subtype.ext heq)) (x γ) (hxC γ) (x σ) (hxC σ)
      r hr (hn _ (hxK γ)) (hn _ (hxK σ))
    have hγ := mem_ball.mp (hf γ)
    have hσ := mem_ball.mp (hf σ)
    rw [← he] at hσ
    have htri := dist_triangle_right (x γ) (x σ) (f γ).val.val
    linarith
  have : Finite I := Finite.of_injective f hinj
  exact ⟨Set.toFinite _, by simpa using Nat.card_le_card_of_injective f hinj⟩

end Mo510489
end BundlePart008


/- Source module: Mo510489.LimitCrosscuts -/
section BundlePart009



/-!
# Boundary behavior of limiting support disks and crosscuts
-/

namespace Mo510489

open Set Metric Filter
open scoped Topology
open OMA.S_mo_510489

/-- Strictly interior points of the limiting disk eventually lie in the
approximating disks. -/
theorem ball_subset_of_tendsto_support_disks {U : Set Plane}
    {centers : ℕ → Plane} {radii : ℕ → ℝ} {c : Plane} {r : ℝ}
    (hc : Tendsto centers atTop (𝓝 c)) (hr : Tendsto radii atTop (𝓝 r))
    (hU : ∀ᶠ n in atTop, ball (centers n) (radii n) ⊆ U) :
    ball c r ⊆ U := by
  intro z hz
  have hdist : Tendsto (fun n => dist z (centers n)) atTop (𝓝 (dist z c)) :=
    tendsto_const_nhds.dist hc
  exact ((hU.and (hdist.eventually_lt hr (mem_ball.mp hz))).mono
    (fun _ ⟨hsub, hn⟩ => hsub (mem_ball.mpr hn))).exists.choose_spec

/-- Limits of boundary points of a nested open exhaustion are on the original
boundary. Compact containment prevents a boundary point flowing into the interior. -/
theorem frontier_of_tendsto_exhaustion {U : Set Plane} {P : ℕ → Set Plane}
    (hU : IsOpen U) (hP : ∀ n, IsOpen (P n)) (hmono : Monotone P)
    (hcover : U ⊆ ⋃ n, P n) (hsub : ∀ n, P n ⊆ U)
    {points : ℕ → Plane} {a : Plane} (ha : Tendsto points atTop (𝓝 a))
    (hboundary : ∀ᶠ n in atTop, points n ∈ frontier (P n)) :
    a ∈ frontier U := by
  rw [frontier, hU.interior_eq]
  refine ⟨isClosed_closure.mem_of_tendsto ha (hboundary.mono fun n hn =>
    closure_mono (hsub n) (frontier_subset_closure hn)), ?_⟩
  intro haU
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU a haU
  have hclosed : closedBall a (ε / 2) ⊆ U := fun _ hz =>
    hεU (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith)))
  have hevent := eventually_subset_of_exhaustion (isCompact_closedBall a (ε / 2))
    hclosed hP hmono hcover
  have hnear : ∀ᶠ n in atTop, points n ∈ ball a (ε / 2) :=
    ha.eventually (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hfalse : ∀ᶠ _ in (atTop : Filter ℕ), False := by
    filter_upwards [hevent, hnear, hboundary] with n hclosedP hn hbd
    exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (hP n)) hbd)
      (hclosedP (ball_subset_closedBall hn))
  exact hfalse.exists.choose_spec

/-- A limiting arc inside a closed support disk is a crosscut when the
support circle touches the arc only at its two frontier endpoints. -/
theorem isCrosscut_of_limit_disk {U : Set Plane} {γ : Curve} {c : Plane} {r : ℝ}
    (hγ : ContinuousOn γ interval) (hinj : InjOn γ interval)
    (h0 : γ 0 ∈ frontier U) (h1 : γ 1 ∈ frontier U) (hball : ball c r ⊆ U)
    (hclosed : MapsTo γ interval (closedBall c r))
    (hcontact : ∀ t ∈ interval, γ t ∈ sphere c r → γ t = γ 0 ∨ γ t = γ 1) :
    IsCrosscut U γ := by
  refine ⟨hγ, hinj, h0, h1, fun t ht => hball (mem_ball.mpr ?_)⟩
  have ht' : t ∈ interval := mem_Icc_of_Ioo ht
  have hle := mem_closedBall.mp (hclosed ht')
  refine lt_of_le_of_ne hle (fun heq => ?_)
  rcases hcontact t ht' (mem_sphere.mpr heq) with h | h
  · exact (ne_of_gt ht.1) (hinj ht' ⟨le_rfl, zero_le_one⟩ h)
  · exact (ne_of_lt ht.2) (hinj ht' ⟨zero_le_one, le_rfl⟩ h)

/-- Two distinct circles in the plane with two shared endpoints have no
third point of contact, so a limiting circular arc is a crosscut. -/
theorem isCrosscut_of_limit_circular_arc {U : Set Plane} {γ : Curve}
    {S support : EuclideanGeometry.Sphere Plane} (hne : S ≠ support)
    (hγ : ContinuousOn γ interval) (hinj : InjOn γ interval)
    (h0 : γ 0 ∈ frontier U) (h1 : γ 1 ∈ frontier U)
    (hball : ball support.center support.radius ⊆ U)
    (hclosed : MapsTo γ interval (closedBall support.center support.radius))
    (hS : ∀ t ∈ interval, γ t ∈ S) (ha : γ 0 ∈ support) (hb : γ 1 ∈ support) :
    IsCrosscut U γ := by
  refine isCrosscut_of_limit_disk hγ hinj h0 h1 hball hclosed ?_
  have hmem0 : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  have hab : γ 0 ≠ γ 1 := fun h => zero_ne_one (hinj hmem0 hmem1 h)
  intro t ht htS
  exact EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (V := Plane) (by simp [Plane]) hne hab (hS 0 hmem0) (hS 1 hmem1) (hS t ht) ha hb htS

/-- A limiting straight segment is a crosscut since the open chord of a
Euclidean closed disk lies in its open interior. -/
theorem isCrosscut_of_limit_segment {U : Set Plane} {γ : Curve} {c : Plane} {r : ℝ}
    (hγ : ContinuousOn γ interval) (hinj : InjOn γ interval)
    (h0 : γ 0 ∈ frontier U) (h1 : γ 1 ∈ frontier U) (hball : ball c r ⊆ U)
    (ha : γ 0 ∈ closedBall c r) (hb : γ 1 ∈ closedBall c r)
    (hseg : MapsTo γ interval (segment ℝ (γ 0) (γ 1))) :
    IsCrosscut U γ := by
  have hmem0 : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  have hab : γ 0 ≠ γ 1 := fun h => zero_ne_one (hinj hmem0 hmem1 h)
  refine ⟨hγ, hinj, h0, h1, fun t ht => hball (openSegment_subset_ball_of_ne ha hb hab ?_)⟩
  have ht' : t ∈ interval := mem_Icc_of_Ioo ht
  have hs := hseg ht'
  rw [← insert_endpoints_openSegment] at hs
  rcases mem_insert_iff.mp hs with h | hs
  · exact ((ne_of_gt ht.1) (hinj ht' hmem0 h)).elim
  rcases mem_insert_iff.mp hs with h | hs
  · exact ((ne_of_lt ht.2) (hinj ht' hmem1 h)).elim
  · exact hs

end Mo510489
end BundlePart009


/- Source module: Mo510489.ArcParameters -/
section BundlePart010






/-!
# A parameter chart including both circular arcs and straight segments

The divided difference of the complex exponential fills in zero turn
continuously, so the uniform convergence argument includes straight limits.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate
open OMA.S_mo_510489

noncomputable section

/-- Initial point, initial velocity, total signed turn. -/
abbrev ArcParameters := ℂ × ℂ × ℝ

private theorem continuous_exp_dslope_zero : Continuous (dslope Complex.exp 0) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · exact continuousAt_dslope_same.mpr Complex.differentiable_exp.differentiableAt
  · exact (continuousAt_dslope_of_ne hz).mpr Complex.continuous_exp.continuousAt

def turningArc (p : ArcParameters) (t : ℝ) : ℂ :=
  p.1 + p.2.1 * (t : ℂ) * dslope Complex.exp 0 (((p.2.2 : ℂ) * Complex.I) * (t : ℂ))

@[simp] theorem turningArc_zero (p : ArcParameters) : turningArc p 0 = p.1 := by
  simp [turningArc]

@[simp] theorem turningArc_straight (a v : ℂ) (t : ℝ) :
    turningArc (a, v, 0) t = a + v * (t : ℂ) := by
  simp [turningArc, dslope_same, Complex.deriv_exp]

theorem turningArc_eq_exp {a v : ℂ} {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    turningArc (a, v, ω) t =
      a + (v / ((ω : ℂ) * Complex.I)) * (Complex.exp (((ω : ℂ) * Complex.I) * (t : ℂ)) - 1) := by
  by_cases ht : t = 0
  · subst t
    simp
  have hq : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [turningArc, dslope_of_ne _ (mul_ne_zero hq htc), slope_def_field,
    sub_zero, Complex.exp_zero]
  field_simp [hq, htc]

/-- A nonzero turn has a circular image with the explicit center and radius. -/
theorem turningArc_mem_circle {a v : ℂ} {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    turningArc (a, v, ω) t ∈
      sphere (a - v / ((ω : ℂ) * Complex.I)) ‖v / ((ω : ℂ) * Complex.I)‖ := by
  have h : turningArc (a, v, ω) t - (a - v / ((ω : ℂ) * Complex.I)) =
      (v / ((ω : ℂ) * Complex.I)) * Complex.exp (((ω : ℂ) * Complex.I) * (t : ℂ)) := by
    rw [turningArc_eq_exp hω]
    ring
  rw [mem_sphere, dist_eq_norm, h, norm_mul]
  rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem continuous_turningArc_eval :
    Continuous (fun q : ArcParameters × ℝ => turningArc q.1 q.2) := by
  unfold turningArc
  have harg : Continuous (fun q : ArcParameters × ℝ =>
      ((q.1.2.2 : ℂ) * Complex.I) * (q.2 : ℂ)) := by fun_prop
  exact continuous_fst.fst.add
    ((continuous_fst.snd.fst.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
      (continuous_exp_dslope_zero.comp harg))

theorem continuous_turningArc (p : ArcParameters) : Continuous (turningArc p) :=
  continuous_turningArc_eval.comp (continuous_const.prodMk continuous_id)

/-- A convergent sequence of arc parameters gives uniform convergence of arcs
on the closed unit interval, even when the limiting total turn is zero. -/
theorem turningArc_uniform_of_tendsto {p : ℕ → ArcParameters} {q : ArcParameters}
    (hp : Tendsto p atTop (𝓝 q)) :
    TendstoUniformlyOn (fun n => turningArc (p n)) (turningArc q) atTop interval := by
  let K := insert q (range p) ×ˢ interval
  have hc : IsCompact K := hp.isCompact_insert_range.prod isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous continuous_turningArc_eval.continuousOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [Metric.tendsto_nhds.mp hp δ hδ] with n hn s hs
  have hn' : dist (q, s) (p n, s) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm q]
    exact hn
  exact hclose (q, s) ⟨mem_insert _ _, hs⟩ (p n, s) ⟨mem_insert_of_mem _ (mem_range_self n), hs⟩ hn'

/-- Compact families of parameters give a uniformly convergent arc subsequence. -/
theorem exists_turningArc_subsequence {K : Set ArcParameters} (hK : IsCompact K)
    (p : ℕ → ArcParameters) (hp : ∀ n, p n ∈ K) :
    ∃ q ∈ K, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      TendstoUniformlyOn (fun n => turningArc (p (ns n))) (turningArc q) atTop interval := by
  obtain ⟨q, hq, ns, hns, hlim⟩ := hK.isSeqCompact hp
  exact ⟨q, hq, ns, hns, turningArc_uniform_of_tendsto hlim⟩

/-- No nonzero-velocity arc with turn strictly below a full rotation can
repeat a point of the closed unit interval. -/
theorem injOn_turningArc {a v : ℂ} {ω : ℝ} (hv : v ≠ 0) (hω : |ω| < 2 * Real.pi) :
    InjOn (turningArc (a, v, ω)) interval := by
  intro s hs t ht heq
  by_cases hw : ω = 0
  · subst ω
    rw [turningArc_straight, turningArc_straight, add_right_inj,
      mul_right_inj' hv] at heq
    exact_mod_cast heq
  have hq : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero
  rw [turningArc_eq_exp hw, turningArc_eq_exp hw, add_right_inj,
    mul_right_inj' (div_ne_zero hv hq), sub_left_inj] at heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hk' : ω * s = ω * t + (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hk
  have habs : |s - t| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hsmall : |ω * (s - t)| < 2 * Real.pi := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg ω) habs).trans_lt hω
  have hk0 : k = 0 := by
    by_contra hne
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have he : ω * (s - t) = (k : ℝ) * (2 * Real.pi) := by linarith only [hk']
    rw [he, abs_mul, abs_of_pos Real.two_pi_pos] at hsmall
    exact hsmall.not_ge (le_mul_of_one_le_left Real.two_pi_pos.le hkabs)
  rw [hk0, Int.cast_zero, zero_mul, add_zero, mul_right_inj' hw] at hk'
  exact hk'

/-- A full turn returns to its starting point. Distinct endpoints therefore
rule out either full-turn limit under a weak sweep bound. -/
theorem abs_turn_lt_of_endpoints_ne {a v : ℂ} {ω : ℝ} (hω : |ω| ≤ 2 * Real.pi)
    (hne : turningArc (a, v, ω) 0 ≠ turningArc (a, v, ω) 1) :
    |ω| < 2 * Real.pi := by
  by_contra! h
  have he : |ω| = 2 * Real.pi := hω.antisymm h
  have exp_full : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
  have hωne : ω ≠ 0 := by intro hz; simp [hz] at he
  have hperiod : Complex.exp ((ω : ℂ) * Complex.I) = 1 := by
    by_cases hp : 0 ≤ ω
    · rw [abs_of_nonneg hp] at he
      rw [he, exp_full]
    · rw [abs_of_neg (lt_of_not_ge hp)] at he
      rw [show ω = -(2 * Real.pi) by linarith only [he], Complex.ofReal_neg, neg_mul,
        Complex.exp_neg, exp_full, inv_one]
  exact hne (by rw [turningArc_zero, turningArc_eq_exp hωne]; simp [hperiod])

/-- The velocity at each point is the initial velocity rotated by the
corresponding fraction of the total turn. -/
theorem hasDerivAt_turningArc (p : ArcParameters) (t : ℝ) :
    HasDerivAt (turningArc p)
      (p.2.1 * Complex.exp (((p.2.2 : ℂ) * Complex.I) * (t : ℂ))) t := by
  rcases p with ⟨a, v, ω⟩
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
    exact (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  by_cases hw : ω = 0
  · subst ω
    rw [show turningArc (a, v, 0) = (fun s : ℝ => a + v * (s : ℂ)) from
      funext (turningArc_straight a v)]
    have h := (hc.const_mul v).const_add a
    rw [mul_one] at h
    change HasDerivAt _ (v * Complex.exp (((0 : ℝ) : ℂ) * Complex.I * (t : ℂ))) t
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    exact h
  · let q : ℂ := (ω : ℂ) * Complex.I
    have hq : q ≠ 0 := mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero
    have he : HasDerivAt (fun s : ℝ => Complex.exp (q * (s : ℂ)))
        (Complex.exp (q * (t : ℂ)) * q) t := by
      have h := hc.const_mul q
      rw [mul_one] at h
      exact (Complex.hasDerivAt_exp (q * (t : ℂ))).comp t h
    rw [show turningArc (a, v, ω) =
      (fun s : ℝ => a + (v / q) * (Complex.exp (q * (s : ℂ)) - 1)) from
      funext (turningArc_eq_exp hw)]
    change HasDerivAt _ (v * Complex.exp (q * (t : ℂ))) t
    have hderiv : v * Complex.exp (q * (t : ℂ)) =
        (v / q) * (Complex.exp (q * (t : ℂ)) * q) := by field_simp [hq]
    rw [hderiv]
    exact ((he.sub_const 1).const_mul (v / q)).const_add a

theorem turningArc_tangent_orthogonal_radius (v : ℂ) (ω : ℝ) :
    ⟪v, v / ((ω : ℂ) * Complex.I)⟫_ℝ = 0 := by
  rw [Complex.inner, div_mul_eq_mul_div, Complex.mul_conj]
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

/-- The arc in the exact Euclidean plane of the registered statement. -/
def planeTurningArc (p : ArcParameters) : Curve :=
  fun t => Complex.orthonormalBasisOneI.repr (turningArc p t)

theorem planeTurningArc_uniform_of_tendsto {p : ℕ → ArcParameters} {q : ArcParameters}
    (hp : Tendsto p atTop (𝓝 q)) :
    TendstoUniformlyOn (fun n => planeTurningArc (p n)) (planeTurningArc q) atTop interval := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact (Metric.tendstoUniformlyOn_iff.mp (turningArc_uniform_of_tendsto hp) ε hε).mono
    (fun n hn t ht => by simpa only [planeTurningArc,
      Complex.orthonormalBasisOneI.repr.isometry.dist_eq] using hn t ht)

/-- The closed-disk, endpoint and angle certificates imply that the arc is a
genuine crosscut. Endpoint separation excludes a zero velocity and a full turn;
the angle certificate excludes coincidence with the support circle. -/
theorem isCrosscut_planeTurningArc {U : Set Plane} {a v : ℂ} {ω κ : ℝ}
    {c : Plane} {r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hw : |ω| ≤ 2 * Real.pi)
    (hne : planeTurningArc (a, v, ω) 0 ≠ planeTurningArc (a, v, ω) 1)
    (h0 : planeTurningArc (a, v, ω) 0 ∈ frontier U)
    (h1 : planeTurningArc (a, v, ω) 1 ∈ frontier U)
    (hball : ball c r ⊆ U) (hclosed : MapsTo (planeTurningArc (a, v, ω)) interval (closedBall c r))
    (ha : planeTurningArc (a, v, ω) 0 ∈ sphere c r)
    (hb : planeTurningArc (a, v, ω) 1 ∈ sphere c r)
    (hangle : κ * ‖v‖ * r ≤
      |⟪Complex.orthonormalBasisOneI.repr v, planeTurningArc (a, v, ω) 0 - c⟫_ℝ|) :
    IsCrosscut U (planeTurningArc (a, v, ω)) := by
  let i := Complex.orthonormalBasisOneI.repr
  let p : ArcParameters := (a, v, ω)
  have hv : v ≠ 0 := by
    intro hz
    exact hne (by simp [planeTurningArc, turningArc, hz])
  have hne' : turningArc p 0 ≠ turningArc p 1 := fun h => hne (congrArg i h)
  have hturn := abs_turn_lt_of_endpoints_ne hw hne'
  have hc : ContinuousOn (planeTurningArc p) interval :=
    (i.continuous.comp (continuous_turningArc p)).continuousOn
  have hi : InjOn (planeTurningArc p) interval := fun _ hs _ ht h =>
    injOn_turningArc hv hturn hs ht (i.injective h)
  by_cases hw0 : ω = 0
  · subst ω
    refine isCrosscut_of_limit_segment hc hi h0 h1 hball
      (mem_closedBall.mpr (mem_sphere.mp ha).le) (mem_closedBall.mpr (mem_sphere.mp hb).le)
      (fun t ht => ?_)
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel _ _, ?_⟩
    have hs : v * (t : ℂ) = t • v := mul_comm _ _
    simp only [planeTurningArc, turningArc_straight, turningArc_zero, Complex.ofReal_one,
      mul_one, hs, map_add, map_smul]
    module
  · let S : EuclideanGeometry.Sphere Plane := ⟨c, r⟩
    let T : EuclideanGeometry.Sphere Plane :=
      ⟨i (a - v / ((ω : ℂ) * Complex.I)), ‖v / ((ω : ℂ) * Complex.I)‖⟩
    have hT (t : ℝ) : planeTurningArc p t ∈ T :=
      EuclideanGeometry.mem_sphere.mpr ((i.isometry.dist_eq _ _).trans
        (mem_sphere.mp (turningArc_mem_circle hw0 t)))
    have hTS : T ≠ S := by
      intro heq
      have he : i (a - v / ((ω : ℂ) * Complex.I)) = c :=
        congrArg EuclideanGeometry.Sphere.center heq
      have hvq : planeTurningArc p 0 - c = i (v / ((ω : ℂ) * Complex.I)) := by
        rw [← he]
        change i (turningArc p 0) - i _ = _
        rw [turningArc_zero, ← i.map_sub]
        congr 1
        dsimp [p]
        abel
      change κ * ‖v‖ * r ≤ |⟪i v, planeTurningArc p 0 - c⟫_ℝ| at hangle
      rw [hvq, i.inner_map_map, turningArc_tangent_orthogonal_radius, abs_zero] at hangle
      exact (mul_pos (mul_pos hκ (norm_pos_iff.mpr hv)) hr).not_ge hangle
    exact isCrosscut_of_limit_circular_arc hTS hc hi h0 h1 hball hclosed (fun t _ => hT t) ha hb

end

end Mo510489
end BundlePart010


/- Source module: Mo510489.LimitFamilies -/
section BundlePart011



/-!
# Assembling limits of local finite lists

Each level lists the cuts meeting a neighborhood after diagonal extraction.
There is no compatibility requirement on labels across different levels.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology NNReal
open OMA.S_mo_510489

private def fullCutImage (γ : Curve) : Set Plane := γ '' interval

private theorem isClosed_fullCutImage {γ : Curve} (hγ : ContinuousOn γ interval) :
    IsClosed (fullCutImage γ) :=
  (isCompact_Icc.image_of_continuousOn hγ).isClosed

private theorem mem_cutInterior_of_mem_fullCutImage {U : Set Plane} (hU : IsOpen U)
    {γ : Curve} (hγ : IsCrosscut U γ) {z : Plane} (hz : z ∈ U)
    (hfull : z ∈ fullCutImage γ) : z ∈ cutInterior γ := by
  obtain ⟨t, ht, rfl⟩ := hfull
  have hdisj := Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU)
  have h0 : t ≠ 0 := by rintro rfl; exact hdisj hγ.2.2.1 hz
  have h1 : t ≠ 1 := by rintro rfl; exact hdisj hγ.2.2.2.1 hz
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩, rfl⟩

/-- A limit of points lying frequently on uniformly convergent compact arcs
belongs to the full image of the limiting arc. -/
private theorem mem_fullCutImage_of_uniform_limit {ι : Type*} {l : Filter ι}
    {F : ι → Curve} {γ : Curve} (hu : TendstoUniformlyOn F γ l interval)
    (hγ : ContinuousOn γ interval) {p : ι → Plane} {z : Plane}
    (hp : Tendsto p l (𝓝 z)) (hmem : ∃ᶠ n in l, p n ∈ fullCutImage (F n)) :
    z ∈ fullCutImage γ := by
  rw [← (isClosed_fullCutImage hγ).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have he := Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (by positivity)
  have hn := Metric.tendsto_nhds.mp hp (ε / 2) (by positivity)
  obtain ⟨n, ⟨t, ht, hpt⟩, hclose, hnear⟩ := (hmem.and_eventually (he.and hn)).exists
  refine ⟨γ t, ⟨t, ht, rfl⟩, ?_⟩
  have h₁ := hclose t ht
  have h₂ := dist_triangle (γ t) (p n) z
  rw [hpt] at h₁
  rw [dist_comm z]
  linarith

/-- Precomposition by an index map tending to the original filter preserves
uniform convergence of the parametrized curves. -/
theorem cut_uniform_after_tendsto {ι ι' : Type*} {l : Filter ι} {l' : Filter ι'}
    {F : ι → Curve} {γ : Curve} (hu : TendstoUniformlyOn F γ l interval)
    {ns : ι' → ι} (hn : Tendsto ns l' l) : TendstoUniformlyOn (F ∘ ns) γ l' interval :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    hn.eventually (Metric.tendstoUniformlyOn_iff.mp hu ε hε)

/-- Repeated equality of approximating geometric images forces equality of
the limiting geometric images, even for unrelated parameterizations. -/
private theorem fullCutImage_eq_of_frequently_eq {F G : ℕ → Curve} {γ σ : Curve}
    (hF : TendstoUniformlyOn F γ atTop interval) (hG : TendstoUniformlyOn G σ atTop interval)
    (hγ : ContinuousOn γ interval) (hσ : ContinuousOn σ interval)
    (heq : ∃ᶠ n in atTop, fullCutImage (F n) = fullCutImage (G n)) :
    fullCutImage γ = fullCutImage σ := by
  apply subset_antisymm
  · rintro z ⟨t, ht, rfl⟩
    exact mem_fullCutImage_of_uniform_limit hG hσ (hF.tendsto_at ht)
      (heq.mono fun n hn => hn ▸ mem_image_of_mem (F n) ht)
  · rintro z ⟨t, ht, rfl⟩
    exact mem_fullCutImage_of_uniform_limit hF hγ (hG.tendsto_at ht)
      (heq.mono fun n hn => hn.symm ▸ mem_image_of_mem (G n) ht)

/-- This data records the output of diagonal extraction, on the common
subsequence. The lists only have to cover each compact level eventually. -/
structure ConvergentCutLists (U : Set Plane) (C : ℕ → Set Curve) where
  region : ℕ → Set Plane
  neighborhood : ∀ z ∈ U, ∃ j, region j ∈ 𝓝 z
  count : ℕ → ℕ
  approx : (j : ℕ) → Fin (count j) → ℕ → Curve
  limit : (j : ℕ) → Fin (count j) → Curve
  valid : ∀ j i, IsCrosscut U (limit j i)
  convergence : ∀ j i, TendstoUniformlyOn (approx j i) (limit j i) atTop interval
  members : ∀ j, ∀ᶠ n in atTop, ∀ i, approx j i n ∈ C n
  complete : ∀ j, ∀ᶠ n in atTop, cutsMeeting (region j) (C n) ⊆ range (fun i => approx j i n)

namespace ConvergentCutLists

variable {U : Set Plane} {C : ℕ → Set Curve}

private def limitAt (L : ConvergentCutLists U C) (k : Σ j, Fin (L.count j)) : Curve :=
  L.limit k.1 k.2

private def limitImages (L : ConvergentCutLists U C) : Set (Set Plane) :=
  range (fullCutImage ∘ L.limitAt)

private noncomputable def chosenCut (L : ConvergentCutLists U C) (S : L.limitImages) : Curve :=
  L.limitAt (Classical.choose S.property)

private theorem fullCutImage_chosenCut (L : ConvergentCutLists U C) (S : L.limitImages) :
    fullCutImage (L.chosenCut S) = S.val := Classical.choose_spec S.property

/-- Retain one parameterization for each full geometric image. -/
noncomputable def cutFamily (L : ConvergentCutLists U C) : Set Curve :=
  range L.chosenCut

private theorem cutFamily_valid (L : ConvergentCutLists U C) (γ : Curve)
    (hγ : γ ∈ L.cutFamily) : IsCrosscut U γ := by
  obtain ⟨S, rfl⟩ := hγ
  exact L.valid _ _

private theorem image_inj (L : ConvergentCutLists U C) :
    InjOn fullCutImage L.cutFamily := by
  rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ h
  rw [L.fullCutImage_chosenCut, L.fullCutImage_chosenCut] at h
  exact congrArg L.chosenCut (Subtype.ext h)

private theorem exists_representative (L : ConvergentCutLists U C) (j : ℕ) (i : Fin (L.count j)) :
    ∃ γ ∈ L.cutFamily, fullCutImage (L.limit j i) = fullCutImage γ := by
  let S : L.limitImages := ⟨fullCutImage (L.limit j i), ⟨⟨j, i⟩, rfl⟩⟩
  exact ⟨L.chosenCut S, mem_range_self S, (L.fullCutImage_chosenCut S).symm⟩

/-- L1. The limit of points of the approximating cuts in the open domain
belongs to one of the finite list limits at a level containing a neighborhood. -/
theorem noStrayCutLimits (L : ConvergentCutLists U C) (hU : IsOpen U) :
    NoStrayCutLimits U (cutUnion L.cutFamily) (fun n => cutUnion (C n)) := by
  intro ns hns points z hpoints hp hz
  obtain ⟨j, hj⟩ := L.neighborhood z hz
  have he : ∀ᶠ n in atTop, ∃ i : Fin (L.count j),
      points n ∈ fullCutImage (L.approx j i (ns n)) := by
    filter_upwards [hp.eventually hj, hns.tendsto_atTop.eventually (L.complete j)] with n hk hcomplete
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp (hpoints n)
    obtain ⟨hc, hpγ⟩ := mem_iUnion.mp hγ
    obtain ⟨i, hi⟩ := hcomplete (show γ ∈ cutsMeeting (L.region j) (C (ns n)) from
      ⟨hc, points n, hk, hpγ⟩)
    change L.approx j i (ns n) = γ at hi
    refine ⟨i, ?_⟩
    rw [hi]
    obtain ⟨t, ht, hpt⟩ := hpγ
    exact ⟨t, mem_Icc_of_Ioo ht, hpt⟩
  obtain ⟨i, hi⟩ := frequently_exists.mp he.frequently
  have hfull := mem_fullCutImage_of_uniform_limit
    (cut_uniform_after_tendsto (L.convergence j i) hns.tendsto_atTop) (L.valid j i).1 hp hi
  obtain ⟨γ, hγ, himg⟩ := L.exists_representative j i
  exact mem_iUnion.mpr ⟨γ, mem_iUnion.mpr
    ⟨hγ, mem_cutInterior_of_mem_fullCutImage hU (L.cutFamily_valid γ hγ) hz (himg ▸ hfull)⟩⟩

/-- L2. Fix the same interior parameter in a representing convergent list. -/
theorem recover_cutPoints (L : ConvergentCutLists U C) :
    ∀ z ∈ cutUnion L.cutFamily, ∃ p : ℕ → Plane,
      (∀ᶠ n in atTop, p n ∈ cutUnion (C n)) ∧ Tendsto p atTop (𝓝 z) := by
  intro z hz
  obtain ⟨γ, hγ⟩ := mem_iUnion.mp hz
  obtain ⟨⟨S, rfl⟩, t, ht, rfl⟩ := mem_iUnion.mp hγ
  let k : Σ j, Fin (L.count j) := Classical.choose S.property
  exact ⟨fun n => L.approx k.1 k.2 n t, (L.members k.1).mono fun n hn =>
    mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hn k.2, mem_image_of_mem _ ht⟩⟩,
    (L.convergence k.1 k.2).tendsto_at (mem_Icc_of_Ioo ht)⟩

private theorem cutImage_in_finite_list (L : ConvergentCutLists U C) (j : ℕ)
    {γ : Curve} (hγ : γ ∈ L.cutFamily) {z : Plane} (hz : z ∈ cutInterior γ)
    (hjn : L.region j ∈ 𝓝 z) :
    fullCutImage γ ∈ range (fun i => fullCutImage (L.limit j i)) := by
  obtain ⟨S, rfl⟩ := hγ
  obtain ⟨t, ht, rfl⟩ := hz
  let k : Σ j, Fin (L.count j) := Classical.choose S.property
  have htend := (L.convergence k.1 k.2).tendsto_at (mem_Icc_of_Ioo ht)
  have he : ∀ᶠ n in atTop, ∃ i : Fin (L.count j), L.approx j i n = L.approx k.1 k.2 n := by
    filter_upwards [htend.eventually hjn, L.members k.1, L.complete j] with n hnear hmem hcomp
    exact hcomp (show L.approx k.1 k.2 n ∈ cutsMeeting (L.region j) (C n) from
      ⟨hmem k.2, L.approx k.1 k.2 n t, hnear, mem_image_of_mem _ ht⟩)
  obtain ⟨i, hi⟩ := frequently_exists.mp he.frequently
  exact ⟨i, fullCutImage_eq_of_frequently_eq (L.convergence j i) (L.convergence k.1 k.2)
    (L.valid j i).1 (L.valid k.1 k.2).1 (hi.mono (fun _ h => congrArg fullCutImage h))⟩

/-- A neighborhood meets only the images belonging to its finite level list. -/
theorem locallyFinite_cutFamily (L : ConvergentCutLists U C) :
    LocallyFinite (fun γ : L.cutFamily =>
      (Subtype.val : U → Plane) ⁻¹' cutInterior γ.val) := by
  intro z
  obtain ⟨j, hj⟩ := L.neighborhood z.val z.property
  let V := (Subtype.val : U → Plane) ⁻¹' interior (L.region j)
  refine ⟨V, continuous_subtype_val.continuousAt.preimage_mem_nhds
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hj)), ?_⟩
  let f (γ : L.cutFamily) := fullCutImage γ.val
  have hf : Function.Injective f := fun γ σ h =>
    Subtype.ext (L.image_inj γ.property σ.property h)
  have hfinite : (range (fun i : Fin (L.count j) => fullCutImage (L.limit j i))).Finite :=
    finite_range _
  apply (hfinite.preimage hf.injOn).subset
  rintro γ ⟨p, hpγ, hpV⟩
  exact L.cutImage_in_finite_list j γ.property hpγ (mem_interior_iff_mem_nhds.mp hpV)

/-- The separation constant passes to the limiting family. Smaller disks
give compact neighborhoods inside the exhaustion even when the given
open disks reach all the way to the boundary. -/
theorem cutFamily_separation (L : ConvergentCutLists U C) {P : ℕ → Set Plane}
    {b : ℝ} (hb : 0 < b) (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n)
    (hP : ∀ n, IsOpen (P n)) (hsep : ∀ n, CutSeparation (P n) (C n) b) :
    CutSeparation U L.cutFamily b := by
  rintro γ ⟨S, rfl⟩ σ ⟨T, rfl⟩ hne x ⟨s, hs, rfl⟩ y ⟨t, ht, rfl⟩ r hr hballx hbally
  let k : Σ j, Fin (L.count j) := Classical.choose S.property
  let m : Σ j, Fin (L.count j) := Classical.choose T.property
  have hnot : ∀ᶠ n in atTop, L.approx k.1 k.2 n ≠ L.approx m.1 m.2 n := by
    by_contra h
    have heq : ∃ᶠ n in atTop, L.approx k.1 k.2 n = L.approx m.1 m.2 n := by
      simpa only [Filter.Frequently, not_not] using h
    have himg := fullCutImage_eq_of_frequently_eq (L.convergence k.1 k.2)
      (L.convergence m.1 m.2) (L.valid k.1 k.2).1 (L.valid m.1 m.2).1
      (heq.mono fun _ e => congrArg fullCutImage e)
    exact hne (L.image_inj (mem_range_self S) (mem_range_self T) himg)
  have hl := (L.convergence k.1 k.2).tendsto_at (mem_Icc_of_Ioo hs)
  have hm := (L.convergence m.1 m.2).tendsto_at (mem_Icc_of_Ioo ht)
  by_contra! h
  let d := dist (L.chosenCut S s) (L.chosenCut T t)
  have hd : d < b * r := h
  let ρ := (d / b + r) / 2
  have hd' : d / b < r := (div_lt_iff₀ hb).mpr (by simpa [mul_comm] using hd)
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [div_nonneg (show 0 ≤ d from dist_nonneg) hb.le]
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hstay {u : ℕ → Plane} {z : Plane} (hu : Tendsto u atTop (𝓝 z))
      (hz : ball z r ⊆ U) : ∀ᶠ n in atTop, ball (u n) ρ ⊆ P n := by
    let R := (r + ρ) / 2
    have hR : R < r := by dsimp [R]; linarith
    have hδ : 0 < R - ρ := by dsimp [R]; linarith
    have hc : closedBall z R ⊆ U := fun w hw =>
      hz (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt hR))
    have hK := eventually_subset_of_exhaustion (isCompact_closedBall z R) hc hP hmono hcover
    filter_upwards [hK, Metric.tendsto_nhds.mp hu _ hδ] with n hPn hun
    intro w hw
    apply hPn
    rw [mem_closedBall]
    have hdist := dist_triangle w (u n) z
    have hw' := mem_ball.mp hw
    linarith
  have he : ∀ᶠ n in atTop, b * ρ ≤ dist (L.approx k.1 k.2 n s) (L.approx m.1 m.2 n t) := by
    filter_upwards [hnot, L.members k.1, L.members m.1, hstay hl hballx, hstay hm hbally]
      with n hne' hkl hml hnl hnm
    exact hsep n _ (hkl k.2) _ (hml m.2) hne' _ (mem_image_of_mem _ hs)
      _ (mem_image_of_mem _ ht) ρ hρ hnl hnm
  have hlim : b * ρ ≤ d := ge_of_tendsto (hl.dist hm) he
  have hρd : d / b < ρ := by dsimp [ρ]; linarith
  exact (not_lt_of_ge hlim) (by simpa [mul_comm] using (div_lt_iff₀ hb).mp hρd)

/-- Separation on interior disks makes the limiting cuts disjoint. -/
theorem cutFamily_disjoint (L : ConvergentCutLists U C) {P : ℕ → Set Plane}
    {b : ℝ} (hb : 0 < b) (hU : IsOpen U) (hP : ∀ n, IsOpen (P n))
    (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n) (hsep : ∀ n, CutSeparation (P n) (C n) b) :
    ∀ γ ∈ L.cutFamily, ∀ σ ∈ L.cutFamily, γ ≠ σ → Disjoint (cutInterior γ) (cutInterior σ) := by
  intro γ hγ σ hσ hne
  apply disjoint_left.mpr
  intro z hzγ hzσ
  obtain ⟨t, ht, rfl⟩ := hzγ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (γ t) ((L.cutFamily_valid γ hγ).2.2.2.2 ht)
  have h := L.cutFamily_separation hb hmono hcover hP hsep γ hγ σ hσ hne
    _ (mem_image_of_mem γ ht) _ hzσ r hr hball hball
  rw [dist_self] at h
  exact (mul_pos hb hr).not_ge h

/-- With the convergent lists supplied, the registered decomposition follows.
This uses L1, L2, and the normalized paths from the same cut families. -/
theorem decomposes (L : ConvergentCutLists U C) {P : ℕ → Set Plane}
    {b : ℝ} {A : ℝ≥0} (hb : 0 < b) (hA : 0 < A) (hU : IsOpen U)
    (hP : ∀ n, IsOpen (P n)) (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n)
    (hsub : ∀ n, P n ⊆ U) (hsep : ∀ n, CutSeparation (P n) (C n) b)
    (hpath : ∀ n x y, (∃ γ : Curve, IsPath (remainder (P n) (C n)) x y γ) →
      UniformPath (remainder (P n) (C n)) A x y) : Decomposes U (A : ℝ) :=
  decomposes_of_cut_exhaustion hA hU L.cutFamily_valid
    (L.cutFamily_disjoint hb hU hP hmono hcover hsep) L.locallyFinite_cutFamily
    hP hmono hcover hsub (L.noStrayCutLimits hU) L.recover_cutPoints hpath

end ConvergentCutLists

end Mo510489
end BundlePart011


/- Source module: Mo510489.DiagonalCuts -/
section BundlePart012


/-!
# Diagonal extraction of cut lists

Single-level extraction is the compactness input. A diagonal subsequence keeps
every resulting list and does not require consistent numbering across levels.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology
open OMA.S_mo_510489

/-- Eventual enumeration of the cuts meeting one compact level, with valid
uniform limits for every enumerated curve. -/
structure ConvergentCutLevel (U K : Set Plane) (C : ℕ → Set Curve) where
  count : ℕ
  approx : Fin count → ℕ → Curve
  limit : Fin count → Curve
  valid : ∀ i, IsCrosscut U (limit i)
  convergence : ∀ i, TendstoUniformlyOn (approx i) (limit i) atTop interval
  members : ∀ᶠ n in atTop, ∀ i, approx i n ∈ C n
  complete : ∀ᶠ n in atTop, cutsMeeting K (C n) ⊆ range (fun i => approx i n)

private theorem extract_finite_cut_sequences {U : Set Plane} {m : ℕ}
    (F : Fin m → ℕ → Curve)
    (extract : ∀ (i : Fin m) (ns : ℕ → ℕ), StrictMono ns →
      ∃ (sub : ℕ → ℕ) (γ : Curve), StrictMono sub ∧ IsCrosscut U γ ∧
        TendstoUniformlyOn (F i ∘ ns ∘ sub) γ atTop interval) :
    ∃ (d : ℕ → ℕ) (Γ : Fin m → Curve), StrictMono d ∧
      ∀ i, IsCrosscut U (Γ i) ∧ TendstoUniformlyOn (F i ∘ d) (Γ i) atTop interval := by
  induction m with
  | zero => exact ⟨id, Fin.elim0, strictMono_id, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨ns, Γ, hns, hΓ⟩ := ih (fun i => F i.succ) (fun i => extract i.succ)
    obtain ⟨sub, γ, hsub, hγ, hlim⟩ := extract 0 ns hns
    refine ⟨ns ∘ sub, Fin.cases γ Γ, hns.comp hsub, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hγ, hlim⟩
    · exact ⟨(hΓ j).1, cut_uniform_after_tendsto (hΓ j).2 hsub.tendsto_atTop⟩

/-- Local capacity and compactness of individual cuts suffice to extract one
finite list. First make its cardinality constant, then extract each entry. -/
theorem exists_convergentCutLevel_of_singleCut_compactness {U K : Set Plane}
    {C : ℕ → Set Curve}
    (hcount : ∃ N : ℕ, ∀ᶠ n in atTop, (cutsMeeting K (C n)).Finite ∧
      Nat.card (cutsMeeting K (C n)) ≤ N)
    (single : ∀ (ns : ℕ → ℕ), StrictMono ns → ∀ f : ℕ → Curve,
      (∀ n, f n ∈ cutsMeeting K (C (ns n))) →
      ∃ (sub : ℕ → ℕ) (γ : Curve), StrictMono sub ∧ IsCrosscut U γ ∧
        TendstoUniformlyOn (f ∘ sub) γ atTop interval)
    (ns : ℕ → ℕ) (hns : StrictMono ns) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ Nonempty (ConvergentCutLevel U K (C ∘ ns ∘ sub)) := by
  classical
  obtain ⟨N, hN⟩ := hcount
  have he : ∀ᶠ n in atTop, ∃ k : Fin (N + 1),
      (cutsMeeting K (C (ns n))).Finite ∧ Nat.card (cutsMeeting K (C (ns n))) = k.val :=
    (hns.tendsto_atTop.eventually hN).mono (fun _ ⟨hfin, hcard⟩ =>
      ⟨⟨_, Nat.lt_succ_of_le hcard⟩, hfin, rfl⟩)
  obtain ⟨k, hk⟩ := frequently_exists.mp he.frequently
  obtain ⟨fix, hfix, hfixed⟩ := extraction_of_frequently_atTop hk
  let hit (n : ℕ) := cutsMeeting K (C (ns (fix n)))
  let enumerate (n : ℕ) : Fin k.val ≃ hit n := by
    letI : Finite (hit n) := (hfixed n).1
    letI : Fintype (hit n) := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq
      (by rw [← Nat.card_eq_fintype_card]; exact (hfixed n).2)).symm
  let F (i : Fin k.val) (n : ℕ) : Curve := (enumerate n i).val
  have hsingle (i : Fin k.val) (ss : ℕ → ℕ) (hss : StrictMono ss) :
      ∃ (sub : ℕ → ℕ) (γ : Curve), StrictMono sub ∧ IsCrosscut U γ ∧
        TendstoUniformlyOn (F i ∘ ss ∘ sub) γ atTop interval :=
    single (ns ∘ fix ∘ ss) (hns.comp (hfix.comp hss)) (F i ∘ ss)
      (fun n => (enumerate (ss n) i).property)
  obtain ⟨d, Γ, hd, hΓ⟩ := extract_finite_cut_sequences F hsingle
  refine ⟨fix ∘ d, hfix.comp hd, ⟨{
    count := k.val
    approx := fun i n => F i (d n)
    limit := Γ
    valid := fun i => (hΓ i).1
    convergence := fun i => (hΓ i).2
    members := Eventually.of_forall (fun n i => (enumerate (d n) i).property.1)
    complete := Eventually.of_forall (fun n γ hγ => ?_) }⟩⟩
  obtain ⟨i, hi⟩ := (enumerate (d n)).surjective ⟨γ, hγ⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- Starting from any subsequence, if each individual level admits a further
subsequence with convergent lists, all levels can be handled simultaneously. -/
theorem exists_convergentCutLists_of_level_extraction {U : Set Plane}
    {C : ℕ → Set Curve} (K : ℕ → Set Plane) (hK : ∀ z ∈ U, ∃ j, K j ∈ 𝓝 z)
    (extract : ∀ (j : ℕ) (ns : ℕ → ℕ), StrictMono ns →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        Nonempty (ConvergentCutLevel U (K j) (C ∘ ns ∘ sub))) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ Nonempty (ConvergentCutLists U (C ∘ d)) := by
  classical
  choose sub hsub data using extract
  let Seq := {ns : ℕ → ℕ // StrictMono ns}
  let row : ℕ → Seq := Nat.rec ⟨id, strictMono_id⟩
    (fun j a => ⟨a.val ∘ sub j a.val a.property, a.property.comp (hsub j a.val a.property)⟩)
  let next (j : ℕ) := sub j (row j).val (row j).property
  have next_mono (j : ℕ) : StrictMono (next j) := hsub j (row j).val (row j).property
  have row_step (j n : ℕ) : (row (j + 1)).val n = (row j).val (next j n) := rfl
  let d (n : ℕ) := (row (n + 1)).val n
  have hd : StrictMono d := strictMono_nat_of_lt_succ fun n => by
    change (row (n + 1)).val n < (row (n + 1 + 1)).val (n + 1)
    rw [row_step]
    exact (row (n + 1)).property ((Nat.lt_succ_self n).trans_le ((next_mono (n + 1)).id_le (n + 1)))
  have factor {i j : ℕ} (hij : i ≤ j) (n : ℕ) :
      ∃ m, n ≤ m ∧ (row j).val n = (row i).val m := by
    induction hij generalizing n with
    | refl => exact ⟨n, le_rfl, rfl⟩
    | @step j hij ih =>
      obtain ⟨m, hm, he⟩ := ih (next j n)
      exact ⟨m, ((next_mono j).id_le n).trans hm, (row_step j n).trans he⟩
  let back (j n : ℕ) : ℕ := if h : j ≤ n then
    Classical.choose (factor (Nat.succ_le_succ h) n) else 0
  have back_spec (j n : ℕ) (h : j ≤ n) :
      n ≤ back j n ∧ d n = (row (j + 1)).val (back j n) := by
    dsimp only [back]
    rw [dif_pos h]
    exact Classical.choose_spec (factor (Nat.succ_le_succ h) n)
  have back_tendsto (j : ℕ) : Tendsto (back j) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop j, eventually_ge_atTop b] with n hj hb
    exact hb.trans (back_spec j n hj).1
  let level (j : ℕ) : ConvergentCutLevel U (K j) (C ∘ (row (j + 1)).val) :=
    (data j (row j).val (row j).property).some
  refine ⟨d, hd, ⟨{
    region := K
    neighborhood := hK
    count := fun j => (level j).count
    approx := fun j i n => (level j).approx i (back j n)
    limit := fun j => (level j).limit
    valid := fun j => (level j).valid
    convergence := fun j i => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (back_tendsto j).eventually
        (Metric.tendstoUniformlyOn_iff.mp ((level j).convergence i) ε hε)
    members := ?_
    complete := ?_ }⟩⟩
  · intro j
    filter_upwards [eventually_ge_atTop j, (back_tendsto j).eventually (level j).members]
      with n hj hm
    intro i
    change (level j).approx i (back j n) ∈ C (d n)
    rw [(back_spec j n hj).2]
    exact hm i
  · intro j
    filter_upwards [eventually_ge_atTop j, (back_tendsto j).eventually (level j).complete]
      with n hj hc
    change cutsMeeting (K j) (C (d n)) ⊆ range (fun i => (level j).approx i (back j n))
    rw [(back_spec j n hj).2]
    exact hc

/-- Local compactness of the parametrized cuts at each level of an exhaustion. -/
def SingleCutCompactness (U : Set Plane) (P : ℕ → Set Plane) (C : ℕ → Set Curve) : Prop :=
  ∀ (j : ℕ) (ns : ℕ → ℕ), StrictMono ns → ∀ f : ℕ → Curve,
    (∀ n, f n ∈ cutsMeeting (closure (P j)) (C (ns n))) →
    ∃ (sub : ℕ → ℕ) (γ : Curve), StrictMono sub ∧ IsCrosscut U γ ∧
      TendstoUniformlyOn (f ∘ sub) γ atTop interval

/-- Given a nested open exhaustion, uniform quantitative cut estimates and
geometric compactness of individual cuts suffice for the entire limit proof. -/
theorem decomposes_of_singleCut_compactness {U : Set Plane} {P : ℕ → Set Plane}
    {C : ℕ → Set Curve} {A : NNReal} {b : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hU : IsOpen U) (hP : ∀ n, IsOpen (P n))
    (hcompact : ∀ n, IsCompact (closure (P n)))
    (hnested : ∀ n, closure (P n) ⊆ P (n + 1)) (hUnion : (⋃ n, P n) = U)
    (hsep : ∀ n, CutSeparation (P n) (C n) b)
    (hpath : ∀ n x y, (∃ γ : Curve, IsPath (remainder (P n) (C n)) x y γ) →
      UniformPath (remainder (P n) (C n)) A x y)
    (single : SingleCutCompactness U P C) :
    Decomposes U (A : ℝ) := by
  have hmono : Monotone P := monotone_nat_of_le_succ fun n => subset_closure.trans (hnested n)
  have hsub (n : ℕ) : P n ⊆ U := hUnion ▸ subset_iUnion P n
  have hcover : U ⊆ ⋃ n, P n := hUnion.ge
  have hn (z : Plane) (hz : z ∈ U) : ∃ j, closure (P j) ∈ 𝓝 z := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hz)
    exact ⟨j, mem_of_superset ((hP j).mem_nhds hj) subset_closure⟩
  have hextract (j : ℕ) := exists_convergentCutLevel_of_singleCut_compactness
    (eventually_finite_cutsMeeting hb hU (hcompact j) ((hnested j).trans (hsub (j + 1)))
      hP hmono hcover hsep) (single j)
  obtain ⟨d, hd, ⟨L⟩⟩ := exists_convergentCutLists_of_level_extraction
    (fun j => closure (P j)) hn hextract
  have hdcover : U ⊆ ⋃ n, P (d n) := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hz)
    exact mem_iUnion.mpr ⟨j, hmono (hd.id_le j) hj⟩
  exact L.decomposes hb hA hU (fun n => hP (d n)) (hmono.comp hd.monotone)
    hdcover (fun n => hsub (d n)) (fun n => hsep (d n)) (fun n => hpath (d n))

/-- The remaining geometric inputs imply the exact registered proposition. -/
theorem crosscutDecomposition_of_polygon_inputs
    (enclosure : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      ComplementMeetsOpenHalfPlanes U → JordanEnclosure U)
    (bishop : BishopPolygonInput)
    (arcCompactness : ∀ (U : Set Plane) (P : ℕ → Set Plane) (C : ℕ → Set Curve)
      (M κ : ℝ), IsOpen U → ComplementMeetsOpenHalfPlanes U → 0 < M → 0 < κ →
      (∀ n, IsOpen (P n) ∧ IsCompact (closure (P n))) →
      (∀ n, closure (P n) ⊆ P (n + 1)) → (⋃ n, P n) = U →
      (∀ n, ∀ γ ∈ C n, IsCrosscut (P n) γ ∧ BishopSupportedCut (P n) γ M κ) →
      SingleCutCompactness U P C) :
    CrosscutDecomposition := by
  obtain ⟨A, b, M, κ, hA, hb, hM, hκ, finiteBishop⟩ := bishop
  apply crosscutDecomposition_of_halfPlane_restriction (A : ℝ) (by exact_mod_cast hA)
  intro U hU hs hhalf
  obtain ⟨P, hP, hnext, hUnion⟩ :=
    exists_nested_jordan_polygons_of_enclosure hU hs (enclosure U hU hs hhalf)
  choose C hcut hsep hpath using fun n => finiteBishop (P n) (hP n).1
  have hpoc (n : ℕ) := (hP n).2
  exact decomposes_of_singleCut_compactness (zero_lt_one.trans_le hA) hb hU
    (fun n => (hpoc n).1) (fun n => (hpoc n).2) hnext hUnion hsep hpath
    (arcCompactness U P C M κ hU hhalf hM hκ hpoc hnext hUnion hcut)

end Mo510489
end BundlePart012


/- Source module: Mo510489.DiskBounds -/
section BundlePart013



/-!
# Radius bound for support disks

Compactness of the unit sphere gives finitely many exterior points
whose projections exceed the prescribed threshold in every direction.
-/

namespace Mo510489

open Set Metric
open scoped InnerProductSpace BigOperators
open OMA.S_mo_510489

private theorem bounded_exterior_points {U : Set Plane} (hU : ComplementMeetsOpenHalfPlanes U)
    (B : ℝ) :
    ∃ D ≥ 0, ∀ v : Plane, ‖v‖ = 1 → ∃ q ∉ U, ‖q‖ ≤ D ∧ B + 1 < ⟪q, v⟫_ℝ := by
  classical
  let W (q : ↥(Uᶜ)) : Set Plane := {v | B + 1 < ⟪q.val, v⟫_ℝ}
  have hopen (q : ↥(Uᶜ)) : IsOpen (W q) :=
    isOpen_lt continuous_const (continuous_inner.comp (continuous_const.prodMk continuous_id))
  have hcover : sphere (0 : Plane) 1 ⊆ ⋃ q : ↥(Uᶜ), W q := by
    intro v hv
    have hv1 := mem_sphere_zero_iff_norm.mp hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv1
    obtain ⟨q, hq, hqv⟩ := hU v hv0 (B + 1)
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hqv⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : Plane) 1).elim_finite_subcover W hopen hcover
  let D : ℝ := ∑ q ∈ s, ‖q.val‖
  refine ⟨D, Finset.sum_nonneg (fun q _ => norm_nonneg q.val), fun v hv => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hs (mem_sphere_zero_iff_norm.mpr hv))
  obtain ⟨hqS, hqv⟩ := mem_iUnion.mp hq
  exact ⟨q.val, q.property, Finset.single_le_sum (fun q _ => norm_nonneg q.val) hqS, hqv⟩

/-- All open disks inside `U` that meet a fixed bounded set have uniformly
bounded radii. The bound also applies when the points of intersection
are only assumed to lie in the closed disk. -/
theorem radius_bound_of_complementMeetsOpenHalfPlanes {U K : Set Plane}
    (hU : ComplementMeetsOpenHalfPlanes U) (hK : Bornology.IsBounded K) :
    ∃ R ≥ 0, ∀ (c : Plane) (r : ℝ), ball c r ⊆ U →
      (∃ p ∈ K, p ∈ closedBall c r) → r ≤ R := by
  obtain ⟨B, hB⟩ := hK.exists_norm_le
  obtain ⟨D, hD, hpoints⟩ := bounded_exterior_points hU B
  refine ⟨D + D ^ 2 / 2, by positivity, fun c r hball ⟨p, hp, hpc⟩ => ?_⟩
  have hnear : ‖p - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hpc
  have hfar (q : Plane) (hq : q ∉ U) : r ≤ ‖q - c‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_gt (fun hd => hq (hball (mem_ball.mpr hd)))
  have hfinish (q : Plane) (hq : q ∉ U) (hqD : ‖q‖ ≤ D)
      (hcD : ‖c‖ ≤ D ^ 2 / 2) : r ≤ D + D ^ 2 / 2 :=
    (hfar q hq).trans ((norm_sub_le q c).trans (add_le_add hqD hcD))
  by_cases hc : c = 0
  · let u : Plane := Complex.orthonormalBasisOneI.repr 1
    have hu : ‖u‖ = 1 := by simp [u]
    obtain ⟨q, hq, hqD, _⟩ := hpoints u hu
    exact hfinish q hq hqD (by rw [hc, norm_zero]; positivity)
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : Plane := ‖c‖⁻¹ • c
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos), inv_mul_cancel₀ hcpos.ne']
    obtain ⟨q, hq, hqD, hqu⟩ := hpoints u hu
    have hpu : ⟪p, u⟫_ℝ ≤ B := by
      simpa [hu] using (real_inner_le_norm p u).trans
        (mul_le_mul_of_nonneg_right (hB p hp) (norm_nonneg u))
    have hdir : ‖c‖ • u = c := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
    have hinner : ‖c‖ ≤ ⟪q, c⟫_ℝ - ⟪p, c⟫_ℝ := by
      calc
        ‖c‖ = ‖c‖ * 1 := (mul_one _).symm
        _ ≤ ‖c‖ * (⟪q, u⟫_ℝ - ⟪p, u⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) hcpos.le
        _ = ⟪q, c⟫_ℝ - ⟪p, c⟫_ℝ := by
          rw [mul_sub, ← real_inner_smul_right, ← real_inner_smul_right, hdir]
    have hsquares : ‖p - c‖ ^ 2 ≤ ‖q - c‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnear.trans (hfar q hq)) _
    rw [norm_sub_sq_real, norm_sub_sq_real] at hsquares
    have hqSq : ‖q‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqD _
    exact hfinish q hq hqD (by nlinarith [sq_nonneg ‖p‖])

end Mo510489
end BundlePart013


/- Source module: Mo510489.SupportedArcCompactness -/
section BundlePart014





/-!
# Geometric compactness for normalized Bishop cuts

A normalized cut carries its constant-speed parameters and its support
disk. The compactness theorem uses the length-to-chord bound for endpoint
separation and the endpoint angle bound to exclude the support circle.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology InnerProductSpace NNReal
open OMA.S_mo_510489

/-- The geometric data of a Bishop cut in constant-speed parametrization. -/
structure NormalizedCut (P : Set Plane) (γ : Curve) (M κ : ℝ) where
  params : ArcParameters
  center : Plane
  radius : ℝ
  parametrization : EqOn γ (planeTurningArc params) interval
  sweep : |params.2.2| ≤ 2 * Real.pi
  support : ball center radius ⊆ P
  contained : MapsTo γ interval (closedBall center radius)
  first_mem : γ 0 ∈ sphere center radius
  last_mem : γ 1 ∈ sphere center radius
  speed : ‖params.2.1‖ ≤ M * dist (γ 0) (γ 1)
  angle : κ * ‖params.2.1‖ * radius ≤
    |⟪Complex.orthonormalBasisOneI.repr params.2.1, γ 0 - center⟫_ℝ|

/-- The plane parametrization is Lipschitz with the norm of its initial
velocity, including at zero turn. -/
theorem lipschitzWith_planeTurningArc (p : ArcParameters) :
    LipschitzWith ‖p.2.1‖₊ (planeTurningArc p) := by
  have h : LipschitzOnWith ‖p.2.1‖₊ (turningArc p) (univ : Set ℝ) := by
    apply convex_univ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ => (hasDerivAt_turningArc p t).hasDerivWithinAt)
    intro t _
    exact_mod_cast (show ‖p.2.1 * Complex.exp ((p.2.2 : ℂ) * Complex.I * (t : ℂ))‖ ≤
      ‖p.2.1‖ by rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re])
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [planeTurningArc, planeTurningArc, Complex.orthonormalBasisOneI.repr.isometry.dist_eq]
  exact h.dist_le_mul x (mem_univ x) y (mem_univ y)

/-- A parametrized cut satisfies the partition length bound as soon as its
initial speed satisfies the chord estimate. -/
theorem lengthLE_of_turningArc_speed {γ : Curve} {p : ArcParameters} {L : ℝ}
    (heq : EqOn γ (planeTurningArc p) interval) (hspeed : ‖p.2.1‖ ≤ L) :
    LengthLE γ L := by
  have hlip : LipschitzOnWith ‖p.2.1‖₊ γ interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [heq hx, heq hy]
    exact (lipschitzWith_planeTurningArc p).dist_le_mul x y
  exact fun n t ht h₀ h₁ => (length_le_of_lipschitz hlip n t ht h₀ h₁).trans hspeed

theorem NormalizedCut.length {P : Set Plane} {γ : Curve} {M κ : ℝ}
    (data : NormalizedCut P γ M κ) : LengthLE γ (M * dist (γ 0) (γ 1)) :=
  lengthLE_of_turningArc_speed data.parametrization data.speed

/-- The cut families on each polygon must be furnished in normalized
parametrization, in addition to the quantitative separation and path bounds. -/
def NormalizedBishopPolygonInput : Prop :=
  ∃ (A : ℝ≥0) (b M κ : ℝ), 1 ≤ A ∧ 0 < b ∧ 0 < M ∧ 0 < κ ∧
    ∀ P : Set Plane, JordanPolygon P →
      ∃ C : Set Curve, (∀ γ ∈ C, IsCrosscut P γ ∧ Nonempty (NormalizedCut P γ M κ)) ∧
        CutSeparation P C b ∧
        ∀ x y, (∃ γ : Curve, IsPath (remainder P C) x y γ) →
          UniformPath (remainder P C) A x y

private theorem isCrosscut_after_parameter_limit {U : Set Plane} {P : ℕ → Set Plane}
    (hU : IsOpen U) (hP : ∀ n, IsOpen (P n)) (hmono : Monotone P)
    (hcover : U ⊆ ⋃ n, P n) (hsub : ∀ n, P n ⊆ U)
    {M κ : ℝ} (hκ : 0 < κ) {f : ℕ → Curve}
    (v : ∀ n, NormalizedCut (P n) (f n) M κ) (hcross : ∀ n, IsCrosscut (P n) (f n))
    {p : ArcParameters} {c : Plane} {r : ℝ}
    (hp : Tendsto (fun n => (v n).params) atTop (𝓝 p))
    (hc : Tendsto (fun n => (v n).center) atTop (𝓝 c))
    (hr : Tendsto (fun n => (v n).radius) atTop (𝓝 r))
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᶠ n in atTop, δ ≤ dist (f n 0) (f n 1)) :
    IsCrosscut U (planeTurningArc p) ∧ TendstoUniformlyOn f (planeTurningArc p) atTop interval := by
  let γ := planeTurningArc p
  have huni : TendstoUniformlyOn f γ atTop interval := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact (Metric.tendstoUniformlyOn_iff.mp (planeTurningArc_uniform_of_tendsto hp) ε hε).mono
      (fun n hn t ht => by rw [(v n).parametrization ht]; exact hn t ht)
  have h0i : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have h1i : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  have hg0 := huni.tendsto_at h0i
  have hg1 := huni.tendsto_at h1i
  have hag : γ 0 ∈ frontier U := frontier_of_tendsto_exhaustion hU hP hmono hcover hsub hg0
    (Eventually.of_forall (fun n => (hcross n).2.2.1))
  have hbg : γ 1 ∈ frontier U := frontier_of_tendsto_exhaustion hU hP hmono hcover hsub hg1
    (Eventually.of_forall (fun n => (hcross n).2.2.2.1))
  have hsep := ge_of_tendsto (hg0.dist hg1) hgap
  have hab : γ 0 ≠ γ 1 := dist_pos.mp (hδ.trans_le hsep)
  have hball : ball c r ⊆ U := ball_subset_of_tendsto_support_disks hc hr
    (Eventually.of_forall (fun n => (v n).support.trans (hsub n)))
  have hclosed : MapsTo γ interval (closedBall c r) := by
    intro t ht
    exact mem_closedBall.mpr (le_of_tendsto_of_tendsto' ((huni.tendsto_at ht).dist hc) hr
      (fun n => mem_closedBall.mp ((v n).contained ht)))
  have hsa : γ 0 ∈ sphere c r := by
    apply mem_sphere.mpr
    refine tendsto_nhds_unique (hg0.dist hc) ?_
    convert hr using 1
    exact funext fun n => mem_sphere.mp (v n).first_mem
  have hsb : γ 1 ∈ sphere c r := by
    apply mem_sphere.mpr
    refine tendsto_nhds_unique (hg1.dist hc) ?_
    convert hr using 1
    exact funext fun n => mem_sphere.mp (v n).last_mem
  have hrpos : 0 < r := by
    have htri := dist_triangle_right (γ 0) (γ 1) c
    rw [mem_sphere.mp hsa, mem_sphere.mp hsb] at htri
    linarith
  have hw := le_of_tendsto_of_tendsto'
    (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hp)).abs
    tendsto_const_nhds (fun n => (v n).sweep)
  have hvelocity : Tendsto (fun n => (v n).params.2.1) atTop (𝓝 p.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp
  have hproj := Complex.orthonormalBasisOneI.repr.continuous.continuousAt.tendsto.comp hvelocity
  have hangle := le_of_tendsto_of_tendsto' ((tendsto_const_nhds.mul hvelocity.norm).mul hr)
    (hproj.inner (hg0.sub hc)).abs (fun n => (v n).angle)
  exact ⟨isCrosscut_planeTurningArc hκ hrpos hw hab hag hbg hball hclosed hsa hsb hangle, huni⟩

/-- From a sequence of normalized supported cuts meeting a compact set in
the domain, take a subsequence converging uniformly to a legal crosscut. -/
theorem exists_supportedCut_subsequence {U K : Set Plane} {P : ℕ → Set Plane}
    (hU : IsOpen U) (hhalf : ComplementMeetsOpenHalfPlanes U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hP : ∀ n, IsOpen (P n)) (hmono : Monotone P)
    (hcover : U ⊆ ⋃ n, P n) (hsub : ∀ n, P n ⊆ U)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) {f : ℕ → Curve}
    (v : ∀ n, NormalizedCut (P n) (f n) M κ) (hcross : ∀ n, IsCrosscut (P n) (f n))
    (hits : ∀ n, (K ∩ cutInterior (f n)).Nonempty) :
    ∃ (ns : ℕ → ℕ) (γ : Curve), StrictMono ns ∧ IsCrosscut U γ ∧
      TendstoUniformlyOn (f ∘ ns) γ atTop interval := by
  classical
  choose z hzK hzCut using hits
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR, hRbound⟩ := radius_bound_of_complementMeetsOpenHalfPlanes hhalf hK.isBounded
  have hzClose (n : ℕ) : z n ∈ closedBall (v n).center (v n).radius := by
    obtain ⟨t, ht, htEq⟩ := hzCut n
    exact htEq ▸ (v n).contained (mem_Icc_of_Ioo ht)
  have hr (n : ℕ) : (v n).radius ≤ R :=
    hRbound _ _ ((v n).support.trans (hsub n)) ⟨z n, hzK n, hzClose n⟩
  have hc (n : ℕ) : ‖(v n).center‖ ≤ B + R := by
    have hd := norm_sub_norm_le (v n).center (z n)
    rw [← dist_eq_norm, dist_comm] at hd
    linarith [mem_closedBall.mp (hzClose n), hr n, hB _ (hzK n)]
  have hp0 (n : ℕ) : ‖(v n).params.1‖ ≤ B + 2 * R := by
    have hi := (v n).parametrization (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
    rw [planeTurningArc, turningArc_zero] at hi
    rw [← Complex.orthonormalBasisOneI.repr.norm_map, ← hi]
    have hd := norm_sub_norm_le (f n 0) (v n).center
    rw [← dist_eq_norm, mem_sphere.mp (v n).first_mem] at hd
    linarith [hc n, hr n]
  have hpv (n : ℕ) : ‖(v n).params.2.1‖ ≤ 2 * M * R := by
    have htri := dist_triangle_right (f n 0) (f n 1) (v n).center
    rw [mem_sphere.mp (v n).first_mem, mem_sphere.mp (v n).last_mem] at htri
    have hmul := mul_le_mul_of_nonneg_left (hr n) hM.le
    have hmul' := mul_le_mul_of_nonneg_left htri hM.le
    linarith [(v n).speed]
  obtain ⟨ε, hε, hclear⟩ := eventually_uniform_ball_clearance hU hK hKU hP hmono hcover
  have hend : ∀ᶠ n in atTop, 2 * ε / M ≤ dist (f n 0) (f n 1) := by
    filter_upwards [hclear] with n hn
    obtain ⟨t, ht, he⟩ := hzCut n
    have hb (w : Plane) (hw : w ∈ frontier (P n)) : ε ≤ dist (z n) w := by
      by_contra! hd
      have hm := hn (z n) (hzK n) (mem_ball.mpr (by rwa [dist_comm]))
      exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (hP n)) hw) hm
    refine endpoint_separation_of_length_bound ht hM (v n).length ?_ ?_
    · rw [he]; exact hb _ (hcross n).2.2.1
    · rw [he]; exact hb _ (hcross n).2.2.2.1
  let S : Set (ArcParameters × Plane × ℝ) :=
    (closedBall (0 : ℂ) (B + 2 * R) ×ˢ
      (closedBall (0 : ℂ) (2 * M * R) ×ˢ Icc (-(2 * Real.pi)) (2 * Real.pi))) ×ˢ
      (closedBall (0 : Plane) (B + R) ×ˢ Icc (0 : ℝ) R)
  have hS : IsCompact S :=
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)).prod
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  let data (n : ℕ) : ArcParameters × Plane × ℝ := ((v n).params, (v n).center, (v n).radius)
  have hdata (n : ℕ) : data n ∈ S := by
    exact ⟨⟨by simpa [mem_closedBall] using hp0 n, by simpa [mem_closedBall] using hpv n,
      abs_le.mp (v n).sweep⟩, by simpa [mem_closedBall] using hc n,
      nonneg_of_mem_sphere (v n).first_mem, hr n⟩
  obtain ⟨⟨p, c, r⟩, _, ns, hns, hlim⟩ := hS.isSeqCompact hdata
  have hcover' : U ⊆ ⋃ n, P (ns n) := by
    intro w hw
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hw)
    exact mem_iUnion.mpr ⟨j, hmono (hns.id_le j) hj⟩
  change Tendsto (data ∘ ns) atTop (𝓝 (p, c, r)) at hlim
  have hp : Tendsto (fun n => (v (ns n)).params) atTop (𝓝 p) :=
    (continuous_fst.tendsto (p, c, r)).comp hlim
  have hc' : Tendsto (fun n => (v (ns n)).center) atTop (𝓝 c) :=
    ((continuous_fst.comp continuous_snd).tendsto (p, c, r)).comp hlim
  have hr' : Tendsto (fun n => (v (ns n)).radius) atTop (𝓝 r) :=
    ((continuous_snd.comp continuous_snd).tendsto (p, c, r)).comp hlim
  have h := isCrosscut_after_parameter_limit hU (fun n => hP (ns n))
    (hmono.comp hns.monotone) hcover' (fun n => hsub (ns n))
    hκ (fun n => v (ns n)) (fun n => hcross (ns n)) hp hc' hr'
    (div_pos (mul_pos (by norm_num) hε) hM) (hns.tendsto_atTop.eventually hend)
  exact ⟨ns, planeTurningArc p, hns, h.1, h.2⟩

end Mo510489
end BundlePart014

-- Adapted from the compactness and normalization argument in #226957.
-- The input already provides the nested exhaustion and the supported cuts.
open Set Metric Mo510489 OMA.S_mo_510489
open scoped InnerProductSpace NNReal

theorem OMA.solution : OMA.R_mo_510489_R2_H2_R1.H3 := by
  classical
  intro A b M κ hA hb hM hκ hex
  apply crosscutDecomposition_of_halfPlane_restriction (A : ℝ) (by exact_mod_cast hA)
  intro U hU hs hhalf
  obtain ⟨P, C, hP, hnext, hUnion, hg⟩ := hex U hU hs hhalf
  have hopen (n : ℕ) := (hP n).1
  have hsep (n : ℕ) : CutSeparation (P n) (C n) b := (hg n).2.1
  have hpath (n : ℕ) : ∀ x y, (∃ γ : Curve, IsPath (remainder (P n) (C n)) x y γ) →
      UniformPath (remainder (P n) (C n)) A x y := (hg n).2.2
  have hcut (n : ℕ) : ∀ g ∈ C n, IsCrosscut (P n) g ∧ Nonempty (NormalizedCut (P n) g M κ) := by
    intro g hg'
    obtain ⟨hc, a, v, w, c, r, hp, hw, hball, hcont, hf, hl, hs', ha⟩ := (hg n).1 g hg'
    exact ⟨hc, ⟨⟨(a, v, w), c, r, hp, hw, hball, hcont, hf, hl, hs', ha⟩⟩⟩
  have hmono : Monotone P := monotone_nat_of_le_succ fun n => subset_closure.trans (hnext n)
  have hsub (n : ℕ) : P n ⊆ U := hUnion ▸ subset_iUnion P n
  refine decomposes_of_singleCut_compactness (zero_lt_one.trans_le hA) hb hU
    hopen (fun n => (hP n).2) hnext hUnion hsep hpath ?_
  intro j ns hns f hf
  have hcover' : U ⊆ ⋃ n, P (ns n) := by
    intro w hw
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hUnion.ge hw)
    exact mem_iUnion.mpr ⟨k, hmono (hns.id_le k) hk⟩
  exact exists_supportedCut_subsequence hU hhalf (hP j).2
    ((hnext j).trans (hsub (j + 1))) (fun n => hopen (ns n))
    (hmono.comp hns.monotone) hcover' (fun n => hsub (ns n)) hM hκ
    (fun n => (hcut (ns n) (f n) (hf n).1).2.some)
    (fun n => (hcut (ns n) (f n) (hf n).1).1) (fun n => (hf n).2)
