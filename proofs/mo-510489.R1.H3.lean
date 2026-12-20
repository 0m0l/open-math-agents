import OMAReductions.R_mo_510489_R1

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

/-!
# MO510489
Single-file candidate generated from the modular proof.
The Schoenflies sources retain their original headers.
-/


/- Source module: Mo510489.Geometry -/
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

/-- With the polygon enclosure and normalized Bishop constructions as
inputs, the analytic and limit arguments prove the exact statement. -/
theorem crosscutDecomposition_of_normalized_polygon_inputs
    (enclosure : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      ComplementMeetsOpenHalfPlanes U → JordanEnclosure U)
    (bishop : NormalizedBishopPolygonInput) : CrosscutDecomposition := by
  classical
  obtain ⟨A, b, M, κ, hA, hb, hM, hκ, finiteBishop⟩ := bishop
  apply crosscutDecomposition_of_halfPlane_restriction (A : ℝ) (by exact_mod_cast hA)
  intro U hU hs hhalf
  obtain ⟨P, hP, hnext, hUnion⟩ :=
    exists_nested_jordan_polygons_of_enclosure hU hs (enclosure U hU hs hhalf)
  choose C hcut hsep hpath using fun n => finiteBishop (P n) (hP n).1
  have hopen (n : ℕ) := (hP n).2.1
  have hmono : Monotone P := monotone_nat_of_le_succ fun n => subset_closure.trans (hnext n)
  have hsub (n : ℕ) : P n ⊆ U := hUnion ▸ subset_iUnion P n
  refine decomposes_of_singleCut_compactness (zero_lt_one.trans_le hA) hb hU
    hopen (fun n => (hP n).2.2) hnext hUnion hsep hpath ?_
  intro j ns hns f hf
  have hcover' : U ⊆ ⋃ n, P (ns n) := by
    intro w hw
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hUnion.ge hw)
    exact mem_iUnion.mpr ⟨k, hmono (hns.id_le k) hk⟩
  exact exists_supportedCut_subsequence hU hhalf (hP j).2.2
    ((hnext j).trans (hsub (j + 1))) (fun n => hopen (ns n))
    (hmono.comp hns.monotone) hcover' (fun n => hsub (ns n)) hM hκ
    (fun n => (hcut (ns n) (f n) (hf n).1).2.some)
    (fun n => (hcut (ns n) (f n) (hf n).1).1) (fun n => (hf n).2)

end Mo510489
end BundlePart014


/- Source module: Mo510489.PolygonPosition -/
section BundlePart015



/-!
# General position of square edges

For finitely many square centers the widths can be increased within any
prescribed open intervals so that no two parallel edges share a supporting line.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

/-- Coordinate values of the two lines supporting the edges perpendicular
to the indicated axis. -/
def squareEdgeCoordinates (c : Plane) (r : ℝ) (axis : Fin 2) : Set ℝ :=
  {c axis - r, c axis + r}

theorem openSquare_mono_width (c : Plane) {r s : ℝ} (hrs : r ≤ s) :
    openSquare c r ⊆ openSquare c s :=
  fun _ hx i => (hx i).trans_le hrs

/-- The frontier of one square lies on its supporting coordinate lines. -/
theorem frontier_openSquare_on_supporting_lines {c z : Plane} {r : ℝ}
    (hz : z ∈ frontier (openSquare c r)) : ∃ i : Fin 2, z i ∈ squareEdgeCoordinates c r i := by
  classical
  have hclosed : IsClosed {w : Plane | ∀ i : Fin 2, dist (w i) (c i) ≤ r} := by
    have heq : {w : Plane | ∀ i : Fin 2, dist (w i) (c i) ≤ r} =
        ⋂ i : Fin 2, {w : Plane | dist (w i) (c i) ≤ r} := by ext w; simp
    rw [heq]
    exact isClosed_iInter (fun i => isClosed_le
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).dist continuous_const) continuous_const)
  have hweak : openSquare c r ⊆ {w : Plane | ∀ i : Fin 2, dist (w i) (c i) ≤ r} := by
    intro w hw
    change ∀ i : Fin 2, dist (w i) (c i) ≤ r
    exact fun i => (hw i).le
  have hle : ∀ i : Fin 2, dist (z i) (c i) ≤ r :=
    closure_minimal hweak hclosed (frontier_subset_closure hz)
  have hnot : ¬ ∀ i : Fin 2, dist (z i) (c i) < r := fun h =>
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (isOpen_openSquare c r)) hz h
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  have he := (hle i).antisymm (le_of_not_gt hi)
  rw [Real.dist_eq] at he
  refine ⟨i, ?_⟩
  rw [squareEdgeCoordinates, mem_insert_iff, mem_singleton_iff]
  by_cases h : 0 ≤ z i - c i
  · rw [abs_of_nonneg h] at he
    exact Or.inr (by linarith)
  · rw [abs_of_neg (lt_of_not_ge h)] at he
    exact Or.inl (by linarith)

/-- A finite square union has its frontier on the grid of its supporting lines. -/
theorem frontier_finite_square_union_on_supporting_lines {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (r : ι → ℝ) {z : Plane}
    (hz : z ∈ frontier (⋃ j ∈ s, openSquare (c j) (r j))) :
    ∃ j ∈ s, ∃ i : Fin 2, z i ∈ squareEdgeCoordinates (c j) (r j) i := by
  have ho : IsOpen (⋃ j ∈ s, openSquare (c j) (r j)) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_openSquare (c j) (r j)
  have hcl := frontier_subset_closure hz
  rw [s.closure_biUnion] at hcl
  obtain ⟨j, hj⟩ := mem_iUnion.mp hcl
  obtain ⟨hjs, hjz⟩ := mem_iUnion.mp hj
  have hnot (hm : z ∈ openSquare (c j) (r j)) : False :=
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hz
      (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, hm⟩⟩)
  refine ⟨j, hjs, frontier_openSquare_on_supporting_lines ?_⟩
  rw [frontier, (isOpen_openSquare (c j) (r j)).interior_eq]
  exact ⟨hjz, hnot⟩

/-- The new widths can be chosen independently between their lower and upper
bounds, with disjoint edge-coordinate sets in each axis across all squares. -/
theorem exists_square_widths_in_general_position {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (lo hi : ι → ℝ) (hlo : ∀ j ∈ s, lo j < hi j) :
    ∃ r : ι → ℝ, (∀ j ∈ s, lo j < r j ∧ r j < hi j) ∧
      ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ axis : Fin 2,
        Disjoint (squareEdgeCoordinates (c j) (r j) axis)
          (squareEdgeCoordinates (c k) (r k) axis) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, (by simp), (by simp)⟩
  | @insert a s ha ih =>
    obtain ⟨r, hr, hdisj⟩ := ih (fun j hj => hlo j (Finset.mem_insert_of_mem hj))
    let old (i : Fin 2) := ⋃ j ∈ (s : Set ι), squareEdgeCoordinates (c j) (r j) i
    have hold (i : Fin 2) : (old i).Finite :=
      s.finite_toSet.biUnion (fun j _ => by simp [squareEdgeCoordinates])
    let bad (i : Fin 2) := ((fun y : ℝ => c a i - y) '' old i) ∪
      ((fun y : ℝ => y - c a i) '' old i)
    have hbad (i : Fin 2) : (bad i).Finite :=
      ((hold i).image _).union ((hold i).image _)
    have hall : (⋃ i, bad i).Finite := finite_iUnion hbad
    obtain ⟨w, hw, hwbad⟩ := ((Set.Ioo_infinite (hlo a (Finset.mem_insert_self a s))).sdiff hall).nonempty
    have hfresh (j : ι) (hj : j ∈ s) (i : Fin 2) :
        Disjoint (squareEdgeCoordinates (c a) w i) (squareEdgeCoordinates (c j) (r j) i) := by
      apply Set.disjoint_left.mpr
      intro y hnew hjy
      have hy : y ∈ old i := mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hjy⟩⟩
      apply hwbad
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rcases mem_insert_iff.mp hnew with h | h
      · exact Or.inl ⟨y, hy, by rw [h]; ring⟩
      · exact Or.inr ⟨y, hy, by rw [mem_singleton_iff.mp h]; ring⟩
    let r' (j : ι) := if j = a then w else r j
    refine ⟨r', ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [r', if_pos rfl] using (mem_Ioo.mp hw)
      · have hne : j ≠ a := fun e => ha (e ▸ hj)
        simpa only [r', if_neg hne] using hr j hj
    · intro j hj k hk hjk i
      by_cases hja : j = a
      · subst j
        have hks := (Finset.mem_insert.mp hk).resolve_left hjk.symm
        simpa only [r', if_pos rfl, if_neg hjk.symm] using hfresh k hks i
      · have hjs := (Finset.mem_insert.mp hj).resolve_left hja
        by_cases hka : k = a
        · subst k
          simpa only [r', if_pos rfl, if_neg hja] using (hfresh j hjs i).symm
        · have hks := (Finset.mem_insert.mp hk).resolve_left hka
          simpa only [r', if_neg hja, if_neg hka] using hdisj j hjs k hks hjk i

end Mo510489
end BundlePart015


/- Source module: Mo510489.GridQuadrants -/
section BundlePart016



/-!
# Local quadrant patterns of squares in general position

At a grid vertex, a square occupies a quadrant according to which of
its coordinate inequalities are strict or tight. Distinct supporting lines
rule out two opposite occupied quadrants with both neighbors unoccupied.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

/-- Positive directions are true and negative directions are false. -/
def SquareAdmitsQuadrant (p c : Plane) (r : ℝ) (d : Fin 2 → Bool) : Prop :=
  ∀ i : Fin 2, p i ∈ Ioo (c i - r) (c i + r) ∨
    (p i = c i - r ∧ d i = true) ∨ (p i = c i + r ∧ d i = false)

def SquareUnionAdmitsQuadrant {ι : Type*} (s : Finset ι)
    (p : Plane) (c : ι → Plane) (r : ι → ℝ) (d : Fin 2 → Bool) : Prop :=
  ∃ j ∈ s, SquareAdmitsQuadrant p (c j) (r j) d

private theorem edge_of_blocked_quadrant_flip {ι : Type*} {s : Finset ι}
    {p : Plane} {c : ι → Plane} {r : ι → ℝ} {d : Fin 2 → Bool}
    {j : ι} (hj : j ∈ s) (h : SquareAdmitsQuadrant p (c j) (r j) d)
    (i : Fin 2) (hflip : ¬ SquareUnionAdmitsQuadrant s p c r (Function.update d i (!d i))) :
    p i ∈ squareEdgeCoordinates (c j) (r j) i := by
  classical
  by_contra hnot
  apply hflip
  refine ⟨j, hj, fun k => ?_⟩
  by_cases hk : k = i
  · subst k
    rcases h i with hs | hs | hs
    · exact Or.inl hs
    · exact (hnot (Or.inl hs.1)).elim
    · exact (hnot (Or.inr hs.1)).elim
  · simpa only [Function.update_of_ne hk] using h k

private theorem same_sign_at_tight_coordinate {p c : Plane} {r : ℝ}
    (hr : 0 < r) {d e : Fin 2 → Bool}
    (hd : SquareAdmitsQuadrant p c r d) (he : SquareAdmitsQuadrant p c r e)
    {i : Fin 2} (ht : p i ∈ squareEdgeCoordinates c r i) :
    d i = e i := by
  rw [squareEdgeCoordinates, mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with ht | ht
  · have htrue (f : Fin 2 → Bool) (hf : SquareAdmitsQuadrant p c r f) : f i = true := by
      rcases hf i with hf' | hf' | hf'
      · exact (hf'.1.ne ht.symm).elim
      · exact hf'.2
      · exfalso; linarith [hf'.1]
    exact (htrue d hd).trans (htrue e he).symm
  · have hfalse (f : Fin 2 → Bool) (hf : SquareAdmitsQuadrant p c r f) : f i = false := by
      rcases hf i with hf' | hf' | hf'
      · exact (hf'.2.ne ht).elim
      · exfalso; linarith [hf'.1]
      · exact hf'.2
    exact (hfalse d hd).trans (hfalse e he).symm

/-- Two occupied quadrants with opposite signs along an axis cannot both
have their neighbors along that axis unoccupied in general position. -/
theorem no_opposite_blocked_quadrants {ι : Type*} {s : Finset ι}
    {p : Plane} {c : ι → Plane} {r : ι → ℝ}
    (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    {d e : Fin 2 → Bool} (i : Fin 2) (hsign : d i ≠ e i)
    (hd : SquareUnionAdmitsQuadrant s p c r d) (he : SquareUnionAdmitsQuadrant s p c r e)
    (hflipd : ¬ SquareUnionAdmitsQuadrant s p c r (Function.update d i (!d i)))
    (hflipe : ¬ SquareUnionAdmitsQuadrant s p c r (Function.update e i (!e i))) : False := by
  obtain ⟨j, hj, hjd⟩ := hd
  obtain ⟨k, hk, hke⟩ := he
  have hline := edge_of_blocked_quadrant_flip hj hjd i hflipd
  have hline' := edge_of_blocked_quadrant_flip hk hke i hflipe
  have hjk : j ≠ k := by
    intro h
    subst k
    exact hsign (same_sign_at_tight_coordinate (hr j hj) hjd hke hline)
  exact Set.disjoint_left.mp (hgen j hj k hk hjk i) hline hline'

/-- Open directional box around a vertex, with a common positive radius. -/
def InNearQuadrant (p z : Plane) (δ : ℝ) (d : Fin 2 → Bool) : Prop :=
  ∀ i : Fin 2, if d i then p i < z i ∧ z i < p i + δ else p i - δ < z i ∧ z i < p i

private def quadrantInterval (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) : Set ℝ :=
  if d i then Ioo (p i) (p i + δ) else Ioo (p i - δ) (p i)

private theorem nearQuadrant_eq_iInter (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) :
    {z | InNearQuadrant p z δ d} =
      ⋂ i : Fin 2, (fun z : Plane => z i) ⁻¹' quadrantInterval p δ d i := by
  ext z
  rw [mem_iInter]
  change _ ↔ ∀ i : Fin 2, z i ∈ quadrantInterval p δ d i
  apply forall_congr'
  intro i
  cases h : d i <;> simp [quadrantInterval, mem_Ioo, h]

theorem isOpen_nearQuadrant (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) :
    IsOpen {z | InNearQuadrant p z δ d} := by
  rw [nearQuadrant_eq_iInter]
  refine isOpen_iInter_of_finite (fun i => ?_)
  apply IsOpen.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
  unfold quadrantInterval
  split <;> exact isOpen_Ioo

theorem convex_nearQuadrant (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) :
    Convex ℝ {z | InNearQuadrant p z δ d} := by
  rw [nearQuadrant_eq_iInter]
  refine convex_iInter (fun i => ?_)
  have hI : Convex ℝ (quadrantInterval p δ d i) := by
    unfold quadrantInterval
    split <;> exact convex_Ioo _ _
  exact hI.linear_preimage (EuclideanSpace.projₗ i)

/-- An open quadrant that misses the square union lies in a single component
of the complement of its closure. -/
theorem nearQuadrant_subset_component_of_unoccupied {W : Set Plane}
    {p x : Plane} {δ : ℝ} {d : Fin 2 → Bool}
    (hx : InNearQuadrant p x δ d)
    (hmiss : ∀ z, InNearQuadrant p z δ d → z ∉ W) :
    {z | InNearQuadrant p z δ d} ⊆ connectedComponentIn (closure W)ᶜ x := by
  let Q : Set Plane := {z | InNearQuadrant p z δ d}
  have hcl : closure W ⊆ Qᶜ := closure_minimal (fun z hz hq => hmiss z hq hz)
    (isOpen_nearQuadrant p δ d).isClosed_compl
  have hsub : Q ⊆ (closure W)ᶜ := fun _ hq hW => hcl hW hq
  exact (convex_nearQuadrant p δ d).isPreconnected.subset_connectedComponentIn hx hsub

private theorem cuts_near_coordinate {a p z δ : ℝ} (d : Bool)
    (hp : p ≠ a → δ ≤ |p - a|)
    (hz : if d then p < z ∧ z < p + δ else p - δ < z ∧ z < p) :
    (a < z ↔ a < p ∨ p = a ∧ d = true) ∧
    (z < a ↔ p < a ∨ p = a ∧ d = false) := by
  rcases lt_trichotomy p a with h | rfl | h
  · have hmargin := hp h.ne
    rw [abs_of_neg (sub_neg.mpr h)] at hmargin
    have hz' : z < a := by cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;> linarith [hz.2]
    simp [hz', h, h.ne, h.asymm, hz'.asymm]
  · cases d <;> simp_all <;> linarith [hz.1, hz.2]
  · have hmargin := hp h.ne'
    rw [abs_of_pos (sub_pos.mpr h)] at hmargin
    have hz' : a < z := by cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;> linarith [hz.1]
    simp [hz', h, h.ne', h.asymm, hz'.asymm]

private theorem openSquare_iff_admits_near_quadrant {p z c : Plane} {δ r : ℝ} {d : Fin 2 → Bool}
    (hr : 0 < r) (hz : InNearQuadrant p z δ d)
    (hδ : ∀ i x, x ∈ squareEdgeCoordinates c r i → p i ≠ x → δ ≤ |p i - x|) :
    z ∈ openSquare c r ↔ SquareAdmitsQuadrant p c r d := by
  change (∀ i : Fin 2, dist (z i) (c i) < r) ↔ _
  unfold SquareAdmitsQuadrant
  apply forall_congr'
  intro i
  have hlo := (cuts_near_coordinate (d i) (hδ i _ (Or.inl rfl)) (hz i)).1
  have hhi := (cuts_near_coordinate (d i) (hδ i _ (Or.inr rfl)) (hz i)).2
  have he : dist (z i) (c i) < r ↔ c i - r < z i ∧ z i < c i + r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [he, hlo, hhi, mem_Ioo]
  constructor
  · rintro ⟨hl | hl, hu | hu⟩
    · exact Or.inl ⟨hl, hu⟩
    · exact Or.inr (Or.inr hu)
    · exact Or.inr (Or.inl hl)
    · exfalso; linarith [hl.1, hu.1]
  · intro h
    rcases h with ⟨hl, hu⟩ | hl | hu
    · exact ⟨Or.inl hl, Or.inl hu⟩
    · exact ⟨Or.inr hl, Or.inl (by linarith [hl.1])⟩
    · exact ⟨Or.inl (by linarith [hu.1]), Or.inr hu⟩

/-- The symbolic test gives actual membership throughout each sufficiently
small open quadrant of the finite square union. -/
theorem exists_near_quadrant_description {ι : Type*} (s : Finset ι)
    (p : Plane) (c : ι → Plane) (r : ι → ℝ) (hr : ∀ j ∈ s, 0 < r j) :
    ∃ δ > 0, ∀ (d : Fin 2 → Bool) (z : Plane), InNearQuadrant p z δ d →
      (z ∈ ⋃ j ∈ s, openSquare (c j) (r j) ↔ SquareUnionAdmitsQuadrant s p c r d) := by
  classical
  let widths := s.biUnion fun j => Finset.univ.biUnion (fun i : Fin 2 =>
    { |p i - (c j i - r j)|, |p i - (c j i + r j)| })
  let margins := insert (1 : ℝ) (widths.erase 0)
  have hm : margins.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := margins.min' hm
  have hmemb := margins.min'_mem hm
  have hpos : 0 < δ := by
    rcases Finset.mem_insert.mp hmemb with he | he
    · rw [show δ = 1 from he]; norm_num
    · have hn := Finset.mem_erase.mp he
      obtain ⟨j, _, hi⟩ := Finset.mem_biUnion.mp hn.2
      obtain ⟨i, _, hvalue⟩ := Finset.mem_biUnion.mp hi
      rcases Finset.mem_insert.mp hvalue with h | h
      · exact lt_of_le_of_ne (show 0 ≤ δ by rw [show δ = _ from h]; exact abs_nonneg _) hn.1.symm
      · rw [Finset.mem_singleton] at h
        exact lt_of_le_of_ne (show 0 ≤ δ by rw [show δ = _ from h]; exact abs_nonneg _) hn.1.symm
  have hmargin (j : ι) (hj : j ∈ s) (i : Fin 2) (x : ℝ)
      (hx : x ∈ squareEdgeCoordinates (c j) (r j) i) (hn : p i ≠ x) : δ ≤ |p i - x| := by
    apply margins.min'_le
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨(abs_pos.mpr (sub_ne_zero.mpr hn)).ne', Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩⟩)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases mem_insert_iff.mp hx with he | he
    · rw [he]
      exact Finset.mem_insert_self _ _
    · rw [mem_singleton_iff.mp he]
      simp
  refine ⟨δ, hpos, fun d z hz => ?_⟩
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hjs, hzj⟩ := mem_iUnion.mp hj
    exact ⟨j, hjs, (openSquare_iff_admits_near_quadrant (hr j hjs) hz
      (hmargin j hjs)).mp hzj⟩
  · rintro ⟨j, hj, h⟩
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj,
      (openSquare_iff_admits_near_quadrant (hr j hj) hz (hmargin j hj)).mpr h⟩⟩

/-- Signs of the two coordinates of a quadrant. -/
def quadrantSigns (x y : Bool) : Fin 2 → Bool := ![x, y]

private theorem quadrantSigns_flip_first (x y : Bool) :
    Function.update (quadrantSigns x y) 0 (!(quadrantSigns x y 0)) = quadrantSigns (!x) y := by
  funext i
  fin_cases i <;> simp [quadrantSigns]

/-- Number of changes in four occupancy flags in cyclic order. -/
def quadrantTransitionCount (a b c d : Bool) : ℕ :=
  (if a = b then 0 else 1) + (if b = c then 0 else 1) +
    (if c = d then 0 else 1) + (if d = a then 0 else 1)

/-- In cyclic order around a grid vertex, the square union in general position
has either zero or two transitions between occupied and unoccupied quadrants. -/
theorem quadrant_transition_count_eq_zero_or_two {ι : Type*} {s : Finset ι}
    {p : Plane} {c : ι → Plane} {r : ι → ℝ} (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (a b c' d : Bool)
    (ha : a = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false false))
    (hb : b = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true false))
    (hc : c' = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true true))
    (hd : d = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false true)) :
    quadrantTransitionCount a b c' d = 0 ∨ quadrantTransitionCount a b c' d = 2 := by
  have hac (ha' : a = true) (hc' : c' = true) (hb' : b = false) (hd' : d = false) : False := by
    apply no_opposite_blocked_quadrants hr hgen 0 (by decide) (ha.mp ha') (hc.mp hc')
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (hb'.symm.trans (hb.mpr h))
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (hd'.symm.trans (hd.mpr h))
  have hbd (hb' : b = true) (hd' : d = true) (ha' : a = false) (hc' : c' = false) : False := by
    apply no_opposite_blocked_quadrants hr hgen 0 (by decide) (hb.mp hb') (hd.mp hd')
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (ha'.symm.trans (ha.mpr h))
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (hc'.symm.trans (hc.mpr h))
  cases a <;> cases b <;> cases c' <;> cases d <;> simp_all [quadrantTransitionCount]

/-- A compact subset admits a relatively compact path-connected square
neighborhood in general position. The squares are first chosen with room
to enlarge, and then their widths are increased within that room. -/
theorem exists_generalPosition_square_neighborhood {U K : Set Plane}
    (hU : IsOpen U) (hpc : IsPathConnected U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ s : Finset (Plane × ℝ),
      (∀ q ∈ s, 0 < q.2) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i : Fin 2,
        Disjoint (squareEdgeCoordinates a.1 a.2 i) (squareEdgeCoordinates b.1 b.2 i)) ∧
      IsPathConnected (⋃ q ∈ s, openSquare q.1 q.2) ∧
      K ⊆ (⋃ q ∈ s, openSquare q.1 q.2) ∧
      IsCompact (closure (⋃ q ∈ s, openSquare q.1 q.2)) ∧
      closure (⋃ q ∈ s, openSquare q.1 q.2) ⊆ U := by
  classical
  obtain ⟨T, hKT, hTU, hT, hTpc⟩ := exists_compact_pathConnected_superset hU hpc hK hKU
  have hlocal (c : T) : ∃ r > 0, closedBall c.val (4 * r) ⊆ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU c.val (hTU c.property)
    refine ⟨ε / 8, by positivity, fun _ hz => hεU (mem_ball.mpr ?_)⟩
    exact (mem_closedBall.mp hz).trans_lt (by linarith)
  choose r hr hrU using hlocal
  let base (c : T) := openSquare c.val (r c)
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover base (fun c => isOpen_openSquare c.val (r c))
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, fun i => by simpa using hr ⟨z, hz⟩⟩)
  obtain ⟨r', hr', hedge⟩ := exists_square_widths_in_general_position s
    (Subtype.val : T → Plane) r (fun c => 2 * r c) (fun c _ => by linarith [hr c])
  let f (c : T) : Plane × ℝ := (c.val, r' c)
  let P : Set Plane := ⋃ q ∈ s.image f, openSquare q.1 q.2
  let C : Set Plane := ⋃ c ∈ s, closedBall c.val (4 * r c)
  have hTP : T ⊆ P := by
    intro z hz
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hcs, hzc⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨f c, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hcs,
      openSquare_mono_width _ (hr' c hcs).1.le hzc⟩⟩
  have hC : IsCompact C := s.isCompact_biUnion (fun c _ => isCompact_closedBall _ _)
  have hPC : P ⊆ C := by
    intro z hz
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    obtain ⟨has, hza⟩ := mem_iUnion.mp ha
    obtain ⟨c, hcs, rfl⟩ := Finset.mem_image.mp has
    have hp : 0 < r' c := (hr c).trans (hr' c hcs).1
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hcs, closedBall_subset_closedBall
      (show 2 * r' c ≤ 4 * r c by linarith [(hr' c hcs).2])
      (openSquare_subset_closedBall _ hp hza)⟩⟩
  have hcl : closure P ⊆ C := closure_minimal hPC hC.isClosed
  refine ⟨s.image f, ?_, ?_, ?_, hKT.trans hTP,
    hC.of_isClosed_subset isClosed_closure hcl, hcl.trans ?_⟩
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    exact (hr c).trans (hr' c hc).1
  · intro a ha b hb hab i
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
    exact hedge c hc d hd (fun h => hab (congrArg f h)) i
  · obtain ⟨x, hx⟩ := hTpc.nonempty
    refine ⟨x, hTP hx, fun z hz => ?_⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    obtain ⟨has, hza⟩ := mem_iUnion.mp ha
    obtain ⟨c, hcs, rfl⟩ := Finset.mem_image.mp has
    have hp : 0 < r' c := (hr c).trans (hr' c hcs).1
    have hc : c.val ∈ openSquare c.val (r' c) := fun i => by simpa using hp
    exact ((hTpc.joinedIn x hx c.val c.property).mono hTP).trans
      (((isPathConnected_openSquare c.val hp).joinedIn c.val hc z hza).mono (fun _ h =>
        mem_iUnion.mpr ⟨f c, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hcs, h⟩⟩))
  · intro z hz
    obtain ⟨c, hc⟩ := mem_iUnion.mp hz
    obtain ⟨_, hzc⟩ := mem_iUnion.mp hc
    exact hrU c hzc

end Mo510489
end BundlePart016


/- Source module: Mo510489.GridHomeomorph -/
section BundlePart017





/-!
# Coordinate homeomorphisms preserving a finite grid

An increasing map can move any point of a grid interval to any other while
fixing all grid lines. Its coordinate action preserves the square union,
its closure, and the component defining the exterior enclosure.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private def ramp (l r x : ℝ) : ℝ := max 0 (min 1 ((x - l) / (r - l)))

private theorem ramp_left {l r x : ℝ} (h : l < r) (hx : x ≤ l) : ramp l r x = 0 := by
  have hs : (x - l) / (r - l) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_pos.mpr h).le
  exact max_eq_left ((min_le_right _ _).trans hs)

private theorem ramp_right {l r x : ℝ} (h : l < r) (hx : r ≤ x) : ramp l r x = 1 := by
  have hs : 1 ≤ (x - l) / (r - l) := (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)
  simp [ramp, min_eq_left hs]

private theorem ramp_middle {l r x : ℝ} (h : l < r) (hx : x ∈ Icc l r) :
    ramp l r x = (x - l) / (r - l) := by
  have hb := sub_pos.mpr h
  rw [ramp, min_eq_right ((div_le_iff₀ hb).mpr (by linarith [hx.2])),
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hb.le)]

private def slide (l a b r x : ℝ) : ℝ :=
  x + (b - a) * (ramp l a x - ramp a r x)

private theorem slide_left {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : x ≤ l) :
    slide l a b r x = x := by
  simp [slide, ramp_left ha hx, ramp_left har (hx.trans ha.le)]

private theorem slide_right {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : r ≤ x) :
    slide l a b r x = x := by
  simp [slide, ramp_right ha (har.le.trans hx), ramp_right har hx]

private theorem slide_lower {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : x ∈ Icc l a) :
    slide l a b r x = l + (b - l) / (a - l) * (x - l) := by
  rw [slide, ramp_middle ha hx, ramp_left har hx.2, sub_zero]
  field_simp [ne_of_gt (sub_pos.mpr ha)]
  ring

private theorem slide_upper {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : x ∈ Icc a r) :
    slide l a b r x = b + (r - b) / (r - a) * (x - a) := by
  rw [slide, ramp_right ha hx.1, ramp_middle har hx]
  field_simp [ne_of_gt (sub_pos.mpr har)]
  ring

private theorem continuous_slide (l a b r : ℝ) : Continuous (slide l a b r) := by
  unfold slide ramp
  fun_prop

/-- A point can be moved within an open real interval by an increasing
homeomorphism which fixes every point outside the interval. -/
theorem exists_orderIso_slide {l r a b : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) :
    ∃ e : ℝ ≃o ℝ, e a = b ∧ ∀ x ∉ Ioo l r, e x = x := by
  let f := slide l a b r
  have hlow : StrictMonoOn f (Icc l a) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rw [slide_lower ha.1 ha.2 hx, slide_lower ha.1 ha.2 hy]
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy l)
      (div_pos (sub_pos.mpr hb.1) (sub_pos.mpr ha.1))]
  have hupp : StrictMonoOn f (Icc a r) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rw [slide_upper ha.1 ha.2 hx, slide_upper ha.1 ha.2 hy]
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a)
      (div_pos (sub_pos.mpr hb.2) (sub_pos.mpr ha.2))]
  have hleft : StrictMonoOn f (Iic l) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rwa [slide_left ha.1 ha.2 hx, slide_left ha.1 ha.2 hy]
  have hright : StrictMonoOn f (Ici r) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rwa [slide_right ha.1 ha.2 hx, slide_right ha.1 ha.2 hy]
  have hl : StrictMonoOn f (Iic a) := by
    rw [← Iic_union_Icc_eq_Iic ha.1.le]
    exact hleft.union hlow isGreatest_Iic ⟨⟨le_rfl, ha.1.le⟩, fun _ x => x.1⟩
  have hr : StrictMonoOn f (Ici a) := by
    rw [← Icc_union_Ici_eq_Ici ha.2.le]
    exact hupp.union hright ⟨⟨ha.2.le, le_rfl⟩, fun _ x => x.2⟩ isLeast_Ici
  have hm : StrictMono f := hl.Iic_union_Ici hr
  have hfix (x : ℝ) (hx : x ∉ Ioo l r) : f x = x := by
    by_cases h : x ≤ l
    · exact slide_left ha.1 ha.2 h
    · exact slide_right ha.1 ha.2 (le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h, h'⟩))
  have hsur : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ Ioo l r
    · have hsub := intermediate_value_Icc (ha.1.trans ha.2).le
        (continuous_slide l a b r).continuousOn
      change Icc (f l) (f r) ⊆ f '' Icc l r at hsub
      have hx' : x ∈ Icc (f l) (f r) := by
        change x ∈ Icc (slide l a b r l) (slide l a b r r)
        rw [slide_left ha.1 ha.2 le_rfl, slide_right ha.1 ha.2 le_rfl]
        exact mem_Icc_of_Ioo hx
      obtain ⟨y, _, hey⟩ := hsub hx'
      exact ⟨y, hey⟩
    · exact ⟨x, hfix x hx⟩
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hm) hsur, ?_, hfix⟩
  change slide l a b r a = b
  simp [slide_upper ha.1 ha.2 (show a ∈ Icc a r from ⟨le_rfl, ha.2.le⟩)]

/-- The product action of increasing coordinate maps in the exact Euclidean plane. -/
def coordinateHomeomorph (e : Fin 2 → ℝ ≃o ℝ) : Plane ≃ₜ Plane :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans
    ((Homeomorph.piCongrRight (fun i => (e i).toHomeomorph)).trans
      (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm)

@[simp] theorem coordinateHomeomorph_apply (e : Fin 2 → ℝ ≃o ℝ) (z : Plane) (i : Fin 2) :
    coordinateHomeomorph e z i = e i (z i) := rfl

/-- The condition says that fixing all supporting lines preserves the set. -/
def InvariantUnderGrid (lines : Fin 2 → Finset ℝ) (K : Set Plane) : Prop :=
  ∀ e : Fin 2 → ℝ ≃o ℝ, (∀ i x, x ∈ lines i → e i x = x) →
    coordinateHomeomorph e '' K = K

theorem InvariantUnderGrid.closure {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) : InvariantUnderGrid L (closure K) := by
  intro e he
  rw [Homeomorph.image_closure, h e he]

theorem InvariantUnderGrid.frontier {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) : InvariantUnderGrid L (frontier K) := by
  intro e he
  rw [Homeomorph.image_frontier, h e he]

theorem InvariantUnderGrid.compl {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) : InvariantUnderGrid L Kᶜ := by
  intro e he
  rw [Homeomorph.image_compl, h e he]

theorem InvariantUnderGrid.connectedComponentIn {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) {a : Plane} (ha : a ∈ K) (hLa : ∀ i, a i ∈ L i) :
    InvariantUnderGrid L (connectedComponentIn K a) := by
  intro e he
  have hfix : coordinateHomeomorph e a = a := by
    ext i
    exact he i _ (hLa i)
  rw [(coordinateHomeomorph e).image_connectedComponentIn ha, h e he, hfix]

/-- Fixing both edge coordinates of each square preserves their union. -/
theorem invariantUnderGrid_square_union {ι : Type*} (s : Finset ι) (c : ι → Plane)
    (r : ι → ℝ) (L : Fin 2 → Finset ℝ)
    (hL : ∀ j ∈ s, ∀ i, squareEdgeCoordinates (c j) (r j) i ⊆ L i) :
    InvariantUnderGrid L (⋃ j ∈ s, openSquare (c j) (r j)) := by
  intro e he
  have hmem (z : Plane) (j : ι) (hj : j ∈ s) :
      coordinateHomeomorph e z ∈ openSquare (c j) (r j) ↔ z ∈ openSquare (c j) (r j) := by
    change (∀ i, dist (coordinateHomeomorph e z i) (c j i) < r j) ↔ _
    simp only [coordinateHomeomorph_apply, openSquare, mem_ofPred_eq, Real.dist_eq, abs_lt]
    apply forall_congr'
    intro i
    have hl := he i _ (hL j hj i (Or.inl rfl))
    have hr := he i _ (hL j hj i (Or.inr rfl))
    have hlow : e i (c j i - r j) < e i (z i) ↔ c j i - r j < z i := (e i).lt_iff_lt
    have hhigh : e i (z i) < e i (c j i + r j) ↔ z i < c j i + r j := (e i).lt_iff_lt
    rw [hl] at hlow
    rw [hr] at hhigh
    have hleft : -(r j) < e i (z i) - c j i ↔ -(r j) < z i - c j i := by
      rwa [lt_sub_iff_add_lt, lt_sub_iff_add_lt, add_comm (-(r j)), ← sub_eq_add_neg]
    have hright : e i (z i) - c j i < r j ↔ z i - c j i < r j := by
      rwa [sub_lt_iff_lt_add, sub_lt_iff_lt_add, add_comm (r j)]
    exact and_congr hleft hright
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨hjs, hzj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, (hmem z j hjs).mpr hzj⟩⟩
  · intro z hz
    obtain ⟨y, rfl⟩ := (coordinateHomeomorph e).surjective z
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨hjs, hzj⟩ := mem_iUnion.mp hj
    exact ⟨y, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, (hmem y j hjs).mp hzj⟩⟩, rfl⟩

/-- Membership is constant when one coordinate moves inside a gap of the grid
and every other coordinate is fixed. -/
theorem InvariantUnderGrid.move_inside_gap {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) {p q : Plane} (hp : p ∈ K)
    (i : Fin 2) (hsame : ∀ j, j ≠ i → q j = p j) {l r : ℝ}
    (hpI : p i ∈ Ioo l r) (hqI : q i ∈ Ioo l r) (hgap : ∀ x ∈ L i, x ∉ Ioo l r) :
    q ∈ K := by
  obtain ⟨e, hmove, hfix⟩ := exists_orderIso_slide hpI hqI
  let es (j : Fin 2) : ℝ ≃o ℝ := if j = i then e else OrderIso.refl _
  have hfixed (j : Fin 2) (x : ℝ) (hx : x ∈ L j) : es j x = x := by
    by_cases hj : j = i
    · subst j
      simpa [es] using hfix x (hgap x hx)
    · simp [es, hj]
  have heq : coordinateHomeomorph es p = q := by
    ext j
    rw [coordinateHomeomorph_apply]
    by_cases hj : j = i
    · subst j
      simpa [es] using hmove
    · simp [es, hj, hsame j hj]
  exact h es hfixed ▸ ⟨p, hp, heq⟩

end

end Mo510489
end BundlePart017


/- Source module: Mo510489.RectangleWinding -/
section BundlePart018



/-!
# Winding of an axis-aligned rectangle

We use the logarithm increments of the four counterclockwise sides. Their
sum is one period of the exponential inside the rectangle and zero outside.
-/

namespace Mo510489

open Set

noncomputable section

/-- Counterclockwise sum of the logarithmic increments of a rectangle. -/
def rectangleLog (p : ℂ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  edgeLog p ⟨x₀, y₀⟩ ⟨x₁, y₀⟩ + edgeLog p ⟨x₁, y₀⟩ ⟨x₁, y₁⟩ +
    edgeLog p ⟨x₁, y₁⟩ ⟨x₀, y₁⟩ + edgeLog p ⟨x₀, y₁⟩ ⟨x₀, y₀⟩

private theorem im_edgeQuotient_pos {p a b : ℂ}
    (h : 0 < (b.im - p.im) * (a.re - p.re) - (b.re - p.re) * (a.im - p.im)) :
    0 < ((b - p) / (a - p)).im := by
  have ha : a - p ≠ 0 := by
    intro he
    have ha := sub_eq_zero.mp he
    simp [ha] at h
  rw [Complex.div_im, ← sub_div]
  exact div_pos h (Complex.normSq_pos.mpr ha)

private theorem edgeLog_im_mem_Ioo {p a b : ℂ} (h : 0 < ((b - p) / (a - p)).im) :
    (edgeLog p a b).im ∈ Ioo 0 Real.pi := by
  rw [edgeLog, Complex.log_im]
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) (fun he =>
    h.ne' (Complex.arg_eq_zero_iff.mp he.symm).2),
    Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩

private theorem exp_edgeLog {p a b : ℂ} (ha : a - p ≠ 0) (hb : b - p ≠ 0) :
    Complex.exp (edgeLog p a b) = (b - p) / (a - p) :=
  Complex.exp_log (div_ne_zero hb ha)

/-- The rectangle winds once counterclockwise about a strictly interior point. -/
theorem rectangleLog_eq_period_of_inside {p : ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hx : p.re ∈ Ioo x₀ x₁) (hy : p.im ∈ Ioo y₀ y₁) :
    rectangleLog p x₀ x₁ y₀ y₁ = 2 * (Real.pi : ℂ) * Complex.I := by
  let a : ℂ := ⟨x₀, y₀⟩
  let b : ℂ := ⟨x₁, y₀⟩
  let c : ℂ := ⟨x₁, y₁⟩
  let d : ℂ := ⟨x₀, y₁⟩
  have hab : 0 < ((b - p) / (a - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₀ - p.im) * (x₀ - p.re) - (x₁ - p.re) * (y₀ - p.im)
    have e := mul_pos (sub_pos.mpr (hx.1.trans hx.2)) (sub_pos.mpr hy.1)
    nlinarith only [e]
  have hbc : 0 < ((c - p) / (b - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₁ - p.im) * (x₁ - p.re) - (x₁ - p.re) * (y₀ - p.im)
    have e := mul_pos (sub_pos.mpr (hy.1.trans hy.2)) (sub_pos.mpr hx.2)
    nlinarith only [e]
  have hcd : 0 < ((d - p) / (c - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₁ - p.im) * (x₁ - p.re) - (x₀ - p.re) * (y₁ - p.im)
    have e := mul_pos (sub_pos.mpr (hx.1.trans hx.2)) (sub_pos.mpr hy.2)
    nlinarith only [e]
  have hda : 0 < ((a - p) / (d - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₀ - p.im) * (x₀ - p.re) - (x₀ - p.re) * (y₁ - p.im)
    have e := mul_pos (sub_pos.mpr (hy.1.trans hy.2)) (sub_pos.mpr hx.1)
    nlinarith only [e]
  have ha : a - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.1.ne hre
  have hb : b - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.2.ne' hre
  have hc : c - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.2.ne' hre
  have hd : d - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.1.ne hre
  have hexp : Complex.exp (rectangleLog p x₀ x₁ y₀ y₁) = 1 := by
    change Complex.exp (edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a) = _
    simp only [Complex.exp_add, exp_edgeLog ha hb, exp_edgeLog hb hc,
      exp_edgeLog hc hd, exp_edgeLog hd ha]
    field_simp [ha, hb, hc, hd]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hIm₁ : 0 < (rectangleLog p x₀ x₁ y₀ y₁).im := by
    change 0 < (edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a).im
    simp only [Complex.add_im]
    linarith only [(edgeLog_im_mem_Ioo hab).1, (edgeLog_im_mem_Ioo hbc).1,
      (edgeLog_im_mem_Ioo hcd).1, (edgeLog_im_mem_Ioo hda).1]
  have hIm₂ : (rectangleLog p x₀ x₁ y₀ y₁).im < 4 * Real.pi := by
    change (edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a).im < _
    simp only [Complex.add_im]
    linarith only [(edgeLog_im_mem_Ioo hab).2, (edgeLog_im_mem_Ioo hbc).2,
      (edgeLog_im_mem_Ioo hcd).2, (edgeLog_im_mem_Ioo hda).2]
  have hkIm : (rectangleLog p x₀ x₁ y₀ y₁).im = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  have h₁ : 0 < (k : ℝ) := by
    rw [hkIm] at hIm₁
    exact pos_of_mul_pos_left hIm₁ Real.two_pi_pos.le
  have h₂ : (k : ℝ) < 2 := by
    rw [hkIm] at hIm₂
    by_contra! hn
    have h := mul_le_mul_of_nonneg_right hn Real.two_pi_pos.le
    linarith
  have h₁' : (0 : ℤ) < k := by exact_mod_cast h₁
  have h₂' : k < (2 : ℤ) := by exact_mod_cast h₂
  rw [hk, show k = 1 by omega, Int.cast_one, one_mul]

private theorem quadrilateralLog_eq_zero_of_convex {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {p a b c d : ℂ} (hp : p ∉ U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) :
    edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a = 0 := by
  have : ContractibleSpace U := hconv.contractibleSpace ⟨a, ha⟩
  have hsc : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  obtain ⟨F, hF, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hU
    (g := fun z => z - p) (continuous_id.sub continuous_const).continuousOn (by
      rintro ⟨z, hz, he⟩
      exact hp ((sub_eq_zero.mp he) ▸ hz))
  have h (u v : ℂ) (hu : u ∈ U) (hv : v ∈ U) : edgeLog p u v = F v - F u :=
    edgeLog_eq_sub_of_continuous_log hF (fun _ hz => hexp hz) hp (hconv.segment_subset hu hv)
  rw [h a b ha hb, h b c hb hc, h c d hc hd, h d a hd ha]
  ring

/-- If a coordinate strictly separates the point from the rectangle, the
boundary has zero logarithmic increment about the point. -/
theorem rectangleLog_eq_zero_of_outside {p : ℂ} {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (h : p.re < x₀ ∨ x₁ < p.re ∨ p.im < y₀ ∨ y₁ < p.im) :
    rectangleLog p x₀ x₁ y₀ y₁ = 0 := by
  unfold rectangleLog
  rcases h with h | h | h | h
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt continuous_const Complex.continuous_re)
      (convex_halfSpace_re_gt p.re) (lt_irrefl p.re) h (h.trans_le hx) (h.trans_le hx) h
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt Complex.continuous_re continuous_const)
      (convex_halfSpace_re_lt p.re) (lt_irrefl p.re) (hx.trans_lt h) h h (hx.trans_lt h)
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt continuous_const Complex.continuous_im)
      (convex_halfSpace_im_gt p.im) (lt_irrefl p.im) h h (h.trans_le hy) (h.trans_le hy)
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt Complex.continuous_im continuous_const)
      (convex_halfSpace_im_lt p.im) (lt_irrefl p.im) (hy.trans_lt h) (hy.trans_lt h) h h

end

end Mo510489
end BundlePart018


/- Source module: Mo510489.GridFill -/
section BundlePart019



/-!
# Finite grid filling in a simply connected domain

The boundary chain of a finite grid region cancels all internal edges.
The remaining oriented edges detect the interior cells by winding.
-/

namespace Mo510489

open Set
open scoped BigOperators

noncomputable section

/-- An oriented grid edge. Horizontal edges point east; vertical edges point north. -/
inductive GridEdge where
  | horizontal (i j : ℤ)
  | vertical (i j : ℤ)
  deriving DecidableEq

/-- Strictly increasing coordinates for the grid lines. -/
structure RectangularGrid where
  x : ℤ → ℝ
  y : ℤ → ℝ
  mono_x : StrictMono x
  mono_y : StrictMono y

namespace RectangularGrid

def vertex (g : RectangularGrid) (i j : ℤ) : ℂ := ⟨g.x i, g.y j⟩

def edgeStart (g : RectangularGrid) : GridEdge → ℂ
  | .horizontal i j | .vertical i j => g.vertex i j

def edgeEnd (g : RectangularGrid) : GridEdge → ℂ
  | .horizontal i j => g.vertex (i + 1) j
  | .vertical i j => g.vertex i (j + 1)

def edgeSegment (g : RectangularGrid) (e : GridEdge) : Set ℂ :=
  segment ℝ (g.edgeStart e) (g.edgeEnd e)

/-- The open cell indexed by its southwest corner. -/
def cellInterior (g : RectangularGrid) (ij : ℤ × ℤ) : Set ℂ :=
  {p | p.re ∈ Ioo (g.x ij.1) (g.x (ij.1 + 1)) ∧
      p.im ∈ Ioo (g.y ij.2) (g.y (ij.2 + 1))}

/-- The corresponding closed cell, including all four edges. -/
def cellClosed (g : RectangularGrid) (ij : ℤ × ℤ) : Set ℂ :=
  {p | p.re ∈ Icc (g.x ij.1) (g.x (ij.1 + 1)) ∧
      p.im ∈ Icc (g.y ij.2) (g.y (ij.2 + 1))}

theorem cellInterior_subset_cellClosed (g : RectangularGrid) (ij : ℤ × ℤ) :
    g.cellInterior ij ⊆ g.cellClosed ij :=
  fun _ hz => ⟨mem_Icc_of_Ioo hz.1, mem_Icc_of_Ioo hz.2⟩

theorem convex_cellClosed (g : RectangularGrid) (ij : ℤ × ℤ) : Convex ℝ (g.cellClosed ij) :=
  ((convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)

private theorem cellInterior_unique (g : RectangularGrid) {p : ℂ} {a b : ℤ × ℤ}
    (ha : p ∈ g.cellInterior a) (hb : p ∈ g.cellInterior b) : a = b := by
  have same {i j : ℤ} {f : ℤ → ℝ} (hf : StrictMono f) {t : ℝ}
      (hi : t ∈ Ioo (f i) (f (i + 1))) (hj : t ∈ Ioo (f j) (f (j + 1))) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have h' : i + 1 ≤ j := by omega
      exact ((hi.2.trans_le (hf.monotone h')).not_gt hj.1).elim
    · exact h
    · have h' : j + 1 ≤ i := by omega
      exact ((hj.2.trans_le (hf.monotone h')).not_gt hi.1).elim
  exact Prod.ext (same g.mono_x ha.1 hb.1) (same g.mono_y ha.2 hb.2)

/-- A point off the grid lines is off every grid edge. -/
theorem notMem_edgeSegment (g : RectangularGrid) {p : ℂ}
    (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j) (e : GridEdge) : p ∉ g.edgeSegment e := by
  intro h
  unfold edgeSegment at h
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t, _, he⟩ := h
  cases e with
  | horizontal i j =>
    apply hy j
    rw [← he, AffineMap.lineMap_apply_module']
    simp [edgeStart, edgeEnd, vertex, Complex.real_smul, Complex.mul_im]
  | vertical i j =>
    apply hx i
    rw [← he, AffineMap.lineMap_apply_module']
    simp [edgeStart, edgeEnd, vertex, Complex.real_smul, Complex.mul_re]

end RectangularGrid

/-- Counterclockwise boundary of the grid cell indexed by its southwest corner. -/
def gridCellBoundary (ij : ℤ × ℤ) : GridEdge →₀ ℂ :=
  Finsupp.single (.horizontal ij.1 ij.2) 1 +
    Finsupp.single (.vertical (ij.1 + 1) ij.2) 1 -
    Finsupp.single (.horizontal ij.1 (ij.2 + 1)) 1 -
    Finsupp.single (.vertical ij.1 ij.2) 1

/-- Boundary chain of a finite set of grid cells, with internal edges canceled. -/
def gridBoundary (cells : Finset (ℤ × ℤ)) : GridEdge →₀ ℂ :=
  ∑ ij ∈ cells, gridCellBoundary ij

theorem gridBoundary_horizontal (cells : Finset (ℤ × ℤ)) (i j : ℤ) :
    gridBoundary cells (.horizontal i j) =
      (if (i, j) ∈ cells then 1 else 0) - (if (i, j - 1) ∈ cells then 1 else 0) := by
  classical
  have h (ij : ℤ × ℤ) : gridCellBoundary ij (.horizontal i j) =
      (if ij = (i, j) then 1 else 0) - (if ij = (i, j - 1) then 1 else 0) := by
    have hshift : GridEdge.horizontal ij.1 (ij.2 + 1) = .horizontal i j ↔ ij = (i, j - 1) := by
      rw [GridEdge.horizontal.injEq, Prod.ext_iff]
      change (_ ∧ ij.2 + 1 = j) ↔ (_ ∧ ij.2 = j - 1)
      omega
    simp [gridCellBoundary, Finsupp.single_apply, hshift, GridEdge.horizontal.injEq, Prod.ext_iff]
  simp [gridBoundary, Finsupp.finsetSum_apply, h, Finset.sum_sub_distrib]

theorem gridBoundary_vertical (cells : Finset (ℤ × ℤ)) (i j : ℤ) :
    gridBoundary cells (.vertical i j) =
      (if (i - 1, j) ∈ cells then 1 else 0) - (if (i, j) ∈ cells then 1 else 0) := by
  classical
  have h (ij : ℤ × ℤ) : gridCellBoundary ij (.vertical i j) =
      (if ij = (i - 1, j) then 1 else 0) - (if ij = (i, j) then 1 else 0) := by
    have hshift : GridEdge.vertical (ij.1 + 1) ij.2 = .vertical i j ↔ ij = (i - 1, j) := by
      rw [GridEdge.vertical.injEq, Prod.ext_iff]
      change (ij.1 + 1 = i ∧ _) ↔ (ij.1 = i - 1 ∧ _)
      omega
    simp [gridCellBoundary, Finsupp.single_apply, hshift, GridEdge.vertical.injEq, Prod.ext_iff]
  simp [gridBoundary, Finsupp.finsetSum_apply, h, Finset.sum_sub_distrib]

/-- Each surviving boundary edge lies in a selected cell and in an adjacent
unselected cell. This is the precise cancellation property used to locate it
near the original frontier. -/
theorem exists_cells_of_mem_gridBoundary_support (g : RectangularGrid) (cells : Finset (ℤ × ℤ))
    (e : GridEdge) (he : e ∈ (gridBoundary cells).support) :
    ∃ k ∈ cells, ∃ l ∉ cells,
      g.edgeSegment e ⊆ g.cellClosed k ∧ g.edgeSegment e ⊆ g.cellClosed l := by
  classical
  have xle (i : ℤ) : g.x i ≤ g.x (i + 1) := g.mono_x.monotone (by omega)
  have yle (j : ℤ) : g.y j ≤ g.y (j + 1) := g.mono_y.monotone (by omega)
  have xle' (i : ℤ) : g.x (i - 1) ≤ g.x i := g.mono_x.monotone (by omega)
  have yle' (j : ℤ) : g.y (j - 1) ≤ g.y j := g.mono_y.monotone (by omega)
  cases e with
  | horizontal i j =>
    have ha : g.edgeSegment (.horizontal i j) ⊆ g.cellClosed (i, j) :=
      (g.convex_cellClosed _).segment_subset
        ⟨⟨le_rfl, xle i⟩, ⟨le_rfl, yle j⟩⟩ ⟨⟨xle i, le_rfl⟩, ⟨le_rfl, yle j⟩⟩
    have hb : g.edgeSegment (.horizontal i j) ⊆ g.cellClosed (i, j - 1) := by
      apply (g.convex_cellClosed _).segment_subset
      · exact ⟨⟨le_rfl, xle i⟩, ⟨yle' j, by simp [RectangularGrid.edgeStart, RectangularGrid.vertex]⟩⟩
      · exact ⟨⟨xle i, le_rfl⟩, ⟨yle' j, by simp [RectangularGrid.edgeEnd, RectangularGrid.vertex]⟩⟩
    rw [Finsupp.mem_support_iff, gridBoundary_horizontal] at he
    by_cases h₁ : (i, j) ∈ cells <;> by_cases h₂ : (i, j - 1) ∈ cells
    · simp [h₁, h₂] at he
    · exact ⟨_, h₁, _, h₂, ha, hb⟩
    · exact ⟨_, h₂, _, h₁, hb, ha⟩
    · simp [h₁, h₂] at he
  | vertical i j =>
    have ha : g.edgeSegment (.vertical i j) ⊆ g.cellClosed (i, j) :=
      (g.convex_cellClosed _).segment_subset
        ⟨⟨le_rfl, xle i⟩, ⟨le_rfl, yle j⟩⟩ ⟨⟨le_rfl, xle i⟩, ⟨yle j, le_rfl⟩⟩
    have hb : g.edgeSegment (.vertical i j) ⊆ g.cellClosed (i - 1, j) := by
      apply (g.convex_cellClosed _).segment_subset
      · exact ⟨⟨xle' i, by simp [RectangularGrid.edgeStart, RectangularGrid.vertex]⟩, ⟨le_rfl, yle j⟩⟩
      · exact ⟨⟨xle' i, by simp [RectangularGrid.edgeEnd, RectangularGrid.vertex]⟩, ⟨yle j, le_rfl⟩⟩
    rw [Finsupp.mem_support_iff, gridBoundary_vertical] at he
    by_cases h₁ : (i, j) ∈ cells <;> by_cases h₂ : (i - 1, j) ∈ cells
    · simp [h₁, h₂] at he
    · exact ⟨_, h₁, _, h₂, ha, hb⟩
    · exact ⟨_, h₂, _, h₁, hb, ha⟩
    · simp [h₁, h₂] at he

theorem gridBoundary_balanced (g : RectangularGrid) (cells : Finset (ℤ × ℤ)) (F : ℂ → ℂ) :
    Finsupp.linearCombination ℂ (fun e => F (g.edgeEnd e) - F (g.edgeStart e))
      (gridBoundary cells) = 0 := by
  rw [gridBoundary, map_sum]
  apply Finset.sum_eq_zero
  intro ij _
  simp only [gridCellBoundary, map_add, map_sub, Finsupp.linearCombination_single,
    one_smul, RectangularGrid.edgeStart, RectangularGrid.edgeEnd]
  ring

private theorem gridCellBoundary_log (g : RectangularGrid) (ij : ℤ × ℤ) {p : ℂ}
    (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j) :
    Finsupp.linearCombination ℂ (fun e => edgeLog p (g.edgeStart e) (g.edgeEnd e))
      (gridCellBoundary ij) = rectangleLog p (g.x ij.1) (g.x (ij.1 + 1)) (g.y ij.2) (g.y (ij.2 + 1)) := by
  have ht := edgeLog_reverse (g.notMem_edgeSegment hx hy (.horizontal ij.1 (ij.2 + 1)))
  have hl := edgeLog_reverse (g.notMem_edgeSegment hx hy (.vertical ij.1 ij.2))
  simp only [RectangularGrid.edgeStart, RectangularGrid.edgeEnd,
    RectangularGrid.vertex] at ht hl
  simp only [gridCellBoundary, map_add, map_sub, Finsupp.linearCombination_single, one_smul,
    RectangularGrid.edgeStart, RectangularGrid.edgeEnd, RectangularGrid.vertex, rectangleLog, ht, hl]
  ring

private theorem gridCellBoundary_log_zero_of_not_mem (g : RectangularGrid)
    (ij : ℤ × ℤ) {p : ℂ} (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j)
    (hp : p ∉ g.cellInterior ij) :
    Finsupp.linearCombination ℂ (fun e => edgeLog p (g.edgeStart e) (g.edgeEnd e))
      (gridCellBoundary ij) = 0 := by
  rw [gridCellBoundary_log g ij hx hy]
  apply rectangleLog_eq_zero_of_outside (g.mono_x (by omega)).le (g.mono_y (by omega)).le
  by_contra! h
  exact hp ⟨⟨lt_of_le_of_ne h.1 (hx _).symm, lt_of_le_of_ne h.2.1 (hx _)⟩,
    ⟨lt_of_le_of_ne h.2.2.1 (hy _).symm, lt_of_le_of_ne h.2.2.2 (hy _)⟩⟩

/-- Winding of the surviving boundary edges places every point off the grid
lines in a selected open cell inside the simply connected ambient domain. -/
theorem mem_domain_of_grid_boundary (g : RectangularGrid) (cells : Finset (ℤ × ℤ))
    {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hboundary : ∀ e ∈ (gridBoundary cells).support, g.edgeSegment e ⊆ U)
    {p : ℂ} (hx : ∀ i, p.re ≠ g.x i) (hy : ∀ j, p.im ≠ g.y j)
    {ij : ℤ × ℤ} (hij : ij ∈ cells) (hp : p ∈ g.cellInterior ij) : p ∈ U := by
  classical
  by_contra hnot
  let E (e : GridEdge) := edgeLog p (g.edgeStart e) (g.edgeEnd e)
  let D := gridBoundary cells
  have hzero : Finsupp.linearCombination ℂ E D = 0 := by
    change ∑ e ∈ D.support, D e * E e = 0
    apply sum_edgeLog_eq_zero D.support _ _ D hU hsc hnot hboundary
    intro F
    exact gridBoundary_balanced g cells F
  have hsum : Finsupp.linearCombination ℂ E D =
      Finsupp.linearCombination ℂ E (gridCellBoundary ij) := by
    rw [show D = ∑ k ∈ cells, gridCellBoundary k from rfl, map_sum]
    apply Finset.sum_eq_single ij
    · intro k _ hne
      exact gridCellBoundary_log_zero_of_not_mem g k hx hy
        (fun hk => hne (g.cellInterior_unique hk hp))
    · exact fun h => (h hij).elim
  rw [hsum, gridCellBoundary_log g ij hx hy,
    rectangleLog_eq_period_of_inside hp.1 hp.2] at hzero
  have hpine : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hpine) Complex.I_ne_zero) hzero

end

end Mo510489
end BundlePart019


/- Source module: Mo510489.HoleFilling -/
section BundlePart020




/-!
# Filling bounded planar holes

Place a fine rectangular grid with the tested point in the center of a cell.
Select exactly the closed cells meeting the bounded set. Every surviving
boundary edge is near the original frontier, so the winding obstruction
applies inside the ambient simply connected domain.
-/

namespace Mo510489

open Set Metric

noncomputable section

private def centeredGrid (p : ℂ) (r : ℝ) (hr : 0 < r) : RectangularGrid where
  x i := p.re + r * ((i : ℝ) - 1 / 2)
  y j := p.im + r * ((j : ℝ) - 1 / 2)
  mono_x := by
    intro i j h
    have h' : (i : ℝ) < j := by exact_mod_cast h
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h' _) hr) _
  mono_y := by
    intro i j h
    have h' : (i : ℝ) < j := by exact_mod_cast h
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h' _) hr) _

private theorem half_ne_int (i : ℤ) : (i : ℝ) ≠ 1 / 2 := by
  intro h
  have h' : (i * 2 : ℤ) = 1 := by exact_mod_cast (show (i : ℝ) * 2 = 1 by linarith)
  omega

private theorem center_off_lines (a r : ℝ) (hr : 0 < r) (i : ℤ) :
    a ≠ a + r * ((i : ℝ) - 1 / 2) := by
  intro he
  have he' : r * ((i : ℝ) - 1 / 2) = 0 := by linarith
  exact half_ne_int i (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hr.ne'))

private theorem bounded_indices (a r M : ℝ) (hr : 0 < r) :
    ∃ N : ℤ, ∀ i : ℤ, ∀ b : ℝ, |b| ≤ M →
      a + r * ((i : ℝ) - 1 / 2) ≤ b →
      b ≤ a + r * (((i + 1 : ℤ) : ℝ) - 1 / 2) →
      i ∈ Icc (-N) N := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((M + |a|) / r + 1)
  have h := (div_lt_iff₀ hr).mp (show (M + |a|) / r < (N : ℝ) - 1 by linarith)
  have he := abs_le.mp (le_refl |a|)
  refine ⟨N, fun i b hb hlo hhi => ?_⟩
  have hb' := abs_le.mp hb
  push_cast at hhi
  constructor
  · by_contra! hn
    have hn' : (i : ℝ) < -(N : ℝ) := by exact_mod_cast hn
    have hm := mul_lt_mul_of_pos_left hn' hr
    linarith
  · by_contra! hn
    have hn' : (N : ℝ) < (i : ℝ) := by exact_mod_cast hn
    have hm := mul_lt_mul_of_pos_left hn' hr
    linarith

private theorem finite_cells_meeting_bounded (p : ℂ) (r : ℝ) (hr : 0 < r)
    {V : Set ℂ} (hV : Bornology.IsBounded V) :
    {ij | ((centeredGrid p r hr).cellClosed ij ∩ V).Nonempty}.Finite := by
  obtain ⟨M, hM⟩ := hV.exists_norm_le
  obtain ⟨Nx, hx⟩ := bounded_indices p.re r M hr
  obtain ⟨Ny, hy⟩ := bounded_indices p.im r M hr
  apply ((finite_Icc (-Nx) Nx).prod (finite_Icc (-Ny) Ny)).subset
  rintro ij ⟨z, hcell, hz⟩
  exact ⟨hx ij.1 z.re ((Complex.abs_re_le_norm z).trans (hM z hz)) hcell.1.1 hcell.1.2,
    hy ij.2 z.im ((Complex.abs_im_le_norm z).trans (hM z hz)) hcell.2.1 hcell.2.2⟩

private theorem centeredGrid_dist_le (p : ℂ) (r : ℝ) (hr : 0 < r) {ij : ℤ × ℤ} {z w : ℂ}
    (hz : z ∈ (centeredGrid p r hr).cellClosed ij)
    (hw : w ∈ (centeredGrid p r hr).cellClosed ij) :
    dist z w ≤ 2 * r := by
  have coord {a b base : ℝ} {i : ℤ}
      (ha : a ∈ Icc (base + r * ((i : ℝ) - 1 / 2))
        (base + r * (((i + 1 : ℤ) : ℝ) - 1 / 2)))
      (hb : b ∈ Icc (base + r * ((i : ℝ) - 1 / 2))
        (base + r * (((i + 1 : ℤ) : ℝ) - 1 / 2))) : |a - b| ≤ r := by
    have ha₁ := ha.1
    have ha₂ := ha.2
    have hb₁ := hb.1
    have hb₂ := hb.2
    push_cast at ha₂ hb₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx : |z.re - w.re| ≤ r := coord (base := p.re) (i := ij.1) hz.1 hw.1
  have hy : |z.im - w.im| ≤ r := coord (base := p.im) (i := ij.2) hz.2 hw.2
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im (z - w)).trans (by
    rw [Complex.sub_re, Complex.sub_im]
    linarith)

private theorem segment_meets_frontier {V : Set ℂ} {z w : ℂ} (hz : z ∈ V) (hw : w ∉ V) :
    (segment ℝ z w ∩ frontier V).Nonempty := by
  by_contra h
  have hsubset : segment ℝ z w ⊆ interior V ∪ interior Vᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx hfront => h ⟨x, hx, hfront⟩
  have hdisj : Disjoint (interior V) (interior Vᶜ) :=
    Set.disjoint_left.mpr fun _ hx hy => (interior_subset hy) (interior_subset hx)
  rcases IsPreconnected.subset_or_subset isOpen_interior isOpen_interior hdisj hsubset
    (convex_segment (𝕜 := ℝ) z w).isPreconnected with hin | hout
  · exact hw (interior_subset (hin (right_mem_segment ℝ z w)))
  · exact (interior_subset (hout (left_mem_segment ℝ z w))) hz

/-- In a simply connected open complex domain, enclosing the frontier of a
bounded planar set forces the entire bounded set to lie in the domain. -/
theorem bounded_region_subset_of_frontier_subset {V U : Set ℂ}
    (hV : Bornology.IsBounded V) (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hfront : frontier V ⊆ U) : V ⊆ U := by
  classical
  intro p hp
  have hcompact : IsCompact (frontier V) := by
    obtain ⟨M, hM⟩ := hV.closure.exists_norm_le
    refine (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset isClosed_frontier ?_
    intro z hz
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hM z (frontier_subset_closure hz))
  obtain ⟨ε, hε, hthick⟩ := hcompact.exists_thickening_subset_open hU hfront
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let g := centeredGrid p r hr
  let eligible := {ij | (g.cellClosed ij ∩ V).Nonempty}
  have hfin : eligible.Finite := finite_cells_meeting_bounded p r hr hV
  let cells := hfin.toFinset
  have hmem (ij : ℤ × ℤ) : ij ∈ cells ↔ (g.cellClosed ij ∩ V).Nonempty :=
    hfin.mem_toFinset
  have hbdy (e : GridEdge) (he : e ∈ (gridBoundary cells).support) : g.edgeSegment e ⊆ U := by
    obtain ⟨k, hk, l, hl, heK, heL⟩ := exists_cells_of_mem_gridBoundary_support g cells e he
    intro w hw
    obtain ⟨z, hzK, hzV⟩ := (hmem k).mp hk
    have hwV : w ∉ V := fun hm => hl ((hmem l).mpr ⟨w, heL hw, hm⟩)
    obtain ⟨q, hqseg, hqfront⟩ := segment_meets_frontier hzV hwV
    have hd : dist q w ≤ 2 * r := (mem_closedBall.mp
      (segment_subset_closedBall_right z w hqseg)).trans (centeredGrid_dist_le p r hr hzK (heK hw))
    apply hthick (ball_subset_thickening hqfront ε ?_)
    exact mem_ball.mpr (by rw [dist_comm]; exact hd.trans_lt (by dsimp [r]; linarith))
  have hp0 : p ∈ g.cellInterior (0, 0) := by
    change p.re ∈ Ioo (g.x 0) (g.x (0 + 1)) ∧ p.im ∈ Ioo (g.y 0) (g.y (0 + 1))
    simp only [g, centeredGrid, mem_Ioo, Int.cast_zero, zero_add, Int.cast_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact mem_domain_of_grid_boundary g cells hU hsc hbdy
    (center_off_lines p.re r hr) (center_off_lines p.im r hr)
    ((hmem (0, 0)).mpr ⟨p, g.cellInterior_subset_cellClosed _ hp0, hp⟩) hp0

/-- The same frontier criterion on the Euclidean plane of the registered
problem; it also contains the closure of the bounded set in the domain. -/
theorem closure_subset_of_bounded_region_frontier_subset
    {U V : Set OMA.S_mo_510489.Plane} (hV : Bornology.IsBounded V)
    (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U) (hfront : frontier V ⊆ U) :
    closure V ⊆ U := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  have hfront' : frontier (i '' V) ⊆ i '' U := by
    change frontier (i.toHomeomorph '' V) ⊆ i.toHomeomorph '' U
    rw [← i.toHomeomorph.image_frontier V]
    exact image_mono hfront
  have hsub' := bounded_region_subset_of_frontier_subset
    (i.isometry.lipschitz.isBounded_image hV) (i.toHomeomorph.isOpenMap _ hU)
    ((i.toHomeomorph.isSimplyConnected_image (s := U)).mpr (simplyConnected_of_registered hsc))
    hfront'
  have hsub : V ⊆ U := fun x hx =>
    i.injective.mem_set_image.mp (hsub' (mem_image_of_mem i hx))
  rw [closure_eq_self_union_frontier]
  exact union_subset hsub hfront

/-- The frontier of a component of an open set lies outside the open set. -/
theorem frontier_connectedComponentIn_subset_compl {α : Type*} [TopologicalSpace α]
    [LocallyConnectedSpace α] {W : Set α} (hW : IsOpen W) (x : α) :
    frontier (connectedComponentIn W x) ⊆ Wᶜ := by
  intro y hy hyW
  have hyCl := frontier_subset_closure hy
  have ho : IsOpen (connectedComponentIn W y) := hW.connectedComponentIn
  obtain ⟨z, hzY, hzX⟩ := mem_closure_iff_nhds.mp hyCl _
    (ho.mem_nhds (mem_connectedComponentIn hyW))
  have he := (connectedComponentIn_eq hzY).trans (connectedComponentIn_eq hzX).symm
  have hyV : y ∈ connectedComponentIn W x := he ▸ mem_connectedComponentIn hyW
  exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hW.connectedComponentIn) hy) hyV

/-- Bounded holes of a closed set inside a registered simply connected domain
may be filled, including their closures. -/
theorem closure_bounded_complement_component_subset
    {U K : Set OMA.S_mo_510489.Plane} (hK : IsClosed K) (hKU : K ⊆ U)
    (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (x : OMA.S_mo_510489.Plane) (hx : Bornology.IsBounded (connectedComponentIn Kᶜ x)) :
    closure (connectedComponentIn Kᶜ x) ⊆ U := by
  apply closure_subset_of_bounded_region_frontier_subset hx hU hsc
  have hfront := frontier_connectedComponentIn_subset_compl hK.isOpen_compl x
  simpa only [compl_compl] using hfront.trans (show (Kᶜ)ᶜ ⊆ U by simpa using hKU)

end

end Mo510489
end BundlePart020


/- Source module: Mo510489.OuterEnclosure -/
section BundlePart021




/-!
# Bounded enclosures with connected exterior

The exterior component is selected by four overlapping half-planes, so its
complement is bounded independently of any Jordan boundary construction.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 hiding IsSimplyConnected

private def outsideBox (R : ℝ) : Set ℂ :=
  (({z | R < z.re} ∪ {z | R < z.im}) ∪ {z | z.re < -R}) ∪ {z | z.im < -R}

private theorem outsideBox_pathConnected (R : ℝ) : IsPathConnected (outsideBox R) := by
  have hr : IsPathConnected {z : ℂ | R < z.re} :=
    (convex_halfSpace_re_gt R).isPathConnected ⟨⟨R + 1, 0⟩, by change R < R + 1; linarith⟩
  have hu : IsPathConnected {z : ℂ | R < z.im} :=
    (convex_halfSpace_im_gt R).isPathConnected ⟨⟨0, R + 1⟩, by change R < R + 1; linarith⟩
  have hl : IsPathConnected {z : ℂ | z.re < -R} :=
    (convex_halfSpace_re_lt (-R)).isPathConnected ⟨⟨-R - 1, 0⟩, by change -R - 1 < -R; linarith⟩
  have hd : IsPathConnected {z : ℂ | z.im < -R} :=
    (convex_halfSpace_im_lt (-R)).isPathConnected ⟨⟨0, -R - 1⟩, by change -R - 1 < -R; linarith⟩
  have h₁ : R < R + 1 := by linarith
  have h₂ : -R - 1 < -R := by linarith
  exact (((hr.union hu ⟨⟨R + 1, R + 1⟩, h₁, h₁⟩).union hl
    ⟨⟨-R - 1, R + 1⟩, Or.inr h₁, h₂⟩).union hd
    ⟨⟨R + 1, -R - 1⟩, Or.inl (Or.inl h₁), h₂⟩)

private theorem outsideBox_disjoint_closedBall (R : ℝ) :
    Disjoint (outsideBox R) (closedBall (0 : ℂ) R) := by
  apply Set.disjoint_left.mpr
  intro z hz hball
  have hn : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hball
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hn)
  have him := abs_le.mp ((Complex.abs_im_le_norm z).trans hn)
  rcases hz with ((hz | hz) | hz) | hz
  · exact (not_lt_of_ge hre.2) hz
  · exact (not_lt_of_ge him.2) hz
  · exact (not_lt_of_ge hre.1) hz
  · exact (not_lt_of_ge him.1) hz

private theorem outsideBox_compl_isBounded (R : ℝ) : Bornology.IsBounded (outsideBox R)ᶜ := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * R, fun z hz => ?_⟩
  have hre : |z.re| ≤ R := abs_le.mpr
    ⟨le_of_not_gt (fun h => hz (Or.inl (Or.inr h))),
      le_of_not_gt (fun h => hz (Or.inl (Or.inl (Or.inl h))))⟩
  have him : |z.im| ≤ R := abs_le.mpr
    ⟨le_of_not_gt (fun h => hz (Or.inr h)),
      le_of_not_gt (fun h => hz (Or.inl (Or.inl (Or.inr h))))⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

/-- The enclosure can be specified by the component of a point in the exterior. -/
theorem exists_component_enclosure_with_connected_exterior {K : Set Plane} (hK : IsCompact K) :
    ∃ V : Set Plane, IsOpen V ∧ Bornology.IsBounded V ∧ interior K ⊆ V ∧
      frontier V ⊆ K ∧ IsConnected Vᶜ ∧
      ∃ x ∈ Kᶜ, V = (closure (connectedComponentIn Kᶜ x))ᶜ := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let O : Set Plane := i ⁻¹' outsideBox R
  have hO : IsPathConnected O :=
    (i.toHomeomorph.isPathConnected_preimage).mpr (outsideBox_pathConnected R)
  have hOK : O ⊆ Kᶜ := by
    intro z hz hzK
    have hzB : i z ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall] using hR z hzK
    exact (Set.disjoint_left.mp (outsideBox_disjoint_closedBall R) hz) hzB
  obtain ⟨x, hx⟩ := hO.nonempty
  let E := connectedComponentIn Kᶜ x
  have hOE : O ⊆ E := hO.isConnected.isPreconnected.subset_connectedComponentIn hx hOK
  have hEK : E ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hEopen : IsOpen E := hK.isClosed.isOpen_compl.connectedComponentIn
  let V := (closure E)ᶜ
  have hVbound : Bornology.IsBounded V := by
    have hsub : V ⊆ i.symm '' (outsideBox R)ᶜ := by
      intro z hz
      exact ⟨i z, fun ho => hz (subset_closure (hOE ho)), i.symm_apply_apply z⟩
    exact (i.symm.isometry.lipschitz.isBounded_image (outsideBox_compl_isBounded R)).subset hsub
  refine ⟨V, isClosed_closure.isOpen_compl, hVbound, ?_, ?_, ?_, x, hOK hx, rfl⟩
  · rw [interior_eq_compl_closure_compl]
    exact compl_subset_compl.mpr (closure_mono hEK)
  · have hfront : frontier E ⊆ K := by
      simpa only [compl_compl] using frontier_connectedComponentIn_subset_compl hK.isClosed.isOpen_compl x
    change frontier ((closure E)ᶜ) ⊆ K
    rw [frontier_compl]
    exact frontier_closure_subset.trans hfront
  · change IsConnected ((closure E)ᶜ)ᶜ
    rw [compl_compl]
    exact (isConnected_connectedComponentIn_iff.mpr (hOK hx)).closure

/-- A compact set admits a bounded open interior enclosure, with connected
exterior and frontier contained in the compact set. -/
theorem exists_open_enclosure_with_connected_exterior {K : Set Plane} (hK : IsCompact K) :
    ∃ V : Set Plane, IsOpen V ∧ Bornology.IsBounded V ∧ interior K ⊆ V ∧
      frontier V ⊆ K ∧ IsConnected Vᶜ := by
  obtain ⟨V, hVo, hVb, hInt, hfront, hconn, _⟩ :=
    exists_component_enclosure_with_connected_exterior hK
  exact ⟨V, hVo, hVb, hInt, hfront, hconn⟩

/-- Inside a simply connected domain every compact set fits into a relatively
compact open enclosure with connected exterior. Its frontier belongs to the
frontier of a finite path-connected square union inside the original domain. -/
theorem exists_relativelyCompact_open_enclosure_with_connected_exterior
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V W : Set Plane, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsConnected Vᶜ ∧ frontier V ⊆ frontier W ∧ FiniteSquareUnion W ∧
      IsPathConnected W ∧ IsCompact (closure W) ∧ closure W ⊆ U := by
  obtain ⟨W, hW, hWpath, hWo, hKW, hWc, hWU⟩ :=
    exists_pathConnected_square_neighborhood hU
      (simplyConnected_of_registered hsc).isPathConnected hK hKU
  obtain ⟨V, hVo, hVb, hWV, hfront, hconn⟩ := exists_open_enclosure_with_connected_exterior hWc
  have hKV : K ⊆ V := hKW.trans ((interior_maximal subset_closure hWo).trans hWV)
  have hfrontW : frontier V ⊆ frontier W := by
    intro z hz
    refine ⟨hfront hz, fun hzi => ?_⟩
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hVo) hz)
      (hWV (interior_mono subset_closure hzi))
  have hVc : IsCompact (closure V) := by
    obtain ⟨R, hR⟩ := hVb.closure.exists_norm_le
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset isClosed_closure ?_
    intro z hz
    simpa [mem_closedBall] using hR z hz
  exact ⟨V, W, hVo, hKV, hVc,
    closure_subset_of_bounded_region_frontier_subset hVb hU hsc (hfront.trans hWU),
    hconn, hfrontW, hW, hWpath, hWc, hWU⟩

/-- The bounded enclosure can be chosen with its frontier supported by
finitely many horizontal and vertical lines. -/
theorem exists_relativelyCompact_grid_frontier_enclosure
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set Plane) (s : Finset (Plane × ℝ)), IsOpen V ∧ K ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ U ∧ IsConnected Vᶜ ∧
      ∀ z ∈ frontier V, ∃ q ∈ s, ∃ i : Fin 2, z i ∈ squareEdgeCoordinates q.1 q.2 i := by
  obtain ⟨V, W, hVo, hKV, hVc, hVU, hconn, hfront, ⟨s, _, hs⟩, _⟩ :=
    exists_relativelyCompact_open_enclosure_with_connected_exterior hU hsc hK hKU
  refine ⟨V, s, hVo, hKV, hVc, hVU, hconn, fun z hz => ?_⟩
  have hz' := hfront hz
  rw [hs] at hz'
  exact frontier_finite_square_union_on_supporting_lines s Prod.fst Prod.snd hz'

/-- In the Jordan enclosure input, it suffices to place the polygon's
frontier inside the domain. The interior and closure follow by grid filling. -/
theorem jordanEnclosure_of_frontier_construction {U : Set Plane} (hU : IsOpen U)
    (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (construct : ∀ W : Set Plane, FiniteSquareUnion W → IsPathConnected W →
      IsCompact (closure W) → closure W ⊆ U →
      ∃ P : Set Plane, JordanPolygon P ∧ closure W ⊆ P ∧ frontier P ⊆ U) :
    JordanEnclosure U := by
  intro W hW hconn hWc hWU
  obtain ⟨P, hP, hWP, hfront⟩ := construct W hW hconn hWc hWU
  have hbounded := hP.2.1
  have hPc : IsCompact (closure P) := by
    obtain ⟨R, hR⟩ := hbounded.closure.exists_norm_le
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset isClosed_closure ?_
    intro z hz
    simpa [mem_closedBall] using hR z hz
  exact ⟨P, hP, hWP, hPc, closure_subset_of_bounded_region_frontier_subset hbounded hU hsc hfront⟩

/-- The registered decomposition reduces to constructing the polygon
frontier and proving the normalized finite Bishop decomposition. -/
theorem crosscutDecomposition_of_polygon_frontiers_and_normalized_bishop
    (construct : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      ComplementMeetsOpenHalfPlanes U →
      ∀ W : Set Plane, FiniteSquareUnion W → IsPathConnected W →
      IsCompact (closure W) → closure W ⊆ U →
      ∃ P : Set Plane, JordanPolygon P ∧ closure W ⊆ P ∧ frontier P ⊆ U)
    (bishop : NormalizedBishopPolygonInput) : CrosscutDecomposition :=
  crosscutDecomposition_of_normalized_polygon_inputs
    (fun U hU hs hhalf => jordanEnclosure_of_frontier_construction hU hs
      (construct U hU hs hhalf)) bishop

end Mo510489
end BundlePart021


/- Source module: Mo510489.GridBoundary -/
section BundlePart022






/-!
# Finite line segments in a grid frontier

An invariant closed boundary contains an entire open grid edge as soon
as it contains a point of that edge. Closedness then includes its endpoints.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 hiding IsSimplyConnected

noncomputable section

private theorem exists_grid_gap (L : Finset ℝ) {t : ℝ} (ht : t ∉ L)
    (hlo : ∃ l ∈ L, l ≤ t) (hhi : ∃ r ∈ L, t ≤ r) :
    ∃ l ∈ L, ∃ r ∈ L, t ∈ Ioo l r ∧ ∀ x ∈ L, x ∉ Ioo l r := by
  classical
  let B := L.filter (fun x => x < t)
  let A := L.filter (fun x => t < x)
  obtain ⟨x, hx, hxt⟩ := hlo
  obtain ⟨y, hy, hty⟩ := hhi
  have hB : B.Nonempty := ⟨x, Finset.mem_filter.mpr
    ⟨hx, lt_of_le_of_ne hxt (fun h => ht (h ▸ hx))⟩⟩
  have hA : A.Nonempty := ⟨y, Finset.mem_filter.mpr
    ⟨hy, lt_of_le_of_ne hty (fun h => ht (h.symm ▸ hy))⟩⟩
  let l := B.max' hB
  let r := A.min' hA
  obtain ⟨hl, hlt⟩ := Finset.mem_filter.mp (B.max'_mem hB)
  obtain ⟨hr, htr⟩ := Finset.mem_filter.mp (A.min'_mem hA)
  refine ⟨l, hl, r, hr, ⟨hlt, htr⟩, fun z hz hzr => ?_⟩
  rcases lt_trichotomy z t with h | rfl | h
  · exact (not_lt_of_ge (B.le_max' z (Finset.mem_filter.mpr ⟨hz, h⟩))) hzr.1
  · exact ht hz
  · exact (not_lt_of_ge (A.min'_le z (Finset.mem_filter.mpr ⟨hz, h⟩))) hzr.2

/-- Move a point along one coordinate axis. -/
def replaceCoordinate (p : Plane) (i : Fin 2) (t : ℝ) : Plane :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp p) i t)

@[simp] theorem replaceCoordinate_same (p : Plane) (i : Fin 2) (t : ℝ) :
    replaceCoordinate p i t i = t := by simp [replaceCoordinate]

@[simp] theorem replaceCoordinate_ne (p : Plane) (i j : Fin 2) (t : ℝ) (h : j ≠ i) :
    replaceCoordinate p i t j = p j := by simp [replaceCoordinate, h]

private theorem lineMap_coordinate (a b : Plane) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap (k := ℝ) a b t i = (1 - t) * a i + t * b i := by
  simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem mem_segment_of_coordinate_between {p : Plane} {i : Fin 2} {l r : ℝ}
    (h : l < r) (hp : p i ∈ Icc l r) :
    p ∈ segment ℝ (replaceCoordinate p i l) (replaceCoordinate p i r) := by
  rw [segment_eq_image_lineMap]
  have hr := sub_pos.mpr h
  refine ⟨(p i - l) / (r - l), ⟨div_nonneg (sub_nonneg.mpr hp.1) hr.le,
    (div_le_iff₀ hr).mpr (by simpa using sub_le_sub_right hp.2 l)⟩, ?_⟩
  ext j
  rw [lineMap_coordinate]
  by_cases hj : j = i
  · subst j
    rw [replaceCoordinate_same, replaceCoordinate_same]
    field_simp [hr.ne']
    ring
  · rw [replaceCoordinate_ne _ _ _ _ hj, replaceCoordinate_ne _ _ _ _ hj]
    ring

private theorem closed_gap_segment_subset {L : Fin 2 → Finset ℝ} {F : Set Plane}
    (hclosed : IsClosed F) (hinv : InvariantUnderGrid L F)
    {p : Plane} (hp : p ∈ F) {i : Fin 2} {l r : ℝ}
    (hpI : p i ∈ Ioo l r) (hgap : ∀ x ∈ L i, x ∉ Ioo l r) :
    segment ℝ (replaceCoordinate p i l) (replaceCoordinate p i r) ⊆ F := by
  rw [← closure_openSegment]
  apply closure_minimal _ hclosed
  rw [openSegment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  apply hinv.move_inside_gap hp i _ hpI _ hgap
  · intro j hj
    rw [lineMap_coordinate, replaceCoordinate_ne _ _ _ _ hj, replaceCoordinate_ne _ _ _ _ hj]
    ring
  · rw [lineMap_coordinate, replaceCoordinate_same, replaceCoordinate_same]
    have hlr := sub_pos.mpr (hpI.1.trans hpI.2)
    exact ⟨by nlinarith only [mul_pos ht.1 hlr],
      by nlinarith only [mul_pos (sub_pos.mpr ht.2) hlr]⟩

/-- Points whose coordinates are both grid levels. -/
def gridVertices (L : Fin 2 → Finset ℝ) : Set Plane :=
  {p | ∀ i, p i ∈ L i}

private theorem gridVertices_finite (L : Fin 2 → Finset ℝ) : (gridVertices L).Finite := by
  let f (p : gridVertices L) (i : Fin 2) : ↥(L i) := ⟨p.val i, p.property i⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg Subtype.val (congrFun h i)
  have : Finite (gridVertices L) := Finite.of_injective f hf
  exact Set.toFinite _

/-- An oriented edge between consecutive levels, with both endpoints on the grid. -/
def IsGridEdge (L : Fin 2 → Finset ℝ) (a b : Plane) : Prop :=
  a ∈ gridVertices L ∧ b ∈ gridVertices L ∧
    ∃ i : Fin 2, a i < b i ∧ (∀ j, j ≠ i → a j = b j) ∧
      ∀ x ∈ L i, x ∉ Ioo (a i) (b i)

/-- A closed invariant subset supported by finitely many grid lines is a
finite union of elementary grid edges, provided its coordinates lie
between grid levels. Grid vertices may be listed as degenerate segments. -/
theorem exists_elementary_segments_of_grid_invariance {L : Fin 2 → Finset ℝ} {F : Set Plane}
    (hclosed : IsClosed F) (hinv : InvariantUnderGrid L F)
    (hsupport : ∀ p ∈ F, ∃ i, p i ∈ L i)
    (hbounds : ∀ p ∈ F, ∀ i, ∃ a ∈ L i, ∃ b ∈ L i, p i ∈ Icc a b) :
    ∃ s : Finset (Plane × Plane),
      (∀ z ∈ s, (z.1 = z.2 ∧ z.1 ∈ gridVertices L) ∨ IsGridEdge L z.1 z.2) ∧
      F = ⋃ z ∈ s, segment ℝ z.1 z.2 := by
  classical
  let good := {z : Plane × Plane | z.1 ∈ gridVertices L ∧ z.2 ∈ gridVertices L ∧
    (z.1 = z.2 ∨ IsGridEdge L z.1 z.2) ∧ segment ℝ z.1 z.2 ⊆ F}
  have hf : good.Finite := ((gridVertices_finite L).prod (gridVertices_finite L)).subset
    (fun _ hz => ⟨hz.1, hz.2.1⟩)
  let s := hf.toFinset
  have hs (z : Plane × Plane) : z ∈ s ↔ z ∈ good := hf.mem_toFinset
  refine ⟨s, fun z hz => ?_, ?_⟩
  · have hz' := (hs z).mp hz
    exact hz'.2.2.1.imp (fun h => ⟨h, hz'.1⟩) id
  apply subset_antisymm
  · intro p hp
    have hgoal (a b : Plane) (ha : a ∈ gridVertices L) (hb : b ∈ gridVertices L)
        (haxis : a = b ∨ IsGridEdge L a b) (hF : segment ℝ a b ⊆ F)
        (hpseg : p ∈ segment ℝ a b) : p ∈ ⋃ z ∈ s, segment ℝ z.1 z.2 :=
      mem_iUnion.mpr ⟨(a, b), mem_iUnion.mpr ⟨(hs _).mpr ⟨ha, hb, haxis, hF⟩, hpseg⟩⟩
    by_cases hvertex : p ∈ gridVertices L
    · exact hgoal p p hvertex hvertex (Or.inl rfl) (by simpa [segment_same] using hp)
        (left_mem_segment ℝ _ _)
    · change ¬ ∀ i, p i ∈ L i at hvertex
      obtain ⟨i, hi⟩ := not_forall.mp hvertex
      obtain ⟨j, hj⟩ := hsupport p hp
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨a, ha, b, hb, hab⟩ := hbounds p hp i
      obtain ⟨l, hl, r, hr, hpI, hgap⟩ := exists_grid_gap (L i) hi ⟨a, ha, hab.1⟩ ⟨b, hb, hab.2⟩
      have hreplace (t : ℝ) (ht : t ∈ L i) : replaceCoordinate p i t ∈ gridVertices L := by
        intro k
        by_cases hk : k = i
        · subst k
          simpa using ht
        · have he : k = j := by
            fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
          subst k
          simpa [replaceCoordinate_ne _ _ _ _ hji] using hj
      have haxis : IsGridEdge L (replaceCoordinate p i l) (replaceCoordinate p i r) := by
        refine ⟨hreplace _ hl, hreplace _ hr, i, ?_, ?_, ?_⟩
        · simpa only [replaceCoordinate_same] using hpI.1.trans hpI.2
        · intro k hk
          simp [replaceCoordinate_ne _ _ _ _ hk]
        · simpa only [replaceCoordinate_same] using hgap
      exact hgoal _ _ (hreplace _ hl) (hreplace _ hr) (Or.inr haxis)
        (closed_gap_segment_subset hclosed hinv hp hpI hgap)
        (mem_segment_of_coordinate_between (hpI.1.trans hpI.2) (mem_Icc_of_Ioo hpI))
  · intro p hp
    obtain ⟨z, hz⟩ := mem_iUnion.mp hp
    obtain ⟨hzs, hzp⟩ := mem_iUnion.mp hz
    exact ((hs z).mp hzs).2.2.2 hzp

private theorem opposite_axis_ne (i : Fin 2) : 1 - i ≠ i := by
  fin_cases i <;> decide

theorem IsGridEdge.axis_aligned {L : Fin 2 → Finset ℝ} {a b : Plane} (h : IsGridEdge L a b) :
    ∃ i, a i = b i := by
  obtain ⟨_, _, i, _, he, _⟩ := h
  exact ⟨1 - i, he _ (opposite_axis_ne i)⟩

theorem segment_coordinate {a b q : Plane} {i : Fin 2}
    (hab : a i < b i) (he : ∀ j, j ≠ i → a j = b j) (hq : q ∈ segment ℝ a b) :
    q i ∈ Icc (a i) (b i) ∧ ∀ j, j ≠ i → q j = a j := by
  rw [segment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  constructor
  · rw [lineMap_coordinate]
    have hd := sub_pos.mpr hab
    exact ⟨by nlinarith only [mul_nonneg ht.1 hd.le],
      by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hd.le]⟩
  · intro j hj
    rw [lineMap_coordinate, ← he j hj]
    ring

private theorem openSegment_coordinate {a b q : Plane} {i : Fin 2} (hab : a i < b i)
    (hq : q ∈ openSegment ℝ a b) : q i ∈ Ioo (a i) (b i) := by
  rw [openSegment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  rw [lineMap_coordinate]
  have hd := sub_pos.mpr hab
  exact ⟨by nlinarith only [mul_pos ht.1 hd],
    by nlinarith only [mul_pos (sub_pos.mpr ht.2) hd]⟩

/-- If a point of the edge lies between a grid vertex and the next level in
one coordinate, the edge is incident to that vertex. -/
theorem IsGridEdge.endpoint_of_nearby_point {L : Fin 2 → Finset ℝ} {a b p q : Plane}
    (hab : IsGridEdge L a b) {i : Fin 2} (hp : p ∈ gridVertices L)
    (hq : q ∈ segment ℝ a b) (hqi : q i ∉ L i)
    (hsame : ∀ j, j ≠ i → q j = p j)
    (hnear : ∀ u ∈ L i, u ∈ uIcc (p i) (q i) → u = p i) :
    p = a ∨ p = b := by
  obtain ⟨ha, hb, j, hj, hjother, hgap⟩ := hab
  have hqj := segment_coordinate hj hjother hq
  have hji : j = i := by
    by_contra h
    exact hqi (hqj.2 i (Ne.symm h) ▸ ha i)
  subst j
  have hleft : a i < q i := lt_of_le_of_ne hqj.1.1 (fun h => hqi (h ▸ ha i))
  have hright : q i < b i := lt_of_le_of_ne hqj.1.2 (fun h => hqi (h.symm ▸ hb i))
  have hcoord : p i = a i ∨ p i = b i := by
    by_cases h : p i ≤ q i
    · have hpa : p i ≤ a i := le_of_not_gt
        (fun hlt => hgap _ (hp i) ⟨hlt, h.trans_lt hright⟩)
      exact Or.inl ((hnear _ (ha i) (by rw [uIcc_of_le h]; exact ⟨hpa, hleft.le⟩)).symm)
    · have h' := (lt_of_not_ge h).le
      have hbp : b i ≤ p i := le_of_not_gt
        (fun hlt => hgap _ (hp i) ⟨hleft.trans_le h', hlt⟩)
      exact Or.inr ((hnear _ (hb i) (by rw [uIcc_of_ge h']; exact ⟨hright.le, hbp⟩)).symm)
  rcases hcoord with hap | hbp
  · left
    ext k
    by_cases hk : k = i
    · exact hk.symm ▸ hap
    · exact (hsame k hk).symm.trans (hqj.2 k hk)
  · right
    ext k
    by_cases hk : k = i
    · exact hk.symm ▸ hbp
    · exact (hsame k hk).symm.trans ((hqj.2 k hk).trans (hjother k hk))

/-- An elementary grid edge's open interior is disjoint from every other
elementary edge, including that other edge's endpoints. -/
theorem IsGridEdge.disjoint_openSegment {L : Fin 2 → Finset ℝ} {a b c d : Plane}
    (hab : IsGridEdge L a b) (hcd : IsGridEdge L c d) (hne : (a, b) ≠ (c, d)) :
    Disjoint (openSegment ℝ a b) (segment ℝ c d) := by
  apply Set.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨ha, hb, i, hi, hsame, hgap⟩ := hab
  obtain ⟨hc, hd, j, hj, hsame', hgap'⟩ := hcd
  have haqb := openSegment_coordinate hi hq
  have haq := (segment_coordinate hi hsame (openSegment_subset_segment ℝ a b hq)).2
  have hcqd := segment_coordinate hj hsame' hq'
  by_cases hij : i = j
  · subst j
    have hca : c i ≤ a i := by
      by_contra! h
      exact hgap _ (hc i) ⟨h, hcqd.1.1.trans_lt haqb.2⟩
    have hbd : b i ≤ d i := by
      by_contra! h
      exact hgap _ (hd i) ⟨haqb.1.trans_le hcqd.1.2, h⟩
    have hac : a i = c i := hca.antisymm' (le_of_not_gt (fun h =>
      hgap' _ (ha i) ⟨h, hi.trans_le hbd⟩))
    have hdb : b i = d i := hbd.antisymm (le_of_not_gt (fun h =>
      hgap' _ (hb i) ⟨hca.trans_lt hi, h⟩))
    have he₁ : a = c := by
      ext k
      by_cases hk : k = i
      · exact hk.symm ▸ hac
      · exact (haq k hk).symm.trans (hcqd.2 k hk)
    have he₂ : b = d := by
      ext k
      by_cases hk : k = i
      · exact hk.symm ▸ hdb
      · rw [← hsame k hk, ← hsame' k hk, he₁]
    exact hne (Prod.ext he₁ he₂)
  · exact hgap _ (hcqd.2 i hij ▸ hc i) haqb

/-- Distinct elementary edges intersect only at shared endpoints. -/
theorem IsGridEdge.inter_segment_subset_endpoints {L : Fin 2 → Finset ℝ} {a b c d : Plane}
    (hab : IsGridEdge L a b) (hcd : IsGridEdge L c d) (hne : (a, b) ≠ (c, d)) :
    segment ℝ a b ∩ segment ℝ c d ⊆ ({a, b} : Set Plane) ∩ {c, d} := by
  intro q hq
  have hend (x y z w : Plane) (hs : q ∈ segment ℝ x y)
      (hd : Disjoint (openSegment ℝ x y) (segment ℝ z w))
      (ht : q ∈ segment ℝ z w) : q ∈ ({x, y} : Set Plane) := by
    rw [← insert_endpoints_openSegment] at hs
    obtain h | h := mem_insert_iff.mp hs
    · exact Or.inl h
    · obtain h | h := mem_insert_iff.mp h
      · exact Or.inr h
      · exact False.elim (disjoint_left.mp hd h ht)
  exact ⟨hend a b c d hq.1 (hab.disjoint_openSegment hcd hne) hq.2,
    hend c d a b hq.2 (hcd.disjoint_openSegment hab hne.symm) hq.1⟩

private theorem closure_openSquare_coordinate_le {p c : Plane} {r : ℝ}
    (hp : p ∈ closure (openSquare c r)) (i : Fin 2) : p i ∈ Icc (c i - r) (c i + r) := by
  let S := (fun x : Plane => x i) ⁻¹' Icc (c i - r) (c i + r)
  have ho : IsClosed S := isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
  have hsub : openSquare c r ⊆ S := by
    intro z hz
    have hz' := hz i
    rw [Real.dist_eq, abs_lt] at hz'
    exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  exact closure_minimal hsub ho hp

/-- A compact subset of the original domain fits inside a bounded open
enclosure with connected exterior and a finite elementary grid frontier. -/
theorem exists_relativelyCompact_segment_frontier_enclosure
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set Plane) (L : Fin 2 → Finset ℝ) (edges : Finset (Plane × Plane)), IsOpen V ∧ K ⊆ V ∧
      IsCompact (closure V) ∧ closure V ⊆ U ∧ IsConnected Vᶜ ∧
      (∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2) ∧
      frontier V = (⋃ e ∈ edges, segment ℝ e.1 e.2) ∧
      ∃ squares : Finset (Plane × ℝ), (∀ c ∈ squares, 0 < c.2) ∧
        (∀ c ∈ squares, ∀ d ∈ squares, c ≠ d → ∀ i : Fin 2,
          Disjoint (squareEdgeCoordinates c.1 c.2 i) (squareEdgeCoordinates d.1 d.2 i)) ∧
        let W := ⋃ c ∈ squares, openSquare c.1 c.2
        K ⊆ W ∧ IsPathConnected W ∧ closure W ⊆ U ∧ frontier V ⊆ frontier W ∧
          ∃ a ∈ (closure W)ᶜ, V = (closure (connectedComponentIn (closure W)ᶜ a))ᶜ := by
  classical
  obtain ⟨s, hpos, hgen, hWpath, hKW, hWc, hWU⟩ :=
    exists_generalPosition_square_neighborhood hU
      (simplyConnected_of_registered hsc).isPathConnected hK hKU
  let W := ⋃ c ∈ s, openSquare c.1 c.2
  have hs : W = ⋃ c ∈ s, openSquare c.1 c.2 := rfl
  have hWo : IsOpen W := isOpen_iUnion fun c => isOpen_iUnion fun _ => isOpen_openSquare c.1 c.2
  obtain ⟨V, hVo, hVb, hWV, hfront, hconn, a, ha, heq⟩ :=
    exists_component_enclosure_with_connected_exterior hWc
  let L (i : Fin 2) := insert (a i) (s.biUnion fun q => {q.1 i - q.2, q.1 i + q.2})
  have hL (j : Plane × ℝ) (hj : j ∈ s) (i : Fin 2) :
      squareEdgeCoordinates j.1 j.2 i ⊆ L i := by
    intro t ht
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨j, hj, by simpa [squareEdgeCoordinates] using ht⟩)
  have hinvW : InvariantUnderGrid L W := by
    rw [hs]
    exact invariantUnderGrid_square_union s Prod.fst Prod.snd L hL
  have hinvE : InvariantUnderGrid L (connectedComponentIn (closure W)ᶜ a) :=
    (hinvW.closure.compl).connectedComponentIn ha (fun i => Finset.mem_insert_self _ _)
  have hinv : InvariantUnderGrid L (frontier V) := by
    rw [heq]
    exact (hinvE.closure.compl).frontier
  have hfrontW : frontier V ⊆ frontier W := by
    intro z hz
    refine ⟨hfront hz, fun hzi => ?_⟩
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hVo) hz)
      (hWV (interior_mono subset_closure hzi))
  have hsupport (p : Plane) (hp : p ∈ frontier V) : ∃ i, p i ∈ L i := by
    have hp' := hfrontW hp
    rw [hs] at hp'
    obtain ⟨j, hj, i, hpj⟩ := frontier_finite_square_union_on_supporting_lines
      s Prod.fst Prod.snd hp'
    exact ⟨i, hL j hj i hpj⟩
  have hbound (p : Plane) (hp : p ∈ frontier V) (i : Fin 2) :
      ∃ l ∈ L i, ∃ r ∈ L i, p i ∈ Icc l r := by
    have hl := hfront hp
    rw [s.closure_biUnion] at hl
    obtain ⟨j, hj⟩ := mem_iUnion.mp hl
    obtain ⟨hjs, hpj⟩ := mem_iUnion.mp hj
    exact ⟨j.1 i - j.2, hL j hjs i (Or.inl rfl), j.1 i + j.2, hL j hjs i (Or.inr rfl),
      closure_openSquare_coordinate_le hpj i⟩
  obtain ⟨edges, haxis, hf⟩ :=
    exists_elementary_segments_of_grid_invariance isClosed_frontier hinv hsupport hbound
  have hVc : IsCompact (closure V) := by
    obtain ⟨R, hR⟩ := hVb.closure.exists_norm_le
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset isClosed_closure ?_
    intro z hz
    simpa [mem_closedBall] using hR z hz
  exact ⟨V, L, edges, hVo, hKW.trans ((interior_maximal subset_closure hWo).trans hWV),
    hVc, closure_subset_of_bounded_region_frontier_subset hVb hU hsc (hfront.trans hWU),
    hconn, haxis, hf, s, hpos, hgen, hKW, hWpath, hWU, hfrontW, a, ha, heq⟩

end

end Mo510489
end BundlePart022


/- Source module: Mo510489.FilledQuadrants -/
section BundlePart023



/-!
# Quadrants and the exterior component

Adjacent empty quadrants communicate through an open half-box. This allows
the quadrant labels of a square neighborhood to be transferred through filling.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489
open scoped Topology

/-- Reverse the sign in one coordinate. -/
def flip (d : Fin 2 → Bool) (i : Fin 2) : Fin 2 → Bool :=
  Function.update d i (!d i)

private def halfInterval (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i j : Fin 2) : Set ℝ :=
  if j = i then Ioo (p j - δ) (p j + δ)
  else if d j then Ioo (p j) (p j + δ) else Ioo (p j - δ) (p j)

/-- Neighboring quadrants and the open ray between them. -/
def nearHalfBox (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) : Set Plane :=
  ⋂ j : Fin 2, (fun z : Plane => z j) ⁻¹' halfInterval p δ d i j

theorem mem_nearHalfBox_of_ray {p q : Plane} {δ : ℝ} {d : Fin 2 → Bool} {i : Fin 2}
    (hδ : 0 < δ) (hi : q i = p i)
    (hside : ∀ j, j ≠ i → if d j then q j ∈ Ioo (p j) (p j + δ)
      else q j ∈ Ioo (p j - δ) (p j)) : q ∈ nearHalfBox p δ d i := by
  apply mem_iInter.mpr
  intro j
  change q j ∈ halfInterval p δ d i j
  by_cases h : j = i
  · subst j
    rw [halfInterval, if_pos rfl, hi]
    exact ⟨by linarith, by linarith⟩
  · rw [halfInterval, if_neg h]
    have hj := hside j h
    cases hd : d j <;> simpa only [hd, Bool.false_eq_true, ↓reduceIte] using hj

private theorem isOpen_nearHalfBox (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) :
    IsOpen (nearHalfBox p δ d i) := by
  apply isOpen_iInter_of_finite
  intro j
  apply IsOpen.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j)
  unfold halfInterval
  split
  · exact isOpen_Ioo
  · split <;> exact isOpen_Ioo

private theorem convex_nearHalfBox (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) :
    Convex ℝ (nearHalfBox p δ d i) := by
  apply convex_iInter
  intro j
  have h : Convex ℝ (halfInterval p δ d i j) := by
    unfold halfInterval
    split
    · exact convex_Ioo _ _
    · split <;> exact convex_Ioo _ _
  exact h.linear_preimage (EuclideanSpace.projₗ j)

private theorem openMap_coordinate (i : Fin 2) :
    IsOpenMap (fun z : Plane => z i) :=
  (isOpenMap_eval i).comp (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isOpenMap

private theorem inNearQuadrant_subset_halfBox {p z : Plane} {δ : ℝ}
    {d : Fin 2 → Bool} (i : Fin 2) (hz : InNearQuadrant p z δ d) :
    z ∈ nearHalfBox p δ d i := by
  apply mem_iInter.mpr
  intro j
  change z j ∈ halfInterval p δ d i j
  by_cases hji : j = i
  · subst j
    rw [halfInterval, if_pos rfl]
    have hi := hz i
    cases h : d i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hi <;>
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · rw [halfInterval, if_neg hji]
    exact (by cases h : d j <;> simpa [h, mem_Ioo] using hz j)

private theorem nearHalfBox_flip (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) :
    nearHalfBox p δ (flip d i) i = nearHalfBox p δ d i := by
  unfold nearHalfBox
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [halfInterval]
  · simp [halfInterval, flip, hj]

private theorem nearHalfBox_cases {p z : Plane} {δ : ℝ} {d : Fin 2 → Bool} {i : Fin 2}
    (hz : z ∈ nearHalfBox p δ d i) (hne : z i ≠ p i) :
    InNearQuadrant p z δ d ∨ InNearQuadrant p z δ (flip d i) := by
  have hcoord (j : Fin 2) := mem_iInter.mp hz j
  have hcentral := hcoord i
  change z i ∈ halfInterval p δ d i i at hcentral
  rw [halfInterval, if_pos rfl] at hcentral
  have hother (j : Fin 2) (hj : j ≠ i) := hcoord j
  have hcase (f : Fin 2 → Bool) (hf : ∀ j, j ≠ i → f j = d j)
      (hs : if f i then p i < z i ∧ z i < p i + δ else p i - δ < z i ∧ z i < p i) :
      InNearQuadrant p z δ f := by
    intro j
    by_cases hj : j = i
    · subst j
      exact hs
    · have h := hother j hj
      change z j ∈ halfInterval p δ d i j at h
      rw [halfInterval, if_neg hj] at h
      rw [hf j hj]
      cases hd : d j <;> simpa [hd, mem_Ioo] using h
  rcases lt_or_gt_of_ne hne with hl | hr
  · cases hd : d i
    · exact Or.inl (hcase d (fun _ _ => rfl) (by simpa [hd] using And.intro hcentral.1 hl))
    · exact Or.inr (hcase (flip d i) (fun j hj => by simp [flip, hj])
        (by simpa [flip, hd] using And.intro hcentral.1 hl))
  · cases hd : d i
    · exact Or.inr (hcase (flip d i) (fun j hj => by simp [flip, hj])
        (by simpa [flip, hd] using And.intro hr hcentral.2))
    · exact Or.inl (hcase d (fun _ _ => rfl) (by simpa [hd] using And.intro hr hcentral.2))

private theorem nearHalfBox_subset_compl_closure {W : Set Plane}
    {p : Plane} {δ : ℝ} {d : Fin 2 → Bool} {i : Fin 2} (hW : IsOpen W)
    (h₁ : ∀ z, InNearQuadrant p z δ d → z ∉ W)
    (h₂ : ∀ z, InNearQuadrant p z δ (flip d i) → z ∉ W) :
    nearHalfBox p δ d i ⊆ (closure W)ᶜ := by
  have hO := isOpen_nearHalfBox p δ d i
  have hDense : Dense {z : Plane | z i ≠ p i} := (dense_compl_singleton (p i)).preimage
    (openMap_coordinate i)
  have hdis : Disjoint (nearHalfBox p δ d i) W := by
    apply Set.disjoint_left.mpr
    intro z hz hzW
    obtain ⟨u, ⟨hu, huW⟩, hne⟩ :=
      hDense.inter_open_nonempty _ (hO.inter hW) ⟨z, hz, hzW⟩
    rcases nearHalfBox_cases hu hne with h | h
    · exact h₁ u h huW
    · exact h₂ u h huW
  have hc : closure W ⊆ (nearHalfBox p δ d i)ᶜ :=
    closure_minimal hdis.symm.subset_compl_right hO.isClosed_compl
  exact fun z hz hcl => hc hcl hz

/-- The open half-box between two empty quadrants is in the same component
of the complement of the closed square neighborhood. -/
theorem adjacent_empty_quadrants_in_same_component {W : Set Plane}
    {p x : Plane} {δ : ℝ} {d : Fin 2 → Bool} (i : Fin 2)
    (hW : IsOpen W) (hx : InNearQuadrant p x δ d)
    (h₁ : ∀ z, InNearQuadrant p z δ d → z ∉ W)
    (h₂ : ∀ z, InNearQuadrant p z δ (Function.update d i (!d i)) → z ∉ W) :
    nearHalfBox p δ d i ⊆ connectedComponentIn (closure W)ᶜ x :=
  (convex_nearHalfBox p δ d i).isPreconnected.subset_connectedComponentIn
    (inNearQuadrant_subset_halfBox i hx) (nearHalfBox_subset_compl_closure hW h₁ h₂)

private theorem nearQuadrant_nonempty (p : Plane) {δ : ℝ} (hδ : 0 < δ)
    (d : Fin 2 → Bool) : ∃ z, InNearQuadrant p z δ d := by
  refine ⟨WithLp.toLp 2 (fun i => if d i then p i + δ / 2 else p i - δ / 2), ?_⟩
  intro i
  change (if d i then p i < (if d i then p i + δ / 2 else p i - δ / 2) ∧
    (if d i then p i + δ / 2 else p i - δ / 2) < p i + δ
    else p i - δ < (if d i then p i + δ / 2 else p i - δ / 2) ∧
    (if d i then p i + δ / 2 else p i - δ / 2) < p i)
  cases d i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

private theorem bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem empty_near_quadrants_share_component {ι : Type*} {s : Finset ι}
    {p x y : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    {d e : Fin 2 → Bool} (hx : InNearQuadrant p x δ d) (hy : InNearQuadrant p y δ e)
    (hd : ¬ SquareUnionAdmitsQuadrant s p c r d) (he : ¬ SquareUnionAdmitsQuadrant s p c r e) :
    y ∈ connectedComponentIn (closure W)ᶜ x := by
  have hmiss {f} (hf : ¬ SquareUnionAdmitsQuadrant s p c r f) :
      ∀ z, InNearQuadrant p z δ f → z ∉ W := fun z hz hw => hf ((hdesc f z hz).mp hw)
  have adjacent {f : Fin 2 → Bool} (i : Fin 2) {u v : Plane}
      (hu : InNearQuadrant p u δ f) (hv : InNearQuadrant p v δ (flip f i))
      (hf : ¬ SquareUnionAdmitsQuadrant s p c r f)
      (hg : ¬ SquareUnionAdmitsQuadrant s p c r (flip f i)) :
      v ∈ connectedComponentIn (closure W)ᶜ u := by
    apply adjacent_empty_quadrants_in_same_component i hW hu (hmiss hf) (hmiss hg)
    rw [← nearHalfBox_flip p δ f i]
    exact inNearQuadrant_subset_halfBox i hv
  by_cases h₀ : d 0 = e 0
  · by_cases h₁ : d 1 = e 1
    · have hde : d = e := by funext j; fin_cases j; exacts [h₀, h₁]
      subst e
      exact nearQuadrant_subset_component_of_unoccupied hx (hmiss hd) hy
    · have hef : flip d 1 = e := by
        funext j
        fin_cases j
        · simpa [flip] using h₀
        · simpa [flip] using bool_not_eq_of_ne h₁
      subst e
      exact adjacent 1 hx hy hd he
  · by_cases h₁ : d 1 = e 1
    · have hef : flip d 0 = e := by
        funext j
        fin_cases j
        · simpa [flip] using bool_not_eq_of_ne h₀
        · simpa [flip] using h₁
      subst e
      exact adjacent 0 hx hy hd he
    · have hleft : flip (flip d 0) 1 = e := by
        funext j
        fin_cases j
        · simpa [flip] using bool_not_eq_of_ne h₀
        · simpa [flip] using bool_not_eq_of_ne h₁
      have hright : flip (flip d 1) 0 = e := by
        funext j
        fin_cases j
        · simpa [flip] using bool_not_eq_of_ne h₀
        · simpa [flip] using bool_not_eq_of_ne h₁
      have hback : flip (flip d 0) 0 = d := by
        funext j
        fin_cases j <;> simp [flip]
      have bridge (i j : Fin 2) (hij : flip (flip d i) j = e)
          (hf : ¬ SquareUnionAdmitsQuadrant s p c r (flip d i)) :
          y ∈ connectedComponentIn (closure W)ᶜ x := by
        obtain ⟨z, hz⟩ := nearQuadrant_nonempty p hδ (flip d i)
        have hxz := adjacent i hx hz hd hf
        rw [connectedComponentIn_eq hxz]
        exact adjacent j hz (hij ▸ hy) hf (hij ▸ he)
      by_cases hf : SquareUnionAdmitsQuadrant s p c r (flip d 0)
      · apply bridge 1 0 hright
        intro hg
        apply no_opposite_blocked_quadrants hr hgen 0
          (show flip d 0 0 ≠ flip d 1 0 by simp [flip]) hf hg
        · change ¬ SquareUnionAdmitsQuadrant s p c r (flip (flip d 0) 0)
          rwa [hback]
        · change ¬ SquareUnionAdmitsQuadrant s p c r (flip (flip d 1) 0)
          rwa [hright]
      · exact bridge 0 1 hleft hf

private theorem exists_near_quadrant_in_open {E : Set Plane} {p : Plane} {δ : ℝ}
    (hδ : 0 < δ) (hE : IsOpen E) (hpE : p ∈ closure E) :
    ∃ d z, InNearQuadrant p z δ d ∧ z ∈ E := by
  have hδball : (ball p δ ∩ E).Nonempty := mem_closure_iff_nhds.mp hpE _ (ball_mem_nhds p hδ)
  have hDense (i : Fin 2) : Dense {z : Plane | z i ≠ p i} :=
    (dense_compl_singleton (p i)).preimage (openMap_coordinate i)
  have hopen (i : Fin 2) : IsOpen {z : Plane | z i ≠ p i} :=
    isClosed_singleton.isOpen_compl.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
  obtain ⟨z, ⟨hzball, hzE⟩, hz₀, hz₁⟩ := ((hDense 0).inter_of_isOpen_right (hDense 1)
    (hopen 1)).inter_open_nonempty _ (isOpen_ball.inter hE) hδball
  refine ⟨fun i => decide (p i < z i), z, ?_, hzE⟩
  intro i
  have hne : z i ≠ p i := by fin_cases i; exacts [hz₀, hz₁]
  have hi : dist (z i) (p i) < δ :=
    (PiLp.dist_apply_le z p i).trans_lt (mem_ball.mp hzball)
  rw [Real.dist_eq, abs_lt] at hi
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [decide_eq_false (not_lt_of_ge h.le), Bool.false_eq_true, ↓reduceIte]
    exact ⟨by linarith [hi.1], h⟩
  · simp only [decide_eq_true h, ↓reduceIte]
    exact ⟨h, by linarith [hi.2]⟩

/-- At a boundary point after filling, every empty quadrant is in the exterior
component and every occupied quadrant is in the filled open set. -/
theorem filled_frontier_quadrants {ι : Type*} {s : Finset ι}
    {p a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ)
    {d : Fin 2 → Bool} {z : Plane} (hz : InNearQuadrant p z δ d) :
    (z ∈ (closure (connectedComponentIn (closure W)ᶜ a))ᶜ ↔
      SquareUnionAdmitsQuadrant s p c r d) ∧
    (z ∈ connectedComponentIn (closure W)ᶜ a ↔
      ¬ SquareUnionAdmitsQuadrant s p c r d) := by
  let E := connectedComponentIn (closure W)ᶜ a
  have he : E ⊆ (closure W)ᶜ := connectedComponentIn_subset _ _
  have heW : E ⊆ Wᶜ := he.trans (compl_subset_compl.mpr subset_closure)
  have hcl : closure E ⊆ Wᶜ := closure_minimal heW hW.isClosed_compl
  have hE : z ∈ E ↔ ¬ SquareUnionAdmitsQuadrant s p c r d := by
    refine ⟨fun h hd => heW h ((hdesc d z hz).mpr hd), fun hd => ?_⟩
    have hpE : p ∈ closure E := by
      change p ∈ frontier (closure E)ᶜ at hp
      rw [frontier_compl] at hp
      simpa only [closure_closure] using frontier_subset_closure hp
    obtain ⟨f, u, hu, huE⟩ := exists_near_quadrant_in_open hδ
      isClosed_closure.isOpen_compl.connectedComponentIn hpE
    have hf : ¬ SquareUnionAdmitsQuadrant s p c r f :=
      fun h => heW huE ((hdesc f u hu).mpr h)
    change z ∈ connectedComponentIn (closure W)ᶜ a
    rw [connectedComponentIn_eq huE]
    exact empty_near_quadrants_share_component hW hδ hr hgen hdesc hu hz hf hd
  refine ⟨⟨?_, fun hd hc => hcl hc ((hdesc d z hz).mpr hd)⟩, hE⟩
  exact fun hin => not_not.mp (fun hd => hin (subset_closure (hE.mpr hd)))

private theorem ray_mem_closure_quadrant {p q : Plane} {δ : ℝ} {d : Fin 2 → Bool}
    {i : Fin 2} (hδ : 0 < δ) (hq : q ∈ nearHalfBox p δ d i) (hqi : q i = p i) :
    q ∈ closure {z | InNearQuadrant p z δ d} := by
  obtain ⟨x, hx⟩ := nearQuadrant_nonempty p hδ d
  apply closure_mono (t := {z | InNearQuadrant p z δ d})
    (s := openSegment ℝ q x) _ (segment_subset_closure_openSegment (left_mem_segment ℝ q x))
  rw [openSegment_eq_image_lineMap]
  rintro z ⟨t, ht, rfl⟩
  intro j
  have hxj := hx j
  have hseg : (AffineMap.lineMap q x t) j = (1 - t) * q j + t * x j := by
    rw [AffineMap.lineMap_apply_module]
    rfl
  by_cases hji : j = i
  · subst j
    rw [hseg, hqi]
    cases hd : d i <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hxj ⊢ <;>
      constructor <;> nlinarith only [ht.1, ht.2, hδ, hxj.1, hxj.2,
        mul_pos ht.1 (sub_pos.mpr hxj.1), mul_pos ht.1 (sub_pos.mpr hxj.2),
        mul_pos (sub_pos.mpr ht.2) hδ]
  · have hqj := mem_iInter.mp hq j
    change q j ∈ halfInterval p δ d i j at hqj
    rw [halfInterval, if_neg hji] at hqj
    rw [hseg]
    cases hd : d j <;> simp only [hd, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hxj hqj ⊢ <;>
      constructor <;> nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hqj.1),
        mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hqj.2),
        mul_pos ht.1 (sub_pos.mpr hxj.1), mul_pos ht.1 (sub_pos.mpr hxj.2)]

/-- A point on an open coordinate ray is on the filled frontier precisely
when the quadrants next to it have different occupancy. -/
theorem filled_frontier_ray_iff {ι : Type*} {s : Finset ι}
    {p q a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ)
    {d : Fin 2 → Bool} {i : Fin 2} (hq : q ∈ nearHalfBox p δ d i) (hqi : q i = p i) :
    q ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ ↔
      ¬ (SquareUnionAdmitsQuadrant s p c r d ↔ SquareUnionAdmitsQuadrant s p c r (flip d i)) := by
  let E := connectedComponentIn (closure W)ᶜ a
  let V : Set Plane := (closure E)ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl.connectedComponentIn
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hside {f : Fin 2 → Bool} {z : Plane} (hz : InNearQuadrant p z δ f) :=
    filled_frontier_quadrants hW hδ hr hgen hdesc hp hz
  have hq₁ := ray_mem_closure_quadrant hδ hq hqi
  have hq₂ : q ∈ closure {z | InNearQuadrant p z δ (flip d i)} :=
    ray_mem_closure_quadrant hδ ((nearHalfBox_flip p δ d i).symm ▸ hq) hqi
  change q ∈ frontier V ↔ _
  rw [frontier_eq_closure_inter_closure]
  have occupies {f : Fin 2 → Bool} (hf : SquareUnionAdmitsQuadrant s p c r f) :
      {z | InNearQuadrant p z δ f} ⊆ V := fun _ hz => (hside hz).1.mpr hf
  have empty {f : Fin 2 → Bool} (hf : ¬ SquareUnionAdmitsQuadrant s p c r f) :
      {z | InNearQuadrant p z δ f} ⊆ E := fun _ hz => (hside hz).2.mpr hf
  constructor
  · intro hf hab
    by_cases hd : SquareUnionAdmitsQuadrant s p c r d
    · have hn : q ∈ V := nearHalfBox_subset_compl_closure hE
        (fun z hz he => occupies hd hz (subset_closure he))
        (fun z hz he => occupies (hab.mp hd) hz (subset_closure he)) hq
      exact (closure_minimal (Subset.rfl : Vᶜ ⊆ Vᶜ) hV.isClosed_compl hf.2) hn
    · have he := empty (mt hab.mpr hd)
      have hn : q ∈ (closure V)ᶜ := nearHalfBox_subset_compl_closure hV
        (fun z hz hv => hv (subset_closure (empty hd hz)))
        (fun z hz hv => hv (subset_closure (he hz))) hq
      exact hn hf.1
  · intro hne
    have hEV : E ⊆ Vᶜ := fun _ he hv => hv (subset_closure he)
    by_cases hd : SquareUnionAdmitsQuadrant s p c r d
    · have hf : ¬ SquareUnionAdmitsQuadrant s p c r (flip d i) :=
        fun hf => hne ⟨fun _ => hf, fun _ => hd⟩
      exact ⟨closure_mono (occupies hd) hq₁, closure_mono ((empty hf).trans hEV) hq₂⟩
    · have hf : SquareUnionAdmitsQuadrant s p c r (flip d i) :=
        not_not.mp fun hf => hne ⟨fun h => (hd h).elim, fun h => (hf h).elim⟩
      exact ⟨closure_mono (occupies hf) hq₂, closure_mono ((empty hd).trans hEV) hq₁⟩

private theorem all_labels_eq_of_no_transition (a b c d : Bool) :
    quadrantTransitionCount a b c d = 0 → a = b ∧ a = c ∧ a = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The occupancy labels at a filled boundary point have exactly two
transitions. Together with the ray criterion, these are the two boundary rays. -/
theorem filled_frontier_transition_count {ι : Type*} {s : Finset ι}
    {p a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ)
    (b₀ b₁ b₂ b₃ : Bool)
    (h₀ : b₀ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false false))
    (h₁ : b₁ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true false))
    (h₂ : b₂ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true true))
    (h₃ : b₃ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false true)) :
    quadrantTransitionCount b₀ b₁ b₂ b₃ = 2 := by
  let E := connectedComponentIn (closure W)ᶜ a
  let V : Set Plane := (closure E)ᶜ
  have hpE : p ∈ closure E := by
    have h := hp
    change p ∈ frontier (closure E)ᶜ at h
    rw [frontier_compl] at h
    simpa only [closure_closure] using frontier_subset_closure h
  obtain ⟨d, x, hx, hxV⟩ := exists_near_quadrant_in_open hδ
    (show IsOpen V from isClosed_closure.isOpen_compl) (frontier_subset_closure hp)
  obtain ⟨e, y, hy, hyE⟩ := exists_near_quadrant_in_open hδ
    (show IsOpen E from isClosed_closure.isOpen_compl.connectedComponentIn) hpE
  have hd := (filled_frontier_quadrants hW hδ hr hgen hdesc hp hx).1.mp hxV
  have he := (filled_frontier_quadrants hW hδ hr hgen hdesc hp hy).2.mp hyE
  rcases quadrant_transition_count_eq_zero_or_two hr hgen b₀ b₁ b₂ b₃ h₀ h₁ h₂ h₃ with hz | ht
  · exfalso
    have hab := all_labels_eq_of_no_transition b₀ b₁ b₂ b₃ hz
    have hflag (f : Fin 2 → Bool) : b₀ = true ↔ SquareUnionAdmitsQuadrant s p c r f := by
      have hf : quadrantSigns (f 0) (f 1) = f := by
        funext j
        fin_cases j <;> rfl
      rw [← hf]
      cases hfirst : f 0 <;> cases hlast : f 1
      · exact h₀
      · exact hab.2.2 ▸ h₃
      · exact hab.1 ▸ h₁
      · exact hab.2.1 ▸ h₂
    exact he ((hflag e).mp ((hflag d).mpr hd))
  · exact ht

/-- Filling a path-connected square union keeps its interior connected.
The complement of the resulting closed enclosure is the original open
exterior component. -/
theorem connected_filled_square_union {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (r : ι → ℝ) (a : Plane) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hW : IsConnected (⋃ j ∈ s, openSquare (c j) (r j)))
    (ha : a ∈ (closure (⋃ j ∈ s, openSquare (c j) (r j)))ᶜ) :
    let W := ⋃ j ∈ s, openSquare (c j) (r j)
    let E := connectedComponentIn (closure W)ᶜ a
    let V := (closure E)ᶜ
    IsConnected V ∧ (closure V)ᶜ = E := by
  let W := ⋃ j ∈ s, openSquare (c j) (r j)
  let E := connectedComponentIn (closure W)ᶜ a
  let V := (closure E)ᶜ
  change IsConnected V ∧ (closure V)ᶜ = E
  have ho : IsOpen W := isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_openSquare (c j) (r j)
  have hE : IsOpen E := isClosed_closure.isOpen_compl.connectedComponentIn
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have haE : a ∈ E := mem_connectedComponentIn ha
  have hWV : W ⊆ V := by
    have hsub : E ⊆ Wᶜ := (connectedComponentIn_subset _ _).trans
      (compl_subset_compl.mpr subset_closure)
    exact fun _ hz he => closure_minimal hsub ho.isClosed_compl he hz
  obtain ⟨w, hw⟩ := hW.nonempty
  constructor
  · have hsub : V ⊆ connectedComponentIn V w := by
      intro z hz
      let C := connectedComponentIn V z
      have hzC : z ∈ C := mem_connectedComponentIn hz
      have haC : a ∉ C := fun h => connectedComponentIn_subset V z h (subset_closure haE)
      have hC : IsOpen C := hV.connectedComponentIn
      have hproper : C ≠ univ := fun h => haC (h ▸ mem_univ a)
      obtain ⟨p, hp⟩ := nonempty_frontier_iff.mpr ⟨⟨z, hzC⟩, hproper⟩
      have hpV : p ∈ frontier V :=
        ⟨closure_mono (connectedComponentIn_subset V z) (frontier_subset_closure hp),
          fun h => frontier_connectedComponentIn_subset_compl hV z hp (interior_subset h)⟩
      obtain ⟨δ, hδ, hdesc⟩ := exists_near_quadrant_description s p c r hr
      obtain ⟨d, x, hx, hxC⟩ := exists_near_quadrant_in_open hδ hC (frontier_subset_closure hp)
      have hxV : x ∈ V := connectedComponentIn_subset V z hxC
      have hxW : x ∈ W := (hdesc d x hx).mpr
        ((filled_frontier_quadrants ho hδ hr hgen hdesc hpV hx).1.mp hxV)
      have hxw := hW.isPreconnected.subset_connectedComponentIn hw hWV hxW
      rw [connectedComponentIn_eq hxw, ← connectedComponentIn_eq hxC]
      exact hzC
    rw [subset_antisymm hsub (connectedComponentIn_subset V w)]
    exact isConnected_connectedComponentIn_iff.mpr (hWV hw)
  · have hVE : V ⊆ Eᶜ := fun _ h he => h (subset_closure he)
    have hfrontE : frontier E ⊆ closure W := by
      simpa only [compl_compl] using
        frontier_connectedComponentIn_subset_compl isClosed_closure.isOpen_compl a
    refine subset_antisymm (fun z hz => ?_) (fun _ he hz => closure_minimal hVE hE.isClosed_compl hz he)
    have hze : z ∈ closure E := not_not.mp fun hn => hz (subset_closure hn)
    rw [closure_eq_self_union_frontier] at hze
    exact hze.resolve_right (fun h => hz (closure_mono hWV (hfrontE h)))

end Mo510489
end BundlePart023


/- Source module: Mo510489.FrontierGraph -/
section BundlePart024



/-!
# The finite graph drawn by elementary frontier segments

The ordered geometric edges determine a simple graph on their endpoints.
After the local degree-two check, Mathlib supplies the cycle of each
nontrivial connected component.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

def frontierVertices (edges : Finset (Plane × Plane)) : Finset Plane := by
  classical
  exact edges.biUnion fun e => {e.1, e.2}

def frontierGraph (edges : Finset (Plane × Plane)) : SimpleGraph (frontierVertices edges) where
  Adj a b := a ≠ b ∧ ((a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges)
  symm := by
    constructor
    intro _ _ h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro _ h
    exact h.1 rfl

/-- Each nondegenerate segment from the frontier list gives a graph edge. -/
theorem frontierGraph_edge {edges : Finset (Plane × Plane)} {a b : Plane}
    (h : (a, b) ∈ edges) (hne : a ≠ b) :
    ∃ x y : frontierVertices edges, x.val = a ∧ y.val = b ∧ (frontierGraph edges).Adj x y := by
  classical
  let x : frontierVertices edges := ⟨a, Finset.mem_biUnion.mpr ⟨(a, b), h, by simp⟩⟩
  let y : frontierVertices edges := ⟨b, Finset.mem_biUnion.mpr ⟨(a, b), h, by simp⟩⟩
  exact ⟨x, y, rfl, rfl, ⟨fun he => hne (congrArg Subtype.val he), Or.inl h⟩⟩

/-- The segment of an adjacency lies in the given frontier. -/
theorem frontierGraph_adj_segment_subset {F : Set Plane} {edges : Finset (Plane × Plane)}
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {a b : frontierVertices edges} (h : (frontierGraph edges).Adj a b) :
    segment ℝ a.val b.val ⊆ F := by
  rw [hF]
  rcases h.2 with he | he
  · exact fun _ hx => mem_iUnion.mpr ⟨(a.val, b.val), mem_iUnion.mpr ⟨he, hx⟩⟩
  · rw [segment_symm ℝ a.val b.val]
    exact fun _ hx => mem_iUnion.mpr ⟨(b.val, a.val), mem_iUnion.mpr ⟨he, hx⟩⟩

/-- A point on the frontier just off a grid vertex belongs to a unique
elementary edge, with the vertex as one of its endpoints. -/
theorem existsUnique_frontier_edge_of_nearby_point {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p q : Plane} {i : Fin 2} (hp : p ∈ gridVertices L) (hq : q ∈ F)
    (hqi : q i ∉ L i) (hsame : ∀ j, j ≠ i → q j = p j)
    (hnear : ∀ u ∈ L i, u ∈ uIcc (p i) (q i) → u = p i) :
    ∃! e : Plane × Plane, e ∈ edges ∧ IsGridEdge L e.1 e.2 ∧
      q ∈ openSegment ℝ e.1 e.2 ∧ (p = e.1 ∨ p = e.2) := by
  rw [hF] at hq
  obtain ⟨e, hqe⟩ := mem_iUnion.mp hq
  obtain ⟨he, hqe⟩ := mem_iUnion.mp hqe
  have hgrid : IsGridEdge L e.1 e.2 := by
    rcases hedges e he with ⟨heq, hg⟩ | hg
    · rw [← heq, segment_same] at hqe
      exact (hqi ((mem_singleton_iff.mp hqe).symm ▸ hg i)).elim
    · exact hg
  have hopen : q ∈ openSegment ℝ e.1 e.2 := by
    have h := hqe
    rw [← insert_endpoints_openSegment] at h
    rcases mem_insert_iff.mp h with h | h
    · exact (hqi (h.symm ▸ hgrid.1 i)).elim
    · rcases mem_insert_iff.mp h with h | h
      · exact (hqi (h.symm ▸ hgrid.2.1 i)).elim
      · exact h
  refine ⟨e, ⟨he, hgrid, hopen, hgrid.endpoint_of_nearby_point hp hqe hqi hsame hnear⟩, ?_⟩
  intro f hf
  by_contra hne
  exact disjoint_left.mp (hf.2.1.disjoint_openSegment hgrid hne) hf.2.2.1 hqe

/-- When the frontier graph is locally of degree two, a component with
an edge has a cycle covering its vertices. -/
theorem frontierGraph_exists_component_cycle {edges : Finset (Plane × Plane)}
    (hdegree : (frontierGraph edges).IsCycles) {a b : frontierVertices edges}
    (hab : (frontierGraph edges).Adj a b) :
    ∃ w : (frontierGraph edges).Walk a a, w.IsCycle ∧
      w.toSubgraph.verts = ((frontierGraph edges).connectedComponentMk a).supp := by
  exact hdegree.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp rfl ⟨b, hab⟩

end

end Mo510489
end BundlePart024


/- Source module: Mo510489.FrontierDegree -/
section BundlePart025



/-!
# Degrees of the grid frontier

A sample on each coordinate ray gives a bijection between occupied
frontier rays and the graph neighbors of a vertex.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private abbrev Ray := Fin 2 × Bool

private def rayPoint (p : Plane) (t : ℝ) (d : Ray) : Plane :=
  replaceCoordinate p d.1 (if d.2 then p d.1 + t else p d.1 - t)

private theorem rayPoint_same (p : Plane) (t : ℝ) (d : Ray) :
    rayPoint p t d d.1 = if d.2 then p d.1 + t else p d.1 - t := by simp [rayPoint]

private theorem rayPoint_other (p : Plane) (t : ℝ) (d : Ray) (j : Fin 2) (h : j ≠ d.1) :
    rayPoint p t d j = p j := by simp [rayPoint, h]

private theorem rayPoint_ne (p : Plane) {t : ℝ} (ht : 0 < t) (d : Ray) :
    rayPoint p t d d.1 ≠ p d.1 := by
  rw [rayPoint_same]
  cases d.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem exists_radius_below_grid_levels (L : Fin 2 → Finset ℝ) (p : Plane)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, 0 < t ∧ t < δ ∧ ∀ i, ∀ u ∈ L i, u ≠ p i → t < |u - p i| := by
  classical
  let D : Finset ℝ := Finset.univ.biUnion (fun i : Fin 2 => (L i).image (fun u => |u - p i|))
  let M := insert δ (D.filter (fun x => 0 < x))
  have hM : M.Nonempty := ⟨δ, Finset.mem_insert_self _ _⟩
  let m := M.min' hM
  have hm : 0 < m := by
    rcases Finset.mem_insert.mp (M.min'_mem hM) with h | h
    · rw [show m = δ from h]
      exact hδ
    · exact (Finset.mem_filter.mp h).2
  have hmδ : m ≤ δ := M.min'_le _ (Finset.mem_insert_self _ _)
  refine ⟨m / 2, by linarith, by linarith, fun i u hu hne => ?_⟩
  have huv : |u - p i| ∈ M := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hu⟩,
      abs_pos.mpr (sub_ne_zero.mpr hne)⟩)
  exact (half_lt_self hm).trans_le (M.min'_le _ huv)

private theorem rayPoint_no_intermediate_level {L : Fin 2 → Finset ℝ} {p : Plane} {t : ℝ}
    (ht : 0 < t) (hgap : ∀ i, ∀ u ∈ L i, u ≠ p i → t < |u - p i|) (d : Ray) :
    ∀ u ∈ L d.1, u ∈ uIcc (p d.1) (rayPoint p t d d.1) → u = p d.1 := by
  intro u hu hbetween
  by_contra hne
  have hdist := hgap d.1 u hu hne
  have hd : |u - p d.1| ≤ t := by
    rw [abs_le]
    rw [rayPoint_same, mem_uIcc] at hbetween
    rcases hbetween with h | h <;> by_cases hb : d.2 = true <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h <;>
      exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  exact hdist.not_ge hd

private theorem gridEdge_sample_at_endpoint {L : Fin 2 → Finset ℝ} {u v p : Plane} {t : ℝ}
    (he : IsGridEdge L u v) (hp : p = u ∨ p = v) (ht : 0 < t)
    (hgap : ∀ i, ∀ w ∈ L i, w ≠ p i → t < |w - p i|) :
    ∃! d : Ray, rayPoint p t d ∈ segment ℝ u v := by
  rcases he with ⟨hu, hv, i, huv, hs, _⟩
  have pick_axis (d : Ray) (hmem : rayPoint p t d ∈ segment ℝ u v) : d.1 = i := by
    by_contra hne
    have h := (segment_coordinate huv hs hmem).2 d.1 hne
    rcases hp with rfl | rfl
    · exact rayPoint_ne p ht d h
    · exact rayPoint_ne p ht d (h.trans (hs d.1 hne))
  have in_segment {q : Plane} (hq : q i ∈ Icc (u i) (v i))
      (hs' : ∀ j, j ≠ i → q j = u j) : q ∈ segment ℝ u v := by
    have hu' : replaceCoordinate q i (u i) = u := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj, hs' j hj]
    have hv' : replaceCoordinate q i (v i) = v := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj, hs' j hj, hs j hj]
    simpa only [hu', hv'] using mem_segment_of_coordinate_between huv hq
  rcases hp with rfl | rfl
  · refine ⟨(i, true), in_segment ?_ (fun j hj => rayPoint_other p t (i, true) j hj), ?_⟩
    · have h := hgap i (v i) (hv i) huv.ne'
      rw [abs_of_pos (sub_pos.mpr huv)] at h
      rw [rayPoint_same p t (i, true)]
      simp only [↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨j, b⟩ hj
      have heq := pick_axis (j, b) hj
      change j = i at heq
      subst j
      cases b
      · have h := (segment_coordinate huv hs hj).1.1
        rw [rayPoint_same p t (i, false)] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        linarith
      · rfl
  · refine ⟨(i, false), in_segment ?_ (fun j hj => (rayPoint_other p t (i, false) j hj).trans
      (hs j hj).symm), ?_⟩
    · have h := hgap i (u i) (hu i) huv.ne
      rw [abs_of_neg (sub_neg.mpr huv)] at h
      rw [rayPoint_same p t (i, false)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨j, b⟩ hj
      have heq := pick_axis (j, b) hj
      change j = i at heq
      subst j
      cases b
      · rfl
      · have h := (segment_coordinate huv hs hj).1.2
        rw [rayPoint_same p t (i, true)] at h
        simp only [↓reduceIte] at h
        linarith

private theorem neighbors_eq_of_shared_rayPoint {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p u v : frontierVertices edges} (hp : p.val ∈ gridVertices L)
    (hu : (frontierGraph edges).Adj p u) (hv : (frontierGraph edges).Adj p v)
    {t : ℝ} (ht : 0 < t) (hgap : ∀ i, ∀ w ∈ L i, w ≠ p.val i → t < |w - p.val i|)
    (d : Ray) (hqu : rayPoint p.val t d ∈ segment ℝ p.val u.val)
    (hqv : rayPoint p.val t d ∈ segment ℝ p.val v.val) : u = v := by
  let q := rayPoint p.val t d
  have hnear := rayPoint_no_intermediate_level ht hgap d
  have hqi : q d.1 ∉ L d.1 := fun h =>
    rayPoint_ne p.val ht d (hnear _ h right_mem_uIcc)
  obtain ⟨e, ⟨_, hgrid, hopen, _⟩, _⟩ := existsUnique_frontier_edge_of_nearby_point
    hedges hF hp (frontierGraph_adj_segment_subset hF hu hqu) hqi
    (fun j hj => rayPoint_other p.val t d j hj) hnear
  have determine {w : frontierVertices edges} (hw : (frontierGraph edges).Adj p w)
      (hqw : q ∈ segment ℝ p.val w.val) :
      e = (p.val, w.val) ∨ e = (w.val, p.val) := by
    have hne : p.val ≠ w.val := fun he => hw.1 (Subtype.ext he)
    have check (f : Plane × Plane) (hf : f ∈ edges) (hfne : f.1 ≠ f.2)
        (hqm : q ∈ segment ℝ f.1 f.2) : e = f := by
      have hg := (hedges f hf).resolve_left (fun h => hfne h.1)
      by_contra hn
      exact disjoint_left.mp (hgrid.disjoint_openSegment hg hn) hopen hqm
    rcases hw.2 with h | h
    · exact Or.inl (check _ h hne hqw)
    · rw [segment_symm] at hqw
      exact Or.inr (check _ h hne.symm hqw)
  apply Subtype.ext
  rcases determine hu hqu with he | he <;> rcases determine hv hqv with he' | he'
  · exact congrArg Prod.snd (he.symm.trans he')
  · exact (hu.1 (Subtype.ext (congrArg Prod.snd (he.symm.trans he')).symm)).elim
  · exact (hu.1 (Subtype.ext (congrArg Prod.fst (he.symm.trans he')).symm)).elim
  · exact congrArg Prod.fst (he.symm.trans he')

private def neighborSet_equiv_sampled_rays {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} (hp : p.val ∈ gridVertices L) {t : ℝ} (ht : 0 < t)
    (hgap : ∀ i, ∀ w ∈ L i, w ≠ p.val i → t < |w - p.val i|) :
    (frontierGraph edges).neighborSet p ≃ {d : Ray | rayPoint p.val t d ∈ F} := by
  classical
  have sample (w : (frontierGraph edges).neighborSet p) :
      ∃! d : Ray, rayPoint p.val t d ∈ segment ℝ p.val w.val.val := by
    have hw : (frontierGraph edges).Adj p w.val := w.property
    have hne : p.val ≠ w.val.val := fun h => hw.1 (Subtype.ext h)
    rcases hw.2 with h | h
    · exact gridEdge_sample_at_endpoint ((hedges _ h).resolve_left fun h' => hne h'.1)
        (Or.inl rfl) ht hgap
    · rw [segment_symm]
      exact gridEdge_sample_at_endpoint ((hedges _ h).resolve_left fun h' => hne.symm h'.1)
        (Or.inr rfl) ht hgap
  let f (w : (frontierGraph edges).neighborSet p) : {d : Ray | rayPoint p.val t d ∈ F} :=
    ⟨(sample w).exists.choose, frontierGraph_adj_segment_subset hF w.property
      (sample w).exists.choose_spec⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v h
    have hd := congrArg Subtype.val h
    change (sample u).exists.choose = (sample v).exists.choose at hd
    apply Subtype.ext
    exact neighbors_eq_of_shared_rayPoint hedges hF hp u.property v.property ht hgap _
      (sample u).exists.choose_spec (hd.symm ▸ (sample v).exists.choose_spec)
  · rintro ⟨d, hd⟩
    have hnear := rayPoint_no_intermediate_level ht hgap d
    have hqi : rayPoint p.val t d d.1 ∉ L d.1 := fun h =>
      rayPoint_ne p.val ht d (hnear _ h right_mem_uIcc)
    obtain ⟨e, ⟨he, hgrid, hopen, hend⟩, _⟩ := existsUnique_frontier_edge_of_nearby_point
      hedges hF hp hd hqi (fun j hj => rayPoint_other p.val t d j hj) hnear
    have hne : e.1 ≠ e.2 := by
      obtain ⟨_, _, i, hi, _, _⟩ := hgrid
      exact fun heq => hi.ne (congrArg (fun x : Plane => x i) heq)
    obtain ⟨u, v, hu, hv, huv⟩ := frontierGraph_edge he hne
    have hseg := openSegment_subset_segment ℝ e.1 e.2 hopen
    rw [← hu, ← hv] at hseg
    have hsome : ∃ w : (frontierGraph edges).neighborSet p,
        rayPoint p.val t d ∈ segment ℝ p.val w.val.val := by
      rcases hend with h | h
      · have hpu : p = u := Subtype.ext (h.trans hu.symm)
        subst u
        exact ⟨⟨v, huv⟩, hseg⟩
      · have hpv : p = v := Subtype.ext (h.trans hv.symm)
        subst v
        rw [segment_symm] at hseg
        exact ⟨⟨u, huv.symm⟩, hseg⟩
    obtain ⟨w, hw⟩ := hsome
    exact ⟨w, Subtype.ext ((sample w).unique (sample w).exists.choose_spec hw)⟩

private def quadrantRayTransition (a b c d : Bool) (r : Ray) : Bool :=
  if r.1 = 0 then (if r.2 then decide (b ≠ c) else decide (a ≠ d))
  else (if r.2 then decide (d ≠ c) else decide (a ≠ b))

private theorem card_quadrantRayTransition (a b c d : Bool) :
    (Finset.univ.filter fun r : Ray => quadrantRayTransition a b c d r = true).card =
      quadrantTransitionCount a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem rayTransition_of_occupancy {A B : Prop} {u v : Bool}
    (hu : u = true ↔ A) (hv : v = true ↔ B) : (¬ (A ↔ B)) ↔ decide (u ≠ v) = true := by
  rw [← hu, ← hv]
  cases u <;> cases v <;> decide

private theorem card_filled_frontier_samples {ι : Type*} {s : Finset ι}
    {p a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ t : ℝ} {W : Set Plane}
    (hW : IsOpen W) (ht : 0 < t) (htδ : t < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ) :
    {d : Ray | rayPoint p t d ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ}.ncard =
      2 := by
  classical
  let occ (d : Fin 2 → Bool) := SquareUnionAdmitsQuadrant s p c r d
  let b₀ := decide (occ (quadrantSigns false false))
  let b₁ := decide (occ (quadrantSigns true false))
  let b₂ := decide (occ (quadrantSigns true true))
  let b₃ := decide (occ (quadrantSigns false true))
  have h₀ : b₀ = true ↔ occ (quadrantSigns false false) := decide_eq_true_iff
  have h₁ : b₁ = true ↔ occ (quadrantSigns true false) := decide_eq_true_iff
  have h₂ : b₂ = true ↔ occ (quadrantSigns true true) := decide_eq_true_iff
  have h₃ : b₃ = true ↔ occ (quadrantSigns false true) := decide_eq_true_iff
  have hδ := ht.trans htδ
  have compare {d : Fin 2 → Bool} {j i : Fin 2} {b u v : Bool}
      (hji : j ≠ i) (hs : d j = b) (hu : u = true ↔ occ d)
      (hv : v = true ↔ occ (flip d i)) :
      (rayPoint p t (j, b) ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ) ↔
        decide (u ≠ v) = true := by
    have hi := rayPoint_other p t (j, b) i hji.symm
    have hbox : rayPoint p t (j, b) ∈ nearHalfBox p δ d i := by
      apply mem_nearHalfBox_of_ray hδ hi
      intro k hk
      have hjk : k = j := by
        fin_cases k <;> fin_cases j <;> fin_cases i <;> simp_all
      subst k
      rw [hs, show rayPoint p t (j, b) j = if b then p j + t else p j - t from
        rayPoint_same p t (j, b)]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨by linarith, by linarith⟩
    exact (filled_frontier_ray_iff hW hδ hr hgen hdesc hp hbox hi).trans
      (rayTransition_of_occupancy hu hv)
  have flip_first (x y : Bool) : flip (quadrantSigns x y) 0 = quadrantSigns (!x) y := by
    funext i
    fin_cases i <;> simp [flip, quadrantSigns]
  have flip_second (x y : Bool) : flip (quadrantSigns x y) 1 = quadrantSigns x (!y) := by
    funext i
    fin_cases i <;> simp [flip, quadrantSigns]
  let B := Finset.univ.filter (fun d : Ray => quadrantRayTransition b₀ b₁ b₂ b₃ d = true)
  have hB : {d : Ray | rayPoint p t d ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ} =
      (B : Set Ray) := by
    ext ⟨j, b⟩
    simp only [B, mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases j <;> cases b
    · exact compare (i := 1) (by decide) rfl h₀ (by simpa [flip_second] using h₃)
    · exact compare (i := 1) (by decide) rfl h₁ (by simpa [flip_second] using h₂)
    · exact compare (i := 0) (by decide) rfl h₀ (by simpa [flip_first] using h₁)
    · exact compare (i := 0) (by decide) rfl h₃ (by simpa [flip_first] using h₂)
  rw [hB, ncard_coe_finset, card_quadrantRayTransition]
  exact filled_frontier_transition_count hW hδ hr hgen hdesc hp _ _ _ _ h₀ h₁ h₂ h₃

/-- Every vertex in the finite graph of the filled square frontier has
degree two, including vertices listed as degenerate segments. -/
theorem frontierGraph_degree_two_of_square_union {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (r : ι → ℝ) (a : Plane) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    {L : Fin 2 → Finset ℝ} {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : frontier (closure (connectedComponentIn (closure (⋃ j ∈ s, openSquare (c j) (r j)))ᶜ a))ᶜ =
      ⋃ e ∈ edges, segment ℝ e.1 e.2) :
    ∀ p, ((frontierGraph edges).neighborSet p).ncard = 2 := by
  classical
  intro p
  have hvertex : p.val ∈ edges.biUnion (fun e => {e.1, e.2}) := p.property
  obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hvertex
  have hends : e.1 ∈ gridVertices L ∧ e.2 ∈ gridVertices L := by
    rcases hedges e he with ⟨h, hg⟩ | hg
    · exact ⟨hg, h ▸ hg⟩
    · exact ⟨hg.1, hg.2.1⟩
  have hpseg : p.val ∈ gridVertices L ∧ p.val ∈ segment ℝ e.1 e.2 := by
    rcases Finset.mem_insert.mp hpe with h | h
    · rw [h]
      exact ⟨hends.1, left_mem_segment ℝ _ _⟩
    · rw [Finset.mem_singleton.mp h]
      exact ⟨hends.2, right_mem_segment ℝ _ _⟩
  have hp := hF.symm ▸ (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, hpseg.2⟩⟩ :
    p.val ∈ ⋃ e ∈ edges, segment ℝ e.1 e.2)
  obtain ⟨δ, hδ, hdesc⟩ := exists_near_quadrant_description s p.val c r hr
  obtain ⟨t, ht, htδ, hgap⟩ := exists_radius_below_grid_levels L p.val hδ
  rw [Set.ncard_congr' (neighborSet_equiv_sampled_rays hedges hF hpseg.1 ht hgap)]
  exact card_filled_frontier_samples
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_openSquare (c j) (r j))
    ht htδ hr hgen hdesc hp

/-- Every compact subset of a simply connected open set has a relatively
compact filled enclosure with a two-regular grid frontier. -/
theorem exists_relativelyCompact_cycle_frontier_enclosure
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set Plane) (L : Fin 2 → Finset ℝ) (edges : Finset (Plane × Plane)),
      IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsConnected V ∧ IsConnected (closure V)ᶜ ∧ closure (closure V)ᶜ = Vᶜ ∧
      (∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2) ∧
      frontier V = (⋃ e ∈ edges, segment ℝ e.1 e.2) ∧
      (∀ p, ((frontierGraph edges).neighborSet p).ncard = 2) ∧
      (∃ p, ∃ w : (frontierGraph edges).Walk p p, w.IsCycle) := by
  classical
  obtain ⟨V, L, edges, ho, hKV, hc, hVU, _, hgrid, hF, s, hr, hgen, _, hW, _, _, a, ha, hV⟩ :=
    exists_relativelyCompact_segment_frontier_enclosure hU hsc hK hKU
  obtain ⟨hcon, hext⟩ := connected_filled_square_union s Prod.fst Prod.snd a hr hgen hW.isConnected ha
  have hVcon : IsConnected V := hV.symm ▸ hcon
  have hEcon : IsConnected (closure V)ᶜ := by
    rw [hV, hext]
    exact isConnected_connectedComponentIn_iff.mpr ha
  have hregular : closure (closure V)ᶜ = Vᶜ := by
    rw [show Vᶜ = closure (connectedComponentIn (closure (⋃ j ∈ s, openSquare j.1 j.2))ᶜ a)
      from by rw [hV, compl_compl]]
    rw [hV, hext]
  have hd : ∀ p, ((frontierGraph edges).neighborSet p).ncard = 2 := by
    rw [hV] at hF
    exact frontierGraph_degree_two_of_square_union s Prod.fst Prod.snd a hr hgen hgrid hF
  have hproper : V ≠ univ := by
    obtain ⟨x, hx⟩ := hEcon.nonempty
    exact fun h => hx (subset_closure (h ▸ mem_univ x))
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hVcon.nonempty, hproper⟩
  rw [hF] at hx
  obtain ⟨e, he⟩ := mem_iUnion.mp hx
  obtain ⟨he, _⟩ := mem_iUnion.mp he
  let p : frontierVertices edges := ⟨e.1, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩⟩
  have hp : ((frontierGraph edges).neighborSet p).Nonempty := by
    by_contra hn
    simpa [Set.not_nonempty_iff_eq_empty.mp hn] using hd p
  obtain ⟨q, hq⟩ := hp
  obtain ⟨w, hw, _⟩ := frontierGraph_exists_component_cycle (fun _ _ => hd _) hq
  exact ⟨V, L, edges, ho, hKV, hc, hVU, hVcon, hEcon, hregular, hgrid, hF, hd, p, w, hw⟩

/-- A graph cycle yields a cyclic list of distinct vertices in the plane.
The interior of each straight edge avoids the entirety of every other edge. -/
theorem frontierCycle_indexed_segments {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} {w : (frontierGraph edges).Walk p p} (hw : w.IsCycle) :
    ∃ v : Fin (w.length + 1) → Plane,
      3 ≤ w.length ∧ v 0 = v (Fin.last w.length) ∧ Function.Injective (v ∘ Fin.castSucc) ∧
      (∀ i, v i = (w.getVert i.val).val) ∧
      (∀ i : Fin w.length, v i.castSucc ≠ v i.succ ∧ segment ℝ (v i.castSucc) (v i.succ) ⊆ F) ∧
      ∀ i j : Fin w.length, i ≠ j →
        Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ)) := by
  let v (i : Fin (w.length + 1)) := (w.getVert i.val).val
  refine ⟨v, hw.three_le_length, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · exact congrArg Subtype.val (w.getVert_zero.trans w.getVert_length.symm)
  · intro i j he
    apply Fin.ext
    exact hw.getVert_injOn' (by change i.val ≤ w.length - 1; omega)
      (by change j.val ≤ w.length - 1; omega) (Subtype.ext he)
  · intro i
    have ha := w.adj_getVert_succ i.isLt
    exact ⟨fun h => ha.1 (Subtype.ext h), frontierGraph_adj_segment_subset hF ha⟩
  · intro i j hij
    let V := frontierVertices edges
    have ordered (k : Fin w.length) :
        ∃ (e : V × V), IsGridEdge L e.1.val e.2.val ∧
          (e = (w.getVert k.val, w.getVert (k.val + 1)) ∨
            e = (w.getVert (k.val + 1), w.getVert k.val)) := by
      have ha := w.adj_getVert_succ k.isLt
      have hne : (w.getVert k.val).val ≠ (w.getVert (k.val + 1)).val :=
        fun h => ha.1 (Subtype.ext h)
      rcases ha.2 with h | h
      · exact ⟨_, (hedges _ h).resolve_left (fun h' => hne h'.1), Or.inl rfl⟩
      · exact ⟨_, (hedges _ h).resolve_left (fun h' => hne.symm h'.1), Or.inr rfl⟩
    obtain ⟨e, he, heq⟩ := ordered i
    obtain ⟨f, hf, hfq⟩ := ordered j
    have hne : (e.1.val, e.2.val) ≠ (f.1.val, f.2.val) := by
      intro hpair
      have hEF : e = f :=
        Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))
      have getEdge (k : Fin w.length) (z : V × V)
          (hz : z = (w.getVert k.val, w.getVert (k.val + 1)) ∨
            z = (w.getVert (k.val + 1), w.getVert k.val)) :
          w.edges[k.val]'(by simp) = s(z.1, z.2) := by
        rw [SimpleGraph.Walk.getElem_edges]
        rcases hz with rfl | rfl
        · rfl
        · exact Sym2.eq_swap
      have helem := (getEdge i e heq).trans (hEF ▸ (getEdge j f hfq).symm)
      exact hij (Fin.ext (hw.edges_nodup.getElem_inj_iff.mp helem))
    have hdis := he.disjoint_openSegment hf hne
    change Disjoint (openSegment ℝ (w.getVert i.val).val (w.getVert (i.val + 1)).val)
      (segment ℝ (w.getVert j.val).val (w.getVert (j.val + 1)).val)
    rcases heq with rfl | rfl <;> rcases hfq with rfl | rfl
    · exact hdis
    · rwa [segment_symm]
    · rwa [openSegment_symm]
    · rwa [openSegment_symm, segment_symm]

end

end Mo510489
end BundlePart025


/- Source module: Mo510489.PolygonParametrization -/
section BundlePart026




/-!
# Parametrization of cycles of embedded arcs

Each edge has a unit interval of parameters before rescaling to the
interval of the registered statement. Straight edges give the polygonal case.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private def cyclicArcAt {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve) (t : ℝ) : Plane :=
  if h : ⌊t⌋₊ < n then
    let i : Fin n := ⟨⌊t⌋₊, h⟩
    f i (t - i.val)
  else
    v (Fin.last n)

private theorem cyclicArcAt_on_halfOpen {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve) (i : Fin n)
    {t : ℝ} (ht : t ∈ Ico (i.val : ℝ) (i.val + 1)) :
    cyclicArcAt v f t = f i (t - i.val) := by
  have hfloor : ⌊t⌋₊ = i.val := (Nat.floor_eq_iff
    ((Nat.cast_nonneg i.val).trans ht.1)).mpr ⟨ht.1, by simpa only [Nat.cast_succ] using ht.2⟩
  unfold cyclicArcAt
  rw [dif_pos (hfloor ▸ i.isLt)]
  simp only [hfloor]

private theorem cyclicArcAt_last {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve) :
    cyclicArcAt v f (n : ℝ) = v (Fin.last n) := by
  simp [cyclicArcAt]

private theorem cyclicArcAt_on_closed {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve)
    (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (i.val : ℝ) (i.val + 1)) :
    cyclicArcAt v f t = f i (t - i.val) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact cyclicArcAt_on_halfOpen v f i ⟨ht.1, hlt⟩
  · rw [add_sub_cancel_left, h₁]
    by_cases hi : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hi⟩
      have hj : (j.val : ℝ) = i.val + 1 := by simp [j]
      have hm : ((i.val : ℝ) + 1) ∈ Ico (j.val : ℝ) (j.val + 1) := by rw [hj]; exact ⟨le_rfl, by linarith⟩
      rw [cyclicArcAt_on_halfOpen v f j hm, ← hj, sub_self, h₀]
      exact congrArg v (Fin.ext rfl)
    · have hn : i.val + 1 = n := by omega
      have ht' : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn
      rw [ht', cyclicArcAt_last]
      exact congrArg v (Fin.ext hn.symm)

private theorem exists_edge_interval {n : ℕ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) n) :
    ∃ i : Fin n, t ∈ Ico (i.val : ℝ) (i.val + 1) := by
  refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).mpr ht.2⟩, Nat.floor_le ht.1, ?_⟩
  simpa only [Nat.cast_succ] using Nat.lt_floor_add_one t

private theorem iUnion_edge_intervals {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n, Icc (i.val : ℝ) (i.val + 1)) = Icc (0 : ℝ) n := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    have hin : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨(Nat.cast_nonneg i.val).trans hi.1, hi.2.trans hin⟩
  · intro ht
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · obtain ⟨i, hi⟩ := exists_edge_interval (n := n) ⟨ht.1, h⟩
      exact mem_iUnion.mpr ⟨i, hi.1, hi.2.le⟩
    · let i : Fin n := ⟨n - 1, by omega⟩
      have h : (i.val : ℝ) + 1 = n := by exact_mod_cast (show i.val + 1 = n by dsimp [i]; omega)
      exact mem_iUnion.mpr ⟨i, by rw [← h]; exact ⟨by linarith, le_rfl⟩⟩

private theorem continuousOn_cyclicArcAt {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → Plane)
    (f : Fin n → Curve) (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ)
    (hf : ∀ i, Continuous (f i)) : ContinuousOn (cyclicArcAt v f) (Icc (0 : ℝ) n) := by
  rw [← iUnion_edge_intervals hn]
  apply (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc)
  intro i
  have hc : Continuous fun t : ℝ => f i (t - i.val) :=
    (hf i).comp (continuous_id.sub continuous_const)
  exact hc.continuousOn.congr (fun _ ht => cyclicArcAt_on_closed v f h₀ h₁ i ht)

private theorem image_cyclicArcAt_on_edge {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve)
    (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ) (i : Fin n) :
    cyclicArcAt v f '' Icc (i.val : ℝ) (i.val + 1) = f i '' interval := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - i.val, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (cyclicArcAt_on_closed v f h₀ h₁ i ht).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have ht : (i.val : ℝ) + u ∈ Icc (i.val : ℝ) (i.val + 1) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨_, ht, by rw [cyclicArcAt_on_closed v f h₀ h₁ i ht, add_sub_cancel_left]⟩

private theorem injOn_cyclicArcAt {n : ℕ} (v : Fin (n + 1) → Plane) (f : Fin n → Curve)
    (h₀ : ∀ i, f i 0 = v i.castSucc) (hf : ∀ i, Function.Injective (f i))
    (hv : Function.Injective (v ∘ Fin.castSucc))
    (hdis : ∀ i j : Fin n, i ≠ j →
      Disjoint (f i '' Ioo 0 1) (f j '' interval)) :
    InjOn (cyclicArcAt v f) (Ico (0 : ℝ) n) := by
  intro t ht u hu htu
  obtain ⟨i, hi⟩ := exists_edge_interval ht
  obtain ⟨j, hj⟩ := exists_edge_interval hu
  rw [cyclicArcAt_on_halfOpen v f i hi, cyclicArcAt_on_halfOpen v f j hj] at htu
  by_cases hij : i = j
  · subst j
    have heq := hf i htu
    linarith
  have at_start {a b : Fin n} {x y : ℝ} (ha : x ∈ Ico (a.val : ℝ) (a.val + 1))
      (hb : y ∈ Ico (b.val : ℝ) (b.val + 1)) (hne : a ≠ b)
      (hxy : f a (x - a.val) = f b (y - b.val)) : (a.val : ℝ) = x := by
    rcases lt_or_eq_of_le ha.1 with hlt | heq
    · exfalso
      have hinside : x - a.val ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [ha.2]⟩
      have hclosed : y - b.val ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hx := mem_image_of_mem (f a) hinside
      have hy := mem_image_of_mem (f b) hclosed
      rw [hxy] at hx
      exact disjoint_left.mp (hdis a b hne) hx hy
    · exact heq
  have hti := at_start hi hj hij htu
  have huj := at_start hj hi (Ne.symm hij) htu.symm
  rw [← hti, ← huj] at htu
  simp only [sub_self, h₀] at htu
  exact (hij (hv htu)).elim

/-- A cyclic list of embedded edges with disjoint interiors and distinct
starting vertices gives a simple parametrization on the unit interval. -/
theorem exists_cyclicArc_parametrization {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → Plane)
    (f : Fin n → Curve) (h₀ : ∀ i, f i 0 = v i.castSucc) (h₁ : ∀ i, f i 1 = v i.succ)
    (hc : ∀ i, Continuous (f i)) (hf : ∀ i, Function.Injective (f i))
    (hloop : v 0 = v (Fin.last n)) (hv : Function.Injective (v ∘ Fin.castSucc))
    (hdis : ∀ i j : Fin n, i ≠ j →
      Disjoint (f i '' Ioo 0 1) (f j '' interval)) :
    ∃ (γ : Curve) (t : Fin (n + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧
      (∀ i, γ (t i) = v i) ∧
      (∀ i : Fin n, γ '' Icc (t i.castSucc) (t i.succ) = f i '' interval) ∧
      γ '' interval = ⋃ i : Fin n, f i '' interval := by
  let k : ℝ := n
  have hk : 0 < k := Nat.cast_pos.mpr hn
  let t (i : Fin (n + 1)) := (i.val : ℝ) / k
  let scale (x : ℝ) := k * x
  let γ : Curve := cyclicArcAt v f ∘ scale
  have hmono : StrictMono t := fun _ _ hi =>
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hi) hk
  have hscale : StrictMono scale := fun _ _ h => mul_lt_mul_of_pos_left h hk
  have hmul (a : ℝ) : scale (a / k) = a := by
    dsimp [scale]
    field_simp [hk.ne']
  have hscale_image (a b : ℝ) : scale '' Icc (a / k) (b / k) = Icc a b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hmul a ▸ hscale.monotone hx.1, hmul b ▸ hscale.monotone hx.2⟩
    · intro hy
      exact ⟨y / k, ⟨div_le_div_of_nonneg_right hy.1 hk.le,
        div_le_div_of_nonneg_right hy.2 hk.le⟩, hmul y⟩
  have hscale_unit : scale '' interval = Icc 0 (n : ℝ) := by
    simpa only [interval, zero_div, div_self hk.ne'] using hscale_image 0 k
  have hscale_maps : MapsTo scale interval (Icc 0 (n : ℝ)) := fun x hx =>
    hscale_unit ▸ mem_image_of_mem scale hx
  have hstart (i : Fin n) : cyclicArcAt v f (i.val : ℝ) = v i.castSucc := by
    rw [cyclicArcAt_on_halfOpen v f i ⟨le_rfl, by linarith⟩, sub_self, h₀]
  have hvertices (i : Fin (n + 1)) : γ (t i) = v i := by
    change cyclicArcAt v f (scale ((i.val : ℝ) / k)) = v i
    rw [hmul]
    by_cases hi : i.val < n
    · exact hstart ⟨i.val, hi⟩
    · have heq : i = Fin.last n := Fin.ext (by change i.val = n; have := i.isLt; omega)
      subst i
      exact cyclicArcAt_last v f
  have hzero : t 0 = 0 := by simp [t]
  have hone : t (Fin.last n) = 1 := by simp [t, k, hk.ne']
  refine ⟨γ, t, hmono, hzero, hone, ?_, ?_, ?_, hvertices, ?_, ?_⟩
  · exact (continuousOn_cyclicArcAt hn v f h₀ h₁ hc).comp
      ((continuous_const.mul continuous_id).continuousOn) hscale_maps
  · intro x hx y hy hxy
    have hmap : MapsTo scale (Ico 0 1) (Ico 0 (n : ℝ)) := fun u hu =>
      ⟨by simpa [scale] using hscale.monotone hu.1, by simpa [scale] using hscale hu.2⟩
    exact hscale.injective (injOn_cyclicArcAt v f h₀ hf hv hdis (hmap hx) (hmap hy) hxy)
  · rw [← hzero, ← hone, hvertices, hvertices, hloop]
  · intro i
    simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    change (fun x => cyclicArcAt v f (scale x)) '' Icc ((i.val : ℝ) / k) ((i.val + 1) / k) = _
    rw [← image_image (f := scale) (g := cyclicArcAt v f), hscale_image, image_cyclicArcAt_on_edge v f h₀ h₁]
  · change (fun x => cyclicArcAt v f (scale x)) '' interval = _
    rw [← image_image (f := scale) (g := cyclicArcAt v f), hscale_unit, ← iUnion_edge_intervals hn, image_iUnion]
    exact iUnion_congr (image_cyclicArcAt_on_edge v f h₀ h₁)

/-- The straight-edged case of the cyclic arc parametrization. -/
theorem exists_polygon_parametrization {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → Plane)
    (hloop : v 0 = v (Fin.last n)) (hv : Function.Injective (v ∘ Fin.castSucc))
    (he : ∀ i : Fin n, v i.castSucc ≠ v i.succ)
    (hdis : ∀ i j : Fin n, i ≠ j →
      Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ))) :
    ∃ (γ : Curve) (t : Fin (n + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧
      (∀ i, γ (t i) = v i) ∧
      (∀ i : Fin n, γ '' Icc (t i.castSucc) (t i.succ) = segment ℝ (v i.castSucc) (v i.succ)) ∧
      γ '' interval = ⋃ i : Fin n, segment ℝ (v i.castSucc) (v i.succ) := by
  let f (i : Fin n) : Curve := AffineMap.lineMap (v i.castSucc) (v i.succ)
  have hc (i : Fin n) : Continuous (f i) := by
    dsimp [f, AffineMap.lineMap_apply_module]
    fun_prop
  have hdis' (i j : Fin n) (hij : i ≠ j) : Disjoint (f i '' Ioo 0 1) (f j '' interval) := by
    simpa only [f, interval, ← openSegment_eq_image_lineMap, ← segment_eq_image_lineMap] using hdis i j hij
  simpa only [f, interval, ← segment_eq_image_lineMap] using
    exists_cyclicArc_parametrization hn v f (fun i => AffineMap.lineMap_apply_zero _ _)
      (fun i => AffineMap.lineMap_apply_one _ _) hc (fun i => AffineMap.lineMap_injective ℝ (he i)) hloop hv hdis'

/-- A cycle of the finite frontier graph is parametrized by a simple closed
polygonal curve contained in the original frontier. -/
theorem frontierCycle_has_simple_parametrization {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} {w : (frontierGraph edges).Walk p p} (hw : w.IsCycle) :
    ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval ⊆ F ∧
      ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (γ (t i.castSucc)) (γ (t i.succ))) := by
  obtain ⟨v, hm, hloop, hinj, _, he, hdis⟩ := frontierCycle_indexed_segments hedges hF hw
  obtain ⟨γ, t, ht, ht0, ht1, hc, hi, hl, hvertices, himages, himage⟩ :=
    exists_polygon_parametrization (by omega) v hloop hinj (fun i => (he i).1) hdis
  refine ⟨γ, w.length, t, hm, ht, ht0, ht1, hc, hi, hl, ?_, ?_⟩
  · rw [himage]
    exact iUnion_subset (fun i => (he i).2)
  · intro i x hx
    rw [hvertices, hvertices, ← himages]
    exact mem_image_of_mem _ hx

end

end Mo510489
end BundlePart026


/- Source module: Mo510489.PolygonCycleWinding -/
section BundlePart027


/-!
# Winding of a finite closed polygon

The logarithmic sum is a continuous lift of the constant map into the
exponential covering off the edges. It is constant on each connected side.
-/

namespace Mo510489

open Set Filter
open scoped Topology BigOperators

noncomputable section

/-- Union of all closed edges of an indexed polygon. -/
def polygonTrace {n : ℕ} (v : Fin (n + 1) → ℂ) : Set ℂ :=
  ⋃ i : Fin n, segment ℝ (v i.castSucc) (v i.succ)

/-- The winding increment, before division by the exponential period. -/
def polygonLog {n : ℕ} (v : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ i : Fin n, edgeLog z (v i.castSucc) (v i.succ)

theorem isClosed_complex_segment (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

theorem continuousOn_edgeLog (a b : ℂ) :
    ContinuousOn (fun z => edgeLog z a b) (segment ℝ a b)ᶜ := by
  have hquot : ContinuousOn (fun z : ℂ => (b - z) / (a - z)) (segment ℝ a b)ᶜ := by
    apply (continuous_const.sub continuous_id).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn
    intro z hz
    apply sub_ne_zero.mpr
    intro e
    change a = z at e
    exact hz (e ▸ left_mem_segment ℝ a b)
  refine hquot.clog (fun z hz => ?_)
  simpa using edgeQuotient_mem_slitPlane hz (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)

theorem continuousOn_polygonLog {n : ℕ} (v : Fin (n + 1) → ℂ) :
    ContinuousOn (polygonLog v) (polygonTrace v)ᶜ := by
  unfold polygonLog
  apply continuousOn_finsetSum
  intro i _
  exact (continuousOn_edgeLog _ _).mono
    (fun _ hz hzseg => hz (mem_iUnion.mpr ⟨i, hzseg⟩))

theorem exp_polygonLog_eq_one {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {p : ℂ} (hp : p ∉ polygonTrace v) :
    Complex.exp (polygonLog v p) = 1 := by
  by_cases hn : 0 < n
  · have hoff (i : Fin n) : p ∉ segment ℝ (v i.castSucc) (v i.succ) :=
      fun h => hp (mem_iUnion.mpr ⟨i, h⟩)
    let q (j : Fin (n + 1)) := v j - p
    have hq₁ (i : Fin n) : q i.castSucc ≠ 0 := sub_ne_zero.mpr
      (fun h => hoff i (h ▸ left_mem_segment ℝ (v i.castSucc) (v i.succ)))
    have hq₂ (i : Fin n) : q i.succ ≠ 0 := sub_ne_zero.mpr
      (fun h => hoff i (h ▸ right_mem_segment ℝ (v i.castSucc) (v i.succ)))
    have hq0 : q 0 ≠ 0 := hq₁ ⟨0, hn⟩
    have hprod : (∏ i : Fin n, q i.succ) = ∏ i : Fin n, q i.castSucc := by
      apply mul_left_cancel₀ hq0
      calc
        _ = ∏ j : Fin (n + 1), q j := (Fin.prod_univ_succ q).symm
        _ = _ := by rw [Fin.prod_univ_castSucc, ← show q 0 = q (Fin.last n) from congrArg (· - p) hloop,
          mul_comm]
    rw [polygonLog, Complex.exp_sum]
    calc
      _ = ∏ i : Fin n, q i.succ / q i.castSucc :=
        Finset.prod_congr rfl (fun i _ => Complex.exp_log (div_ne_zero (hq₂ i) (hq₁ i)))
      _ = 1 := by
        rw [Finset.prod_div_distrib, hprod, div_self (Finset.prod_ne_zero_iff.mpr fun i _ => hq₁ i)]
  · have he : n = 0 := by omega
    subst n
    simp [polygonLog]

/-- On a preconnected subset disjoint from the polygon, all winding
increments coincide. -/
theorem polygonLog_eq_on_preconnected {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {S : Set ℂ} (hS : IsPreconnected S)
    (hdis : S ⊆ (polygonTrace v)ᶜ) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    polygonLog v y = polygonLog v x := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let lift (z : S) := polygonLog v z.val
  let exp (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have hc : Continuous lift := ((continuousOn_polygonLog v).mono hdis).domRestrict
  have heq : exp ∘ lift = exp ∘ (fun _ : S => polygonLog v x) := by
    funext z
    apply Subtype.ext
    change Complex.exp (polygonLog v z.val) = Complex.exp (polygonLog v x)
    rw [exp_polygonLog_eq_one hloop (hdis z.property), exp_polygonLog_eq_one hloop (hdis hx)]
  have h := Complex.isCoveringMap_exp.eq_of_comp_eq hc continuous_const heq ⟨x, hx⟩ rfl
  exact congrFun h ⟨y, hy⟩

/-- A trace that distinguishes the two connected sides by winding must
contain every frontier point approached from both sides. -/
theorem frontier_eq_polygonTrace_of_winding {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {V E : Set ℂ} (hV : IsOpen V)
    (hpV : IsPreconnected V) (hpE : IsPreconnected E)
    (htrace : polygonTrace v ⊆ frontier V) (hE : E ⊆ (frontier V)ᶜ)
    (happroach : frontier V ⊆ closure E) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ E)
    (hwind : polygonLog v x ≠ polygonLog v y) : frontier V = polygonTrace v := by
  apply subset_antisymm _ htrace
  intro z hz
  by_contra hoff
  have hVC : V ⊆ (polygonTrace v)ᶜ :=
    fun _ hu hc => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hV) (htrace hc) hu
  have hEC : E ⊆ (polygonTrace v)ᶜ := hE.trans (compl_subset_compl.mpr htrace)
  have hcV : z ∈ closure V := frontier_subset_closure hz
  have hcE : z ∈ closure E := happroach hz
  have hzval {S : Set ℂ} (hS : IsPreconnected S) (hsub : S ⊆ (polygonTrace v)ᶜ)
      (hzS : z ∈ closure S) {a : ℂ} (ha : a ∈ S) : polygonLog v z = polygonLog v a := by
    have : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hzS
    have he : (fun _ : ℂ => polygonLog v a) =ᶠ[𝓝[S] z] polygonLog v :=
      eventually_mem_nhdsWithin.mono (fun _ hb => (polygonLog_eq_on_preconnected hloop hS hsub ha hb).symm)
    exact tendsto_nhds_unique (((continuousOn_polygonLog v) z hoff).mono hsub)
      (tendsto_const_nhds.congr' he)
  exact hwind ((hzval hpV hVC hcV hx).symm.trans (hzval hpE hEC hcE hy))

/-- The line through the midpoint of an oriented edge, perpendicular to it. -/
def edgeTransverse (a b : ℂ) (t : ℝ) : ℂ :=
  a + (b - a) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)

theorem continuous_edgeTransverse (a b : ℂ) : Continuous (edgeTransverse a b) := by
  unfold edgeTransverse
  fun_prop

theorem edgeTransverse_zero_mem_openSegment (a b : ℂ) :
    edgeTransverse a b 0 ∈ openSegment ℝ a b := by
  have h : edgeTransverse a b 0 = AffineMap.lineMap (k := ℝ) a b (1 / 2 : ℝ) := by
    unfold edgeTransverse
    rw [AffineMap.lineMap_apply_module]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_sub, Complex.ofReal_zero, zero_mul, add_zero]
    ring
  rw [h, openSegment_eq_image_lineMap]
  exact mem_image_of_mem _ (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)

theorem edgeTransverse_notMem_segment {a b : ℂ} (hab : a ≠ b) {t : ℝ} (ht : t ≠ 0) :
    edgeTransverse a b t ∉ segment ℝ a b := by
  rw [segment_eq_image_lineMap]
  rintro ⟨s, _, hs⟩
  have hline : AffineMap.lineMap (k := ℝ) a b s = a + (b - a) * (s : ℂ) := by
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hline, edgeTransverse] at hs
  have heq := mul_left_cancel₀ (sub_ne_zero.mpr hab.symm) (add_left_cancel hs)
  have him := congrArg Complex.im heq
  exact ht (by simpa [Complex.mul_im] using him.symm)

/-- A finite union of closed edges is locally a single segment at an edge
midpoint missed by the other edges. Both transverse half-lines leave the union. -/
theorem eventually_edgeTransverse_notMem_finite_union {ι : Type*} {s : Finset ι}
    (A : ι → Set ℂ) (hclosed : ∀ j ∈ s, IsClosed (A j))
    {i : ι} {a b : ℂ} (hab : a ≠ b) (hAi : A i ⊆ segment ℝ a b)
    (hmiss : ∀ j ∈ s, j ≠ i → edgeTransverse a b 0 ∉ A j) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, edgeTransverse a b t ∉ ⋃ j ∈ s, A j) ∧
    (∀ᶠ t : ℝ in 𝓝[<] 0, edgeTransverse a b t ∉ ⋃ j ∈ s, A j) := by
  classical
  let rest := ⋃ j ∈ s.erase i, A j
  have hrest : IsClosed rest := (s.erase i).finite_toSet.isClosed_biUnion
    (fun j hj => hclosed j (Finset.mem_erase.mp hj).2)
  have hm : edgeTransverse a b 0 ∉ rest := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hjs, hja⟩ := mem_iUnion.mp hj
    exact hmiss j (Finset.mem_erase.mp hjs).2 (Finset.mem_erase.mp hjs).1 hja
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, edgeTransverse a b t ∉ rest :=
    (continuous_edgeTransverse a b).continuousAt.eventually (hrest.isOpen_compl.mem_nhds hm)
  have off (t : ℝ) (ht : t ≠ 0) (htr : edgeTransverse a b t ∉ rest) :
      edgeTransverse a b t ∉ ⋃ j ∈ s, A j := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hjs, hja⟩ := mem_iUnion.mp hj
    by_cases heq : j = i
    · subst j
      exact edgeTransverse_notMem_segment hab ht (hAi hja)
    · exact htr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨heq, hjs⟩, hja⟩⟩)
  constructor
  · filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with t ht hf
    exact off t (ne_of_gt ht) hf
  · filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with t ht hf
    exact off t (ne_of_lt ht) hf

private def transverseQuotient (t : ℝ) : ℂ :=
  ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) / (-1 / 2 - (t : ℂ) * Complex.I)

private theorem edgeTransverse_quotient {a b : ℂ} (hab : a ≠ b) (t : ℝ) :
    (b - edgeTransverse a b t) / (a - edgeTransverse a b t) = transverseQuotient t := by
  unfold edgeTransverse transverseQuotient
  rw [show b - (a + (b - a) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
    (b - a) * ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) by ring]
  rw [show a - (a + (b - a) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
    (b - a) * ((-1 / 2 : ℂ) - (t : ℂ) * Complex.I) by ring]
  exact mul_div_mul_left _ _ (sub_ne_zero.mpr hab.symm)

private theorem transverseQuotient_zero : transverseQuotient 0 = -1 := by
  norm_num [transverseQuotient]

private theorem transverseQuotient_im (t : ℝ) :
    (transverseQuotient t).im = t / ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
  unfold transverseQuotient
  rw [Complex.div_im]
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

private theorem continuousAt_transverseQuotient : ContinuousAt transverseQuotient 0 := by
  unfold transverseQuotient
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  norm_num

private theorem tendsto_transverse_edgeLog_pos {a b : ℂ} (hab : a ≠ b) :
    Tendsto (fun t => (edgeLog (edgeTransverse a b t) a b).im)
      (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
  have h := continuousAt_transverseQuotient.continuousWithinAt (s := Ioi (0 : ℝ))
  have hmap : MapsTo transverseQuotient (Ioi (0 : ℝ)) {z : ℂ | 0 ≤ z.im} := fun t ht => by
    rw [mem_ofPred, transverseQuotient_im]
    exact div_nonneg ht.le (by positivity)
  have ht := h.tendsto_nhdsWithin hmap
  rw [transverseQuotient_zero] at ht
  have harg := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := (-1 : ℂ)) (by norm_num) (by simp)
  simpa only [Function.comp_def, edgeLog, Complex.log_im, edgeTransverse_quotient hab]
    using harg.comp ht

private theorem tendsto_transverse_edgeLog_neg {a b : ℂ} (hab : a ≠ b) :
    Tendsto (fun t => (edgeLog (edgeTransverse a b t) a b).im)
      (𝓝[<] (0 : ℝ)) (𝓝 (-Real.pi)) := by
  have h := continuousAt_transverseQuotient.continuousWithinAt (s := Iio (0 : ℝ))
  have hmap : MapsTo transverseQuotient (Iio (0 : ℝ)) {z : ℂ | z.im < 0} := fun t ht => by
    rw [mem_ofPred, transverseQuotient_im]
    exact div_neg_of_neg_of_pos ht (by positivity)
  have ht := h.tendsto_nhdsWithin hmap
  rw [transverseQuotient_zero] at ht
  have harg := Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := (-1 : ℂ)) (by norm_num) (by simp)
  simpa only [Function.comp_def, edgeLog, Complex.log_im, edgeTransverse_quotient hab]
    using harg.comp ht

/-- At an interior edge midpoint away from the other edges, the imaginary
part of the polygon's log sum has transverse limits differing by `2π`. -/
theorem polygonLog_transverse_jump {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n)
    (hne : v i.castSucc ≠ v i.succ)
    (hoff : ∀ j : Fin n, j ≠ i →
      edgeTransverse (v i.castSucc) (v i.succ) 0 ∉ segment ℝ (v j.castSucc) (v j.succ)) :
    ∃ k : ℝ,
      Tendsto (fun t => (polygonLog v (edgeTransverse (v i.castSucc) (v i.succ) t)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (k + Real.pi)) ∧
      Tendsto (fun t => (polygonLog v (edgeTransverse (v i.castSucc) (v i.succ) t)).im)
        (𝓝[<] (0 : ℝ)) (𝓝 (k - Real.pi)) := by
  classical
  let q := edgeTransverse (v i.castSucc) (v i.succ)
  let f (t : ℝ) : ℂ := ∑ j ∈ Finset.univ.erase i, edgeLog (q t) (v j.castSucc) (v j.succ)
  have hc : ContinuousAt f 0 := by
    apply tendsto_finsetSum
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    have hcont := continuousOn_edgeLog (v j.castSucc) (v j.succ)
    have ho : IsOpen (segment ℝ (v j.castSucc) (v j.succ))ᶜ :=
      (isClosed_complex_segment _ _).isOpen_compl
    exact ((hcont.continuousAt (ho.mem_nhds (hoff j hn))).comp
      (continuous_edgeTransverse _ _).continuousAt).tendsto
  have hsplit (t : ℝ) :
      (polygonLog v (q t)).im = (f t).im + (edgeLog (q t) (v i.castSucc) (v i.succ)).im := by
    rw [polygonLog, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Complex.add_im]
  have him : ContinuousAt (fun t => (f t).im) 0 := Complex.continuous_im.continuousAt.comp hc
  refine ⟨(f 0).im, ?_, ?_⟩
  · exact (him.continuousWithinAt.tendsto.add (tendsto_transverse_edgeLog_pos hne)).congr'
      (Eventually.of_forall (fun t => (hsplit t).symm))
  · rw [sub_eq_add_neg]
    exact (him.continuousWithinAt.tendsto.add (tendsto_transverse_edgeLog_neg hne)).congr'
      (Eventually.of_forall (fun t => (hsplit t).symm))

/-- If a transverse line through one cycle edge leaves the frontier on
both sides, that cycle fills the entire boundary of the enclosed region. -/
theorem frontier_eq_polygonTrace_of_transverse {n : ℕ} {v : Fin (n + 1) → ℂ}
    (hloop : v 0 = v (Fin.last n)) {V E : Set ℂ} (hV : IsOpen V)
    (hpV : IsConnected V) (hpE : IsConnected E)
    (htrace : polygonTrace v ⊆ frontier V) (hE : E ⊆ (frontier V)ᶜ)
    (happroach : frontier V ⊆ closure E) (hcover : (frontier V)ᶜ ⊆ V ∪ E)
    (i : Fin n) (hne : v i.castSucc ≠ v i.succ)
    (hoff : ∀ j : Fin n, j ≠ i →
      edgeTransverse (v i.castSucc) (v i.succ) 0 ∉ segment ℝ (v j.castSucc) (v j.succ))
    (hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, edgeTransverse (v i.castSucc) (v i.succ) t ∉ frontier V)
    (hneg : ∀ᶠ t : ℝ in 𝓝[<] 0, edgeTransverse (v i.castSucc) (v i.succ) t ∉ frontier V) :
    frontier V = polygonTrace v := by
  obtain ⟨x, hx⟩ := hpV.nonempty
  obtain ⟨y, hy⟩ := hpE.nonempty
  apply frontier_eq_polygonTrace_of_winding hloop hV hpV.isPreconnected hpE.isPreconnected
    htrace hE happroach hx hy
  intro heq
  have hconst (z : ℂ) (hz : z ∉ frontier V) : polygonLog v z = polygonLog v x := by
    rcases hcover hz with hzV | hzE
    · exact polygonLog_eq_on_preconnected hloop hpV.isPreconnected
        (fun _ hu hc => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hV) (htrace hc) hu) hx hzV
    · rw [heq]
      exact polygonLog_eq_on_preconnected hloop hpE.isPreconnected
        (hE.trans (compl_subset_compl.mpr htrace)) hy hzE
  let g (t : ℝ) := (polygonLog v (edgeTransverse (v i.castSucc) (v i.succ) t)).im
  have htpos : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (polygonLog v x).im) :=
    tendsto_const_nhds.congr' (hpos.mono (fun t ht => (congrArg Complex.im (hconst _ ht)).symm))
  have htneg : Tendsto g (𝓝[<] (0 : ℝ)) (𝓝 (polygonLog v x).im) :=
    tendsto_const_nhds.congr' (hneg.mono (fun t ht => (congrArg Complex.im (hconst _ ht)).symm))
  obtain ⟨k, hkpos, hkneg⟩ := polygonLog_transverse_jump v i hne hoff
  have h₁ := tendsto_nhds_unique htpos hkpos
  have h₂ := tendsto_nhds_unique htneg hkneg
  linarith [Real.pi_pos]

end

end Mo510489
end BundlePart027


/- Source module: Mo510489.PolygonOuterBoundary -/
section BundlePart028



/-!
# The polygonal boundary of the filled enclosure

At an interior point of one graph edge, the entire frontier agrees locally
with that edge. The jump of winding across it distinguishes the connected
interior and exterior and forces the graph cycle to cover the frontier.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private theorem point_off_grid_of_mem_openSegment {L : Fin 2 → Finset ℝ}
    {a b x : Plane} (he : IsGridEdge L a b) (hx : x ∈ openSegment ℝ a b) :
    x ∉ gridVertices L := by
  obtain ⟨_, _, i, hi, _, hgap⟩ := he
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  intro hg
  apply hgap _ (hg i)
  change (AffineMap.lineMap (k := ℝ) a b t) i ∈ Ioo (a i) (b i)
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith only [mul_pos ht.1 (sub_pos.mpr hi)],
    by nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hi)]⟩

/-- Every cycle of a grid frontier separating a connected open interior
from a connected open exterior traces the entire boundary. -/
theorem frontierCycle_covers_frontier {L : Fin 2 → Finset ℝ} {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    {V : Set Plane} (ho : IsOpen V) (hcon : IsConnected V) (hext : IsConnected (closure V)ᶜ)
    (hregular : closure (closure V)ᶜ = Vᶜ) (hF : frontier V = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} {w : (frontierGraph edges).Walk p p} (hw : w.IsCycle) :
    ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval = frontier V ∧
      ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (γ (t i.castSucc)) (γ (t i.succ))) := by
  obtain ⟨v, hm, hloop, hinj, hv, he, hdis⟩ := frontierCycle_indexed_segments hedges hF hw
  let e := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  let aff := Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.toAffineEquiv.toAffineMap
  let z := e ∘ v
  let U := e '' V
  let E := (closure U)ᶜ
  let A (f : Plane × Plane) := e '' segment ℝ f.1 f.2
  have hs (a b : Plane) : e '' segment ℝ a b = segment ℝ (e a) (e b) :=
    image_segment ℝ aff a b
  have hs' (a b : Plane) : e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    image_openSegment ℝ aff a b
  have hU : IsOpen U := e.isOpenMap V ho
  have hcu : IsConnected U := hcon.image e e.continuous.continuousOn
  have hEimage : E = e '' (closure V)ᶜ := by
    change (closure (e '' V))ᶜ = _
    rw [e.image_compl, e.image_closure]
  have hcE : IsConnected E := hEimage.symm ▸ hext.image e e.continuous.continuousOn
  have huF : frontier U = ⋃ f ∈ edges, A f := by
    change frontier (e '' V) = _
    rw [← e.image_frontier, hF, image_iUnion]
    exact iUnion_congr (fun _ => image_iUnion)
  have hc : polygonTrace z = e '' (⋃ i : Fin w.length, segment ℝ (v i.castSucc) (v i.succ)) := by
    rw [polygonTrace, image_iUnion]
    exact iUnion_congr (fun i => (hs (v i.castSucc) (v i.succ)).symm)
  have htrace : polygonTrace z ⊆ frontier U := by
    rw [hc, ← e.image_frontier]
    exact image_mono (iUnion_subset fun i => (he i).2)
  have hreg : closure E = Uᶜ := by
    rw [hEimage, ← e.image_closure, hregular, e.image_compl]
  have happroach : frontier U ⊆ closure E := by
    rw [hreg, hU.frontier_eq]
    exact fun _ hz => hz.2
  have hcover : (frontier U)ᶜ ⊆ U ∪ E := by
    intro x hx
    by_cases hu : x ∈ U
    · exact Or.inl hu
    · exact Or.inr (fun hcl => hx (hU.frontier_eq.symm ▸ ⟨hcl, hu⟩))
  let i : Fin w.length := ⟨0, by omega⟩
  let a := z i.castSucc
  let b := z i.succ
  have hab : a ≠ b := fun h => (he i).1 (e.injective h)
  obtain ⟨f, hf, hEdge, hA, hAo⟩ : ∃ f ∈ edges, IsGridEdge L f.1 f.2 ∧
      A f = segment ℝ a b ∧ e '' openSegment ℝ f.1 f.2 = openSegment ℝ a b := by
    have ha := w.adj_getVert_succ i.isLt
    have ha' : (frontierGraph edges).Adj
        (w.getVert i.castSucc.val) (w.getVert i.succ.val) := ha
    have he' : (w.getVert i.castSucc.val).val ≠ (w.getVert i.succ.val).val :=
      fun h => ha'.1 (Subtype.ext h)
    rcases ha'.2 with h | h
    · refine ⟨_, h, (hedges _ h).resolve_left (fun h' => he' h'.1), ?_, ?_⟩
      · simpa only [A, a, b, z, Function.comp_apply, hv] using hs _ _
      · simpa only [a, b, z, Function.comp_apply, hv] using hs' _ _
    · refine ⟨_, h, (hedges _ h).resolve_left (fun h' => he'.symm h'.1), ?_, ?_⟩
      · rw [segment_symm ℝ a b]
        simpa only [A, a, b, z, Function.comp_apply, hv] using hs _ _
      · rw [openSegment_symm ℝ a b]
        simpa only [a, b, z, Function.comp_apply, hv] using hs' _ _
  have hmid := edgeTransverse_zero_mem_openSegment a b
  obtain ⟨x, hx, heq⟩ : edgeTransverse a b 0 ∈ e '' openSegment ℝ f.1 f.2 := hAo.symm ▸ hmid
  have hmiss (j : Plane × Plane) (hj : j ∈ edges) (hn : j ≠ f) :
      edgeTransverse a b 0 ∉ A j := by
    rintro ⟨y, hy, hyq⟩
    have hxy := e.injective (heq.trans hyq.symm)
    subst y
    rcases hedges j hj with ⟨hjend, hjgrid⟩ | hjgrid
    · rw [← hjend, segment_same] at hy
      exact point_off_grid_of_mem_openSegment hEdge hx ((mem_singleton_iff.mp hy).symm ▸ hjgrid)
    · exact disjoint_left.mp (hEdge.disjoint_openSegment hjgrid (Ne.symm hn)) hx hy
  have hclosed (j : Plane × Plane) (_ : j ∈ edges) : IsClosed (A j) := by
    change IsClosed (e '' segment ℝ j.1 j.2)
    rw [hs]
    exact isClosed_complex_segment _ _
  obtain ⟨hpos, hneg⟩ := eventually_edgeTransverse_notMem_finite_union A hclosed hab hA.subset hmiss
  have hoff (j : Fin w.length) (hn : j ≠ i) :
      edgeTransverse a b 0 ∉ segment ℝ (z j.castSucc) (z j.succ) := by
    intro h
    have hm' : edgeTransverse a b 0 ∈ e '' openSegment ℝ (v i.castSucc) (v i.succ) := by
      rw [hs']
      exact hmid
    change edgeTransverse a b 0 ∈ segment ℝ (e (v j.castSucc)) (e (v j.succ)) at h
    rw [← hs] at h
    obtain ⟨u, hu, he'⟩ := hm'
    obtain ⟨q, hq, hq'⟩ := h
    exact disjoint_left.mp (hdis i j (Ne.symm hn)) hu (e.injective (he'.trans hq'.symm) ▸ hq)
  have hout : frontier U = polygonTrace z :=
    frontier_eq_polygonTrace_of_transverse (congrArg e hloop) hU hcu hcE htrace
      (compl_subset_compl.mpr frontier_subset_closure) happroach hcover i hab hoff
      (huF.symm ▸ hpos) (huF.symm ▸ hneg)
  have hwhole := e.injective.image_injective ((e.image_frontier V).trans (hout.trans hc))
  obtain ⟨γ, t, ht, ht0, ht1, hg, hi, hl, hvtx, himages, himage⟩ :=
    exists_polygon_parametrization (by omega) v hloop hinj (fun i => (he i).1) hdis
  refine ⟨γ, w.length, t, hm, ht, ht0, ht1, hg, hi, hl, himage.trans hwhole.symm, ?_⟩
  intro j u hu
  rw [hvtx, hvtx, ← himages]
  exact mem_image_of_mem _ hu

/-- Compact subsets of the original domain admit filled enclosures with an
entire boundary parametrized by a single simple polygonal loop. -/
theorem exists_relativelyCompact_simple_polygon_boundary
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Set Plane, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsConnected V ∧ IsConnected Vᶜ ∧
      ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
        3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
        ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧ γ '' interval = frontier V ∧
        ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
          (segment ℝ (γ (t i.castSucc)) (γ (t i.succ))) := by
  obtain ⟨V, _, _, ho, hKV, hVc, hVU, hcon, hext, hreg, hedges, hF, _, _, _, hw⟩ :=
    exists_relativelyCompact_cycle_frontier_enclosure hU hsc hK hKU
  exact ⟨V, ho, hKV, hVc, hVU, hcon, hreg ▸ hext.closure,
    frontierCycle_covers_frontier hedges ho hcon hext hreg hF hw⟩

/-- The compact enclosure construction reduces the polygon exhaustion to
simple connectedness of bounded planar domains with connected complement. -/
theorem jordanEnclosure_of_connected_complement
    (simplyConnected : ∀ V : Set Plane, IsOpen V → Bornology.IsBounded V → IsConnected V →
      IsConnected Vᶜ → OMA.S_mo_510489.IsSimplyConnected V)
    {U : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U) :
    JordanEnclosure U := by
  intro W _ _ hWc hWU
  obtain ⟨V, ho, hWV, hVc, hVU, hcon, hext, hcurve⟩ :=
    exists_relativelyCompact_simple_polygon_boundary hU hsc hWc hWU
  have hb := hVc.isBounded.subset (subset_closure : V ⊆ closure V)
  exact ⟨V, ⟨ho, hb, simplyConnected V ho hb hcon hext, hcurve⟩, hWV, hVc, hVU⟩

/-- With the planar simple-connectedness criterion and Bishop's normalized
geometry, the registered crosscut decomposition follows. -/
theorem crosscutDecomposition_of_connected_complement_and_bishop
    (simplyConnected : ∀ V : Set Plane, IsOpen V → Bornology.IsBounded V → IsConnected V →
      IsConnected Vᶜ → OMA.S_mo_510489.IsSimplyConnected V)
    (bishop : NormalizedBishopPolygonInput) : CrosscutDecomposition :=
  crosscutDecomposition_of_normalized_polygon_inputs
    (fun _ hU hsc _ => jordanEnclosure_of_connected_complement simplyConnected hU hsc) bishop

end

end Mo510489
end BundlePart028


/- Source module: Mo510489.PolygonDisk -/
section BundlePart029



/-!
# From the polygonal boundary to a disk

The boundary parametrization descends to a homeomorphism from the circle.
An ambient extension carries the open disk onto the bounded region and
transports its based contractions.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

noncomputable section

/-- A parametrized simple closed curve is homeomorphic to the additive circle. -/
def simpleLoopHomeomorph {γ : Curve} (hc : ContinuousOn γ interval)
    (hi : InjOn γ (Ico 0 1)) (hl : γ 0 = γ 1) :
    AddCircle (1 : ℝ) ≃ₜ (γ '' interval) := by
  let lift : AddCircle (1 : ℝ) → Plane := AddCircle.liftIco 1 0 γ
  have hlt (x : AddCircle (1 : ℝ)) : ((AddCircle.equivIco 1 0 x : ℝ)) ∈ Ico 0 1 := by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 x).property
  have hmem (x : AddCircle (1 : ℝ)) : lift x ∈ γ '' interval :=
    ⟨_, ⟨(hlt x).1, (hlt x).2.le⟩, rfl⟩
  let f (x : AddCircle (1 : ℝ)) : γ '' interval := ⟨lift x, hmem x⟩
  have hin : Function.Injective f := by
    intro x y hxy
    apply (AddCircle.equivIco 1 0).injective
    apply Subtype.ext
    exact hi (hlt x) (hlt y) (congrArg Subtype.val hxy)
  have hsur : Function.Surjective f := by
    rintro ⟨z, t, ht, rfl⟩
    have hpar {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
        lift (u : AddCircle (1 : ℝ)) = γ u := AddCircle.liftIco_zero_coe_apply hu
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · exact ⟨t, Subtype.ext (hpar ⟨ht.1, h⟩)⟩
    · exact ⟨0, Subtype.ext ((hpar ⟨le_rfl, zero_lt_one⟩).trans hl)⟩
  have hcont : Continuous f :=
    (AddCircle.liftIco_zero_continuous hl hc).subtype_mk hmem
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hin, hsur⟩) hcont

/-- The unit sphere in the registered plane is homeomorphic to the usual
complex circle. -/
def planeUnitSphereHomeomorph : (sphere (0 : Plane) 1) ≃ₜ Circle := by
  let l := Complex.orthonormalBasisOneI.repr.symm
  have h : l '' sphere (0 : Plane) 1 = sphere (0 : ℂ) 1 := by rw [l.image_sphere, map_zero]
  exact (l.toHomeomorph.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr h)

/-- A set homeomorphic to the unit sphere has a simple closed interval
parametrization, in the form used by Jordan–Schönflies. -/
theorem exists_simpleLoop_of_sphereHomeomorph {C : Set Plane} (e : (sphere (0 : Plane) 1) ≃ₜ C) :
    ∃ γ : Curve, ContinuousOn γ interval ∧ γ 0 = γ 1 ∧ InjOn γ (Ico 0 1) ∧
      γ '' interval = C := by
  let h := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
    (planeUnitSphereHomeomorph.symm.trans e)
  let γ (t : ℝ) : Plane := (h (t : AddCircle (1 : ℝ))).val
  have hγ : Continuous γ := continuous_subtype_val.comp
    (h.continuous.comp (AddCircle.continuous_mk' (1 : ℝ)))
  refine ⟨γ, hγ.continuousOn, ?_, ?_, ?_⟩
  · simp [γ, AddCircle.coe_period]
  · intro x hx y hy hxy
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1)
      (by simpa using hx) (by simpa using hy)).mp
    exact h.injective (Subtype.ext hxy)
  · apply subset_antisymm
    · rintro _ ⟨t, _, rfl⟩
      exact (h (t : AddCircle (1 : ℝ))).property
    · intro x hx
      let q := h.symm ⟨x, hx⟩
      let t := AddCircle.equivIco 1 0 q
      have ht : (t : ℝ) ∈ Ico 0 1 := by simpa only [zero_add] using t.property
      have htq : ((t : ℝ) : AddCircle (1 : ℝ)) = q :=
        (AddCircle.equivIco 1 0).symm_apply_apply q
      exact ⟨t, ⟨ht.1, ht.2.le⟩, by simp [γ, htq, q]⟩

/-- The registered based-loop condition holds on every nonempty convex
plane set by straight-line interpolation. -/
theorem registered_simplyConnected_of_convex {V : Set Plane} (hc : Convex ℝ V)
    (hne : V.Nonempty) : OMA.S_mo_510489.IsSimplyConnected V := by
  refine ⟨hne, ?_, ?_⟩
  · intro x hx y hy
    refine ⟨AffineMap.lineMap x y, ?_, ?_, AffineMap.lineMap_apply_zero _ _,
      AffineMap.lineMap_apply_one _ _⟩
    · apply Continuous.continuousOn
      change Continuous fun t : ℝ => AffineMap.lineMap x y t
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    · exact fun _ ht => hc.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  · intro x hx γ hγ
    let H (p : ℝ × ℝ) := AffineMap.lineMap (γ p.2) x p.1
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · have hγ' : ContinuousOn (fun p : ℝ × ℝ => γ p.2) (interval ×ˢ interval) :=
        hγ.1.comp continuous_snd.continuousOn (fun _ ht => ht.2)
      unfold H
      simp only [AffineMap.lineMap_apply_module]
      exact (((continuous_const.sub continuous_fst).continuousOn.smul hγ').add
        (continuous_fst.smul continuous_const).continuousOn)
    · exact fun _ ht => hc.segment_subset (hγ.2.1 ht.2) hx (lineMap_mem_segment ℝ _ _ ht.1)
    · exact fun _ _ => ⟨AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _⟩
    · intro t _
      change AffineMap.lineMap (γ 0) x t = x ∧ AffineMap.lineMap (γ 1) x t = x
      simp [hγ.2.2.1, hγ.2.2.2]

private theorem eq_ball_of_frontier_sphere {V : Set Plane} (ho : IsOpen V)
    (hb : Bornology.IsBounded V) (hne : V.Nonempty) (hF : frontier V = sphere (0 : Plane) 1) :
    V = ball (0 : Plane) 1 := by
  have hside {S : Set Plane} (hs : IsPreconnected S) (hds : Disjoint S (sphere (0 : Plane) 1))
      (hmeet : (S ∩ V).Nonempty) : S ⊆ V := by
    apply hs.subset_of_closure_inter_subset ho hmeet
    intro y hy
    by_contra hout
    exact disjoint_left.mp hds hy.2 (hF ▸ (ho.frontier_eq.symm ▸ ⟨hy.1, hout⟩))
  have hin : V ⊆ ball (0 : Plane) 1 := by
    intro x hx
    rw [mem_ball_zero_iff]
    by_contra! hle
    have hlt : 1 < ‖x‖ := lt_of_le_of_ne hle (fun heq =>
      disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho)
        (hF.symm ▸ mem_sphere_zero_iff_norm.mpr heq.symm) hx)
    let S := (fun t : ℝ => t • x) '' Ici (1 : ℝ)
    have hs : IsPreconnected S := isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
    have hdis : Disjoint S (sphere (0 : Plane) 1) := by
      apply disjoint_left.mpr
      rintro _ ⟨t, ht, rfl⟩ hrs
      have htn : 0 ≤ t := zero_le_one.trans ht
      have heq := mem_sphere_zero_iff_norm.mp hrs
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htn] at heq
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (norm_nonneg x)]
    have hmeet : (S ∩ V).Nonempty := ⟨x, ⟨1, self_mem_Ici, one_smul ℝ x⟩, hx⟩
    have hSV := hside hs hdis hmeet
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    let t := max 1 (R + 1)
    have ht : 1 ≤ t := le_max_left _ _
    have hlt' : R + 1 ≤ t := le_max_right _ _
    have hlarge := hR (t • x) (hSV ⟨t, ht, rfl⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)] at hlarge
    nlinarith [mul_nonneg (zero_le_one.trans ht) (sub_nonneg.mpr hle)]
  apply subset_antisymm hin
  apply hside (convex_ball _ _).isPreconnected
  · exact disjoint_left.mpr (fun _ hx hy =>
      (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hy))
  · exact hne.mono (fun _ hx => ⟨hin hx, hx⟩)

/-- A plane homeomorphism carrying the unit sphere onto the boundary of a
bounded open domain carries the disk onto that domain. -/
theorem image_ball_of_sphere_extension {V : Set Plane} (ho : IsOpen V)
    (hc : IsCompact (closure V)) (hne : V.Nonempty)
    (F : Plane ≃ₜ Plane) (hF : F '' sphere (0 : Plane) 1 = frontier V) :
    F '' ball (0 : Plane) 1 = V := by
  let W := F.symm '' V
  have hw : IsOpen W := F.symm.isOpenMap V ho
  have hWc : IsCompact (closure W) := by
    rw [← F.symm.image_closure]
    exact hc.image F.symm.continuous
  have hWne : W.Nonempty := hne.image _
  have hf : frontier W = sphere (0 : Plane) 1 := by
    rw [← F.symm.image_frontier, ← hF, ← image_comp]
    simp
  have hWB := eq_ball_of_frontier_sphere hw (hWc.isBounded.subset subset_closure) hWne hf
  rw [← hWB, ← image_comp]
  simp

theorem registered_simplyConnected_of_sphere_extension {V : Set Plane} (ho : IsOpen V)
    (hc : IsCompact (closure V)) (hne : V.Nonempty)
    (F : Plane ≃ₜ Plane) (hF : F '' sphere (0 : Plane) 1 = frontier V) :
    OMA.S_mo_510489.IsSimplyConnected V := by
  rw [← image_ball_of_sphere_extension ho hc hne F hF]
  exact simplyConnected_image F (registered_simplyConnected_of_convex (convex_ball _ _)
    ⟨0, mem_ball_self zero_lt_one⟩)

/-- The form of ambient Jordan–Schönflies used by the polygon construction. -/
def PolygonSphereExtension : Prop :=
  ∀ {C : Set Plane}, (sphere (0 : Plane) 1 ≃ₜ C) →
    ∃ F : Plane ≃ₜ Plane, F '' sphere (0 : Plane) 1 = C

/-- An ambient extension theorem supplies the missing simply connected
interiors of the polygonal exhaustion. -/
theorem jordanEnclosure_of_sphere_extension (extend : PolygonSphereExtension)
    {U : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U) :
    JordanEnclosure U := by
  intro W _ _ hWc hWU
  obtain ⟨V, ho, hWV, hVc, hVU, hconn, _, γ, m, t, hm, ht, ht0, ht1, hc, hi, hl, him, he⟩ :=
    exists_relativelyCompact_simple_polygon_boundary hU hsc hWc hWU
  have hb := hVc.isBounded.subset (subset_closure : V ⊆ closure V)
  let e := planeUnitSphereHomeomorph.trans
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.trans
      ((simpleLoopHomeomorph hc hi hl).trans (Homeomorph.setCongr him)))
  obtain ⟨F, hF⟩ := extend e
  have hsim := registered_simplyConnected_of_sphere_extension ho hVc hconn.nonempty F hF
  exact ⟨V, ⟨ho, hb, hsim, γ, m, t, hm, ht, ht0, ht1, hc, hi, hl, him, he⟩, hWV, hVc, hVU⟩

/-- A sphere extension and the normalized Bishop decomposition imply the
registered conjecture through the verified polygonal exhaustion. -/
theorem crosscutDecomposition_of_sphere_extension_and_bishop
    (extend : PolygonSphereExtension) (bishop : NormalizedBishopPolygonInput) :
    CrosscutDecomposition :=
  crosscutDecomposition_of_normalized_polygon_inputs
    (fun _ hU hsc _ => jordanEnclosure_of_sphere_extension extend hU hsc) bishop

end

end Mo510489
end BundlePart029


open Set Metric
open scoped NNReal InnerProductSpace
open OMA.S_mo_510489
open Mo510489
namespace MO510489ReductionCheck
open OMA.R_mo_510489_R1
lemma h2_input : H2 → NormalizedBishopPolygonInput := by
  rintro ⟨A, b, M, k, hA, hb, hM, hk, h⟩
  refine ⟨A, b, M, k, hA, hb, hM, hk, ?_⟩
  intro P hp
  obtain ⟨G, hG, hs, hpath⟩ := h P hp
  refine ⟨G, ?_, hs, hpath⟩
  intro g hg
  obtain ⟨hc, a, v, w, c, r, hp, hw, hball, hcont, hf, hl, hs, ha⟩ := hG g hg
  exact ⟨hc, ⟨⟨(a, v, w), c, r, hp, hw, hball, hcont, hf, hl, hs, ha⟩⟩⟩
end MO510489ReductionCheck

theorem OMA.solution : OMA.R_mo_510489_R1.H3 := by
  intro htop hpoly
  exact Mo510489.crosscutDecomposition_of_sphere_extension_and_bishop htop
    (MO510489ReductionCheck.h2_input hpoly)
