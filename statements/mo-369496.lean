import Mathlib

/-!
# Uniformization theorem with boundary in the non-compact case
Source: https://mathoverflow.net/questions/369496

A counterexample uses the full closed upper half-plane as the bordered
surface. Its interior metric is the pullback of the Euclidean metric by
the smooth bijection F specified below; the derivative is injective.
Thus complex differentiability in the F chart expresses
conformality for this metric, and harmonicity there is Euclidean
harmonicity. F preserves height and extends continuously onto the full
closed half-plane, collapsing a nontrivial boundary interval. A
homeomorphic extension of any conformal equivalence would give a
holomorphic inverse in the F coordinates that vanishes on an interval
of the real axis, which is impossible.

The page comment describes a partial border. Here the boundary is the
entire real axis and F reaches every point of the target boundary.
-/

namespace OMA.S_mo_369496

open Set InnerProductSpace
open scoped Manifold ContDiff

abbrev ClosedHalfPlane := {z : ℂ // 0 ≤ z.im}

def halfPlaneModel : ModelWithCorners ℝ ℂ ClosedHalfPlane where
  toFun := Subtype.val
  invFun z := ⟨⟨z.re, max z.im 0⟩, le_max_right _ _⟩
  source := univ
  target := {z | 0 ≤ z.im}
  map_source' z _ := z.property
  map_target' _ _ := mem_univ _
  left_inv' z _ := Subtype.ext (Complex.ext rfl (max_eq_left z.property))
  right_inv' _ hz := Complex.ext rfl (max_eq_left hz)
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    rw [show range (Subtype.val : ClosedHalfPlane → ℂ) = {z | 0 ≤ z.im} by
      ext z
      exact ⟨fun ⟨w, hw⟩ => hw ▸ w.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩]
    exact convex_halfSpace_im_ge 0
  nonempty_interior' := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} :=
      isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_im
    have hsub : {z : ℂ | 0 < z.im} ⊆ range (Subtype.val : ClosedHalfPlane → ℂ) :=
      fun z hz => ⟨⟨z, le_of_lt hz⟩, rfl⟩
    exact ⟨Complex.I, interior_maximal hsub hopen (by simp)⟩
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (Complex.continuous_im.max continuous_const))).subtype_mk _

def height (z : ClosedHalfPlane) : ℝ := z.val.im

def interiorHalfPlane : Set ℂ := {z | 0 < z.im}

noncomputable def collapse (z : ℂ) : ℂ :=
  ⟨z.re + (Real.sqrt ((z.re - 1)^2 + z.im^2) -
    Real.sqrt ((z.re + 1)^2 + z.im^2)) / 2, z.im⟩

noncomputable def inverseInCoordinates (e : ClosedHalfPlane ≃ₜ ClosedHalfPlane) (z : ℂ) : ℂ :=
  if hz : 0 ≤ z.im then collapse (e.symm ⟨z, hz⟩).val else 0

theorem main :
    SimplyConnectedSpace ClosedHalfPlane ∧
    IsManifold halfPlaneModel ∞ ClosedHalfPlane ∧
    ContMDiff halfPlaneModel 𝓘(ℝ, ℝ) ∞ height ∧
    HarmonicOnNhd Complex.im interiorHalfPlane ∧
    (∃ z : ClosedHalfPlane, halfPlaneModel.IsBoundaryPoint z) ∧
    IsConnected {z : ClosedHalfPlane | halfPlaneModel.IsBoundaryPoint z} ∧
    (∀ z : ClosedHalfPlane, (halfPlaneModel.IsBoundaryPoint z → height z = 0) ∧
      (¬ halfPlaneModel.IsBoundaryPoint z → 0 < height z)) ∧
    Continuous collapse ∧
    Set.SurjOn collapse {z | 0 ≤ z.im} {z | 0 ≤ z.im} ∧
    Set.BijOn collapse interiorHalfPlane interiorHalfPlane ∧
    ContDiffOn ℝ ∞ collapse interiorHalfPlane ∧
    (∀ z ∈ interiorHalfPlane, Function.Injective (fderiv ℝ collapse z)) ∧
    (∀ z : ℂ, (collapse z).im = z.im) ∧
    ¬ (∃ e : ClosedHalfPlane ≃ₜ ClosedHalfPlane,
      (∀ z : ClosedHalfPlane, 0 < height z ↔ 0 < height (e z)) ∧
      DifferentiableOn ℂ (inverseInCoordinates e) interiorHalfPlane) := by
  sorry

end OMA.S_mo_369496
