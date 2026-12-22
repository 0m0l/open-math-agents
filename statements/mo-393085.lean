import Mathlib

/-!
# Can a manifold be triangulated with minimal surfaces

Source: https://mathoverflow.net/questions/393085
Credit: @qadmium
Use smooth manifolds without boundary. Nash’s smooth isometric embedding theorem allows every
metric to be represented by an induced metric. A triangulation is a homeomorphism from a finite
simplicial complex. Test the relative interiors of the codimension-one faces. In an orthonormal
frame the normal component in M of the second derivative trace gives the mean curvature trace.
-/

namespace OMA.S_mo_393085

open scoped ContDiff InnerProductSpace Topology

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

def OrthonormalPatch {k m : ℕ} (S : Set (E m)) (x : E m) (f : E k → E m) : Prop :=
  f 0 = x ∧ Isometry (fderiv ℝ f 0) ∧
    ∃ U : Set (E k), IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      Topology.IsEmbedding (U.domRestrict f) ∧ f '' U ⊆ S ∧ f '' U ∈ 𝓝[S] x

def MinimalIn {m : ℕ} (k : ℕ) (M F : Set (E m)) : Prop :=
  F ⊆ M ∧ ∀ x ∈ F, ∃ f : E k → E m, OrthonormalPatch F x f ∧
    ∀ v ∈ tangentConeAt ℝ M x, (∀ w, ⟪v, fderiv ℝ f 0 w⟫_ℝ = 0) →
      ∑ i : Fin k, ⟪v, fderiv ℝ (fderiv ℝ f) 0
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)⟫_ℝ = 0

def OpenFace {d : ℕ} (s : Finset (E d)) : Set (E d) :=
  intrinsicInterior ℝ (convexHull ℝ (s : Set (E d)))

theorem main :
    ∀ (n m : ℕ) (M : Set (E m)), IsCompact M →
      (∀ x ∈ M, ∃ f : E n → E m, OrthonormalPatch M x f) →
      ∃ (d : ℕ) (K : Geometry.SimplicialComplex ℝ (E d)) (h : K.space ≃ₜ M),
        K.faces.Finite ∧ (∀ s ∈ K.facets, s.card = n + 1) ∧
        ∀ s ∈ K.faces, s.card = n →
          MinimalIn (n - 1) M {y | ∃ x : K.space, x.val ∈ OpenFace s ∧ (h x).val = y} := by
  sorry

end OMA.S_mo_393085
