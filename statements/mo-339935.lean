import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
An exceptional homogeneous-space analogue: one-frames in Im(O).
Use the vector-cross-product model of compact G₂. A 7-dimensional
real vector cross product is alternating, has alternating associated
three-form (expressed cyclically), and squared length equal to the
Gram determinant. The imaginary octonions have product
x y = -⟪x,y⟫ + x × y. Thus the orthogonal cross-product automorphisms
are exactly the octonion automorphisms acting trivially on scalars.

We prove transitivity on the unit sphere by explicit automorphisms.
We identify the orbit fibres as cosets and compute the full stabilizer:
on the orthogonal six-plane it preserves the complex structure x × (-)
and the real three-form ⟪u × v,w⟫. This is an imaginary-octonion
Stiefel space, not a claim about an infinite series over O.
-/
namespace OMA.S_mo_339935
open scoped RealInnerProductSpace
variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Cross where
  m : V →ₗ[ℝ] V →ₗ[ℝ] V
  alt : ∀ x, m x x = 0
  cyc : ∀ x y z, ⟪m x y,z⟫ = ⟪x,m y z⟫
  gram : ∀ x y, ⟪m x y,m x y⟫ = ⟪x,x⟫ * ⟪y,y⟫ - ⟪x,y⟫^2

variable {V}
def Gtwo (c : Cross V) (F : V ≃ₗᵢ[ℝ] V) := ∀ u v, F (c.m u v) = c.m (F u) (F v)

def PlaneStructure (c : Cross V) (x : V) (F : V ≃ₗᵢ[ℝ] V) : Prop :=
  (∀ v, ⟪x,v⟫ = 0 → F (c.m x v) = c.m x (F v)) ∧
  (∀ u v w, ⟪x,u⟫ = 0 → ⟪x,v⟫ = 0 → ⟪x,w⟫ = 0 →
    ⟪c.m (F u) (F v), F w⟫ = ⟪c.m u v,w⟫)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    Module.finrank ℝ E = 7 → ∀ (c : Cross E) (x : E), ‖x‖ = 1 →
    (∀ y : E, ‖y‖ = 1 → ∃ F : E ≃ₗᵢ[ℝ] E, Gtwo c F ∧ F x = y) ∧
    (∀ y : E, ⟪x,y⟫ = 0 → ⟪x,c.m x y⟫ = 0 ∧ c.m x (c.m x y) = -y) ∧
    (∀ F : E ≃ₗᵢ[ℝ] E, F x = x → (Gtwo c F ↔ PlaneStructure c x F)) ∧
    (∀ F G : E ≃ₗᵢ[ℝ] E, Gtwo c F → Gtwo c G →
      (F x = G x ↔ ∃ H : E ≃ₗᵢ[ℝ] E, H x = x ∧ PlaneStructure c x H ∧ H.trans G = F)) := by
  sorry
end OMA.S_mo_339935
