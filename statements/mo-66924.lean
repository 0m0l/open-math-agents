import Mathlib

namespace OMA.S_mo_66924

/-- A real Lie algebra equipped with an `ad`-invariant inner product, modeling the tangent space
at the identity of a Lie group with a bi-invariant Riemannian metric. -/
structure BiInvariantLieAlgebra where
  G : Type
  [normedAddCommGroup : NormedAddCommGroup G]
  [innerProductSpace : InnerProductSpace ℝ G]
  bracket : G → G → G
  bracket_skew : ∀ X Y : G, bracket X Y = -bracket Y X
  bracket_jacobi : ∀ X Y Z : G,
    bracket X (bracket Y Z) + bracket Y (bracket Z X) + bracket Z (bracket X Y) = 0
  ad_skew : ∀ Z X Y : G,
    inner ℝ (bracket Z X) Y + inner ℝ X (bracket Z Y) = 0

/-- The Riemann curvature tensor (up to the positive constant factor `1/4`) of a bi-invariant
Riemannian metric on a Lie group: `R(X, Y)Z = -[[X, Y], Z]`. -/
def biInvariantCurvature (L : BiInvariantLieAlgebra) (X Y Z : L.G) : L.G :=
  letI := L.normedAddCommGroup
  (-L.bracket (L.bracket X Y) Z)

/-- For any real Lie algebra equipped with an `ad`-invariant inner product, the bi-invariant
curvature tensor `R(X, Y)Z = -[[X, Y], Z]` satisfies:
1. the algebraic Bianchi identity `R(X, Y)Z + R(Y, Z)X + R(Z, X)Y = 0`,
2. pair symmetry `⟨R(X, Y)Z, W⟩ = ⟨R(Z, W)X, Y⟩`,
3. the sectional curvature formula `-⟨R(X, Y)X, Y⟩ = ‖[X, Y]‖^2` and hence nonnegativity
   `-⟨R(X, Y)X, Y⟩ ≥ 0`. -/
theorem main :
    ∀ L : BiInvariantLieAlgebra,
      letI := L.normedAddCommGroup
      letI := L.innerProductSpace
      (∀ X Y Z : L.G,
        biInvariantCurvature L X Y Z + biInvariantCurvature L Y Z X +
          biInvariantCurvature L Z X Y = 0) ∧
      (∀ X Y Z W : L.G,
        inner ℝ (biInvariantCurvature L X Y Z) W =
          inner ℝ (biInvariantCurvature L Z W X) Y) ∧
      (∀ X Y : L.G,
        -inner ℝ (biInvariantCurvature L X Y X) Y = ‖L.bracket X Y‖ ^ 2 ∧
        0 ≤ -inner ℝ (biInvariantCurvature L X Y X) Y) := by
  sorry

end OMA.S_mo_66924
