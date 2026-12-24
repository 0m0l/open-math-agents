import Mathlib

/-!
# Classification of torsion-free modules by the Hilbert scheme of points

Source: https://mathoverflow.net/questions/175940#comment440530_175940

The author's follow-up asks whether the union of the Hilbert schemes of points
classifies the isomorphism classes of torsion-free sheaves on a smooth affine
variety. For the coordinate ring `R` of a smooth affine integral variety over a
field `k`, take the map that sends a point to its defining ideal as an
`R`-module. A `k`-point of the length-`n` Hilbert scheme is represented by an
ideal `I` with `dimₖ (R ⧸ I) = n`. Taking the union over all lengths amounts
to requiring that the quotient be finite-dimensional over `k`. Length zero
allows the unit ideal.

The proposed classification says that every finitely generated torsion-free
`R`-module is isomorphic to one such ideal and that two such ideals are
isomorphic as modules only if they are equal.
-/

namespace OMA.S_mo_175940

universe u

theorem main :
    ∀ (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
      [Algebra.Smooth k R],
      (∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
        [Module.IsTorsionFree R M],
        ∃ I : Ideal R, Module.Finite k (R ⧸ I) ∧ Nonempty (M ≃ₗ[R] I)) ∧
      (∀ I J : Ideal R, Module.Finite k (R ⧸ I) → Module.Finite k (R ⧸ J) →
        Nonempty (I ≃ₗ[R] J) → I = J) := by
  sorry

end OMA.S_mo_175940
