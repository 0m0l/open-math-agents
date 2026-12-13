import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Spec

/-!
Formalization of MathOverflow 293035:
"Let $X$ be an integral scheme of finite type over a field $k$. If $k' \supseteq k$ is a field
extension, then $X' = X \otimes_k k'$ is not necessarily integral. Why does each irreducible
component of $X'$ have the same dimension of $X$?"

We formalize the theorem that for every field extension `k' / k` and every integral scheme `X`
of finite type over `Spec k`, every irreducible component `Z` of the base change
`X' = X ×_{Spec k} Spec k'` has the same topological Krull dimension as `X`.
-/

namespace OMA.S_mo_293035

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Every irreducible component of the base change `X ×_{Spec k} Spec k'` of an integral scheme
`X` of finite type over a field `k` along a field extension `k' / k` has the same topological Krull
dimension as `X`. -/
theorem main :
    ∀ {k k' : Type} [Field k] [Field k'] [Algebra k k']
      (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
      [IsIntegral X] [LocallyOfFiniteType f] [QuasiCompact f],
      ∀ Z ∈ irreducibleComponents
        ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k'))) : Scheme.{0}),
        topologicalKrullDim Z = topologicalKrullDim X := by
  sorry

end OMA.S_mo_293035
