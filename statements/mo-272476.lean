import Mathlib

/-!
Source: https://mathoverflow.net/questions/272476

The concrete claim is that every endotrivial module over the group algebra of a finite
`p`-group, over a field of characteristic `p > 0`, is a direct sum of an
indecomposable submodule and a projective submodule. Endotrivial means that the tensor
product of the dual with the original module, with the diagonal group action, is
isomorphic to the direct sum of the one-dimensional trivial module and a projective.
For a finite group, finite generation over the group algebra is equivalent to finite
dimension over the field. We use the equivalent category of linear representations.
-/

namespace OMA.S_mo_272476

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v

theorem main :
    ∀ (k : Type u) (G : Type v) [Field k] [Group G] [Finite G]
      (p : ℕ) (hp : p.Prime) [CharP k p] (hG : IsPGroup p G)
      (M : Rep.{u} k G) [Module.Finite k M]
      (Q : Rep.{u} k G) (hQ : Projective Q)
      (e : (Rep.of M.ρ.dual ⊗ M) ≅ (Rep.trivial k G k ⊞ Q)),
      ∃ A P : Rep.{u} k G, Indecomposable A ∧ Projective P ∧ Nonempty (M ≅ A ⊞ P) := by
  sorry

end OMA.S_mo_272476
