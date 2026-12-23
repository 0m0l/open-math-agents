import Mathlib

/-!
# MathOverflow 344571: Is Tannaka theory easy?

Source: https://mathoverflow.net/questions/344571
Credit: @YevhenDiachenko0

The post states a theorem and asks whether its proof misses something: for a ring `k` and a
`k`-linear, faithful, strong monoidal functor `F : 𝒜 → mod(k)` (finitely generated projective
`k`-modules) on a `k`-linear rigid monoidal category `𝒜`, there is a bialgebra `B` over `k` (not
necessarily finitely generated) such that `𝒜` is monoidally equivalent to the category `Mod(B)` of
`B`-modules (the post writes `mod` for finitely generated projective and `Mod` for all modules).
We state this theorem with `k` commutative. `mod(k)` is encoded as `ModuleCat k` with every `F X`
finite and projective; `k`-linear monoidal means `Linear k` with `MonoidalLinear k`.
Mathlib has no monoidal structure on modules over a bialgebra, so the conclusion only asks for SOME
monoidal structure on `ModuleCat B` together with a monoidal equivalence `𝒜 ≌ ModuleCat B`; this is
weaker than (implied by) the post's conclusion.
Universes: `k` and `B` live in `Type`, `𝒜 : Type 1` has `Type`-valued hom-sets.
-/

namespace OMA.S_mo_344571

open CategoryTheory MonoidalCategory

theorem main : ∀ (k : Type) [CommRing k] (𝒜 : Type 1) [Category.{0} 𝒜] [Preadditive 𝒜]
    [Linear k 𝒜] [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜] [MonoidalLinear k 𝒜]
    [RigidCategory 𝒜] (F : 𝒜 ⥤ ModuleCat.{0} k) [F.Faithful] [F.Linear k] [F.Monoidal],
    (∀ X : 𝒜, Module.Finite k (F.obj X) ∧ Module.Projective k (F.obj X)) →
    ∃ (B : Type) (_ : Ring B) (_ : Bialgebra k B) (_ : MonoidalCategory (ModuleCat.{0} B))
      (e : 𝒜 ≌ ModuleCat.{0} B), Nonempty e.functor.Monoidal := by
  sorry

end OMA.S_mo_344571
