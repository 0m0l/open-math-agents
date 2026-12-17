import Mathlib

/-!
# A conservative right adjoint is an equivalence iff the unit is an isomorphism

Source: https://mathoverflow.net/questions/329889 (Are these two notions of unstable localization
suitably equivalent?), the only answer, proof of its Claim 2: `f^*` is conservative and has a
left adjoint `f_!`, so `f^*` is an equivalence if and only if `M → f^* f_! M` is an equivalence
for every `M`.

Credit: @yhay81

Conventions. The answer works with ∞-categories of parameterized `E`-local spectra; only the
formal step quoted above is stated, for ordinary categories (`SmallCategory`). The right adjoint
`f^*` is `G : D ⥤ C`, its left adjoint `f_!` is `F : C ⥤ D` with `adj : F ⊣ G`, conservative means
`G.ReflectsIsomorphisms`, being an equivalence is `G.IsEquivalence`, and `M → f^* f_! M` is the
unit `adj.unit.app M`.

Not stated: the ∞-categorical setting, the identification of parameterized `E`-local spectra
with modules over `L_E Σ^∞_+ ΩX`, and Claim 2's conclusion about `E_*(ΩX) → E_*(ΩY)`.
-/

namespace OMA.S_mo_329889

open CategoryTheory

theorem main :
    ∀ (C D : Type) [SmallCategory C] [SmallCategory D] (F : C ⥤ D) (G : D ⥤ C) (adj : F ⊣ G),
      G.ReflectsIsomorphisms → (G.IsEquivalence ↔ ∀ M : C, IsIso (adj.unit.app M)) := by
  sorry

end OMA.S_mo_329889
