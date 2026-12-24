import Mathlib

/-!
# Restriction of pushforward of 𝒪_X-modules to an open subscheme

Source: https://mathoverflow.net/questions/444034 (comment on the question, score 1).

Formalizes the concrete sheaf-theoretic remark on morphisms of schemes:
for any morphism of schemes `f : X ⟶ S` and any open subscheme `V : S.Opens`, letting
`U := f ⁻¹ᵁ V` and `g := f ∣_ V : U.toScheme ⟶ V.toScheme` be the restriction of `f` to `f⁻¹(V)`,
the restriction of the pushforward functor `f_*` to `V` is naturally isomorphic to the pushforward
along `g` of the restriction to `U`:

  `f_* ⋙ restrictFunctor V.ι ≅ restrictFunctor U.ι ⋙ g_*`

as functors `X.Modules ⥤ V.toScheme.Modules`. In particular, for every `𝒪_X`-module `F`,
`(f_* F)|_V ≅ g_* (F|_{f⁻¹(V)})`.

Notes on conventions:
- Schemes, open subschemes `V.toScheme`, restrictions `f ∣_ V`, and categories of `𝒪_X`-modules
  `X.Modules` with `AlgebraicGeometry.Scheme.Modules.pushforward` and
  `AlgebraicGeometry.Scheme.Modules.restrictFunctor` are Mathlib's native definitions (stated in
  `Scheme.{0}`).
- This formalizes the comment remark on `mo-444034` for `𝒪_X`-modules; it does not formalize
  comonadicity of `f^* ⊣ f_*` on `Qcoh` or full fpqc descent.

Credit: @yhay81
-/

namespace OMA.S_mo_444034

open AlgebraicGeometry CategoryTheory

theorem main :
    ∀ (X S : Scheme.{0}) (f : X ⟶ S) (V : S.Opens),
      Nonempty
        (Scheme.Modules.pushforward f ⋙ Scheme.Modules.restrictFunctor V.ι ≅
          Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι ⋙ Scheme.Modules.pushforward (f ∣_ V)) := by
  sorry

end OMA.S_mo_444034
