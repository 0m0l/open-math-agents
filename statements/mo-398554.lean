import Mathlib

/-!
# MathOverflow 398554: are principal bundles with finite structure group Zariski locally trivial?

Source: https://mathoverflow.net/questions/398554
Credit: @mjkang-estrella

The question uses this definition: for a group `G`, a principal `G`-bundle over a scheme `X` is a
faithfully flat morphism `P → X` with a `G`-action on `P` over `X` that is free and transitive,
such that there is an étale covering of `X` over each member of which the pullback of `P` is
isomorphic to the trivial `G`-bundle. It then asks, for a finite group `G`, first whether there is
a classification of such bundles (an open-ended request, not formalized here), and then the
precise question formalized here: are such principal bundles Zariski locally trivial?

Encoding.
* Schemes are Mathlib schemes in the lowest universe; `G` is an abstract finite group, acting
  through the constant group scheme, whose total space over `X` is the coproduct of copies of `X`
  indexed by `G`. The action is a right action `act : G → (P ⟶ P)` by morphisms over `X`
  (`act (g * h) = act g ≫ act h`, the diagrammatic composition, first `g` then `h`).
* Faithfully flat: `π` is flat and surjective.
* Free and transitive: the morphism from `P × G` (the coproduct of copies of `P` indexed by `G`) to
  `P ×_X P`, equal to `(id, act g)` on the copy indexed by `g`, is an isomorphism.
* Trivial over `u : U ⟶ X`: an isomorphism `e` from the pullback `P ×_X U` to the trivial bundle
  `U × G` over `U` (it commutes with the maps to `U`) which is `G`-equivariant, where `G` acts on
  `P ×_X U` through `P` and on `U × G` by right multiplication on the index.
* Étale (resp. Zariski) locally trivial: there is a family of étale morphisms (resp. open
  immersions) `U i ⟶ X` whose images cover `X`, over each of which `P` is trivial.

Status on MathOverflow: already answered in the comments, not in a posted answer. Daniel Loughran
commented that such bundles are not Zariski locally trivial in general, since finite étale covers
are not, and gave the squaring map on the multiplicative group as a counterexample. The answer is
no, and `main` is disproved with a different counterexample of the same kind: complex
conjugation makes `Spec ℂ → Spec ℝ` a principal bundle for the group of order two (it becomes
trivial after the étale base change to `Spec ℂ`), but it is not Zariski locally trivial, since
`Spec ℂ` has one point while a trivial bundle with two sheets over a nonempty open has at least two.
-/

namespace OMA.S_mo_398554

open CategoryTheory Limits AlgebraicGeometry

/-- `P` is trivial over `u : U ⟶ X`: the pullback of `P` along `u` is isomorphic, over `U` and
`G`-equivariantly, to the trivial bundle `U × G` (the coproduct of copies of `U` indexed by `G`, on
which `g` acts by sending the copy indexed by `h` to the copy indexed by `h * g`). -/
def TrivialOver {G : Type} [Group G] {X P : Scheme.{0}} (π : P ⟶ X) (act : G → (P ⟶ P))
    (act_comp : ∀ g : G, act g ≫ π = π) {U : Scheme.{0}} (u : U ⟶ X) : Prop :=
  ∃ e : pullback π u ≅ ∐ fun _ : G => U,
    e.hom ≫ Sigma.desc (fun _ : G => 𝟙 U) = pullback.snd π u ∧
    ∀ g : G, pullback.map π u π u (act g) (𝟙 U) (𝟙 X) (by rw [act_comp g, Category.comp_id])
        (by rw [Category.id_comp, Category.comp_id]) ≫ e.hom =
      e.hom ≫ Sigma.desc (fun h : G => Sigma.ι (fun _ : G => U) (h * g))

/-- A principal `G`-bundle over the scheme `X`, as defined in the question. -/
structure PrincipalBundle (G : Type) [Group G] (X : Scheme.{0}) where
  /-- The total space. -/
  P : Scheme.{0}
  /-- The projection. -/
  π : P ⟶ X
  flat : Flat π
  surjective : Surjective π
  /-- The right action of `G` on `P` by morphisms over `X`. -/
  act : G → (P ⟶ P)
  act_one : act 1 = 𝟙 P
  act_mul : ∀ g h : G, act (g * h) = act g ≫ act h
  act_comp : ∀ g : G, act g ≫ π = π
  /-- Free and transitive: `P × G ⟶ P ×_X P`, `(p, g) ↦ (p, p g)`, is an isomorphism. -/
  free_transitive : IsIso (Sigma.desc fun g : G =>
    pullback.lift (𝟙 P) (act g) (by rw [Category.id_comp, act_comp g]) :
      (∐ fun _ : G => P) ⟶ pullback π π)
  /-- Locally trivial for the étale topology. -/
  etale_locally_trivial : ∃ (ι : Type) (U : ι → Scheme.{0}) (u : ∀ i, U i ⟶ X),
    (∀ i, Etale (u i)) ∧ (∀ x : X, ∃ i, x ∈ Set.range (u i)) ∧
      ∀ i, TrivialOver π act act_comp (u i)

/-- Locally trivial for the Zariski topology. -/
def ZariskiLocallyTrivial {G : Type} [Group G] {X : Scheme.{0}} (B : PrincipalBundle G X) : Prop :=
  ∃ (ι : Type) (U : ι → Scheme.{0}) (u : ∀ i, U i ⟶ X),
    (∀ i, IsOpenImmersion (u i)) ∧ (∀ x : X, ∃ i, x ∈ Set.range (u i)) ∧
      ∀ i, TrivialOver B.π B.act B.act_comp (u i)

theorem main : ∀ (G : Type) [Group G] [Finite G] (X : Scheme.{0}) (B : PrincipalBundle G X),
    ZariskiLocallyTrivial B := by
  sorry

end OMA.S_mo_398554
