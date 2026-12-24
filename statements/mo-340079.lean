import Mathlib

/-!
# Subcanonicity and nontriviality of the Zariski topology on relative schemes `Sch/S`

Source: https://mathoverflow.net/questions/340079
Claim source: question body: for any base scheme `S`, the category `Sch/S` equipped with the
Zariski Grothendieck topology has the property that every representable functor
`h_X : (Sch/S)ᵒᵖ → Set` is a sheaf (subcanonicity); moreover, the Zariski topology on
`Sch/S` is strictly finer than the trivial topology and strictly coarser than the indiscrete
topology (for instance over `S = Spec ℤ`), while the indiscrete topology is not subcanonical.

Conventions mapped to Mathlib:
- `Sch/S` is `CategoryTheory.Over S` for `S : Scheme.{u}`.
- The Zariski Grothendieck topology on `Over S` is `Scheme.zariskiTopology.over S`.
- The functor of points `h_X` of `X : Over S` is `CategoryTheory.yoneda.obj X`.
- Subcanonicity is `GrothendieckTopology.Subcanonical`; any coarser topology `J` is also
  subcanonical, and `h_X` is a `J`-sheaf.
- For `S = Spec (.of ℤ)`, `⊥ < Scheme.zariskiTopology.over S`,
  `Scheme.zariskiTopology.over S < ⊤`, and `¬ (⊤ : GrothendieckTopology (Over S)).Subcanonical`.

Credit: @yhay81

Note: The broader question asking about algebraic spaces and other topologies (fpqc, fppf,
étale) on `Sch/S` is not formalized here; only the Zariski subcanonicity statement and its
comparison with the trivial and indiscrete topologies are stated.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_340079

universe u

theorem main :
    (∀ (S : Scheme.{u}),
      (Scheme.zariskiTopology.over S).Subcanonical ∧
      (∀ (X : Over S),
        Presieve.IsSheaf (Scheme.zariskiTopology.over S) (yoneda.obj X)) ∧
      (∀ (J : GrothendieckTopology (Over S)),
        J ≤ Scheme.zariskiTopology.over S →
        J.Subcanonical ∧ ∀ (X : Over S), Presieve.IsSheaf J (yoneda.obj X))) ∧
    (let S : Scheme.{0} := Spec (CommRingCat.of ℤ)
     ⊥ < Scheme.zariskiTopology.over S ∧
     Scheme.zariskiTopology.over S < ⊤ ∧
     ¬ (⊤ : GrothendieckTopology (Over S)).Subcanonical) := by
  sorry

end OMA.S_mo_340079
