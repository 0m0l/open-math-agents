import Mathlib

/-!
# Homotopy classes of group homomorphisms between Eilenberg-MacLane spaces

Source: https://mathoverflow.net/questions/349590
Question body (whether homotopy classes of group homomorphisms `K(G, n) -> K(H, n)` for the
McCord linearization model `G[S^n] = B(G, S^n)` are in canonical bijection with `Hom_Ab(G, H)`)
and comments [1] and [2] (Dmitri Pavlov: via the Dold-Kan equivalence between simplicial
abelian groups and non-negatively graded chain complexes, `G[S^n]` corresponds to the stalk
complex `G[n]`, so the derived mapping set computes as `Hom_{D(Ab)}(G[n], H[n]) ~= Hom_Ab(G, H)`).

Conventions mapped to Mathlib:
- Abelian groups are objects of `AddCommGrpCat.{0}`.
- Under the Dold-Kan correspondence `AlgebraicTopology.DoldKan.equivalence`, the simplicial
  Eilenberg-MacLane abelian group `K(G, n)` is `Gamma.obj ((single n).obj G)`.
- We state:
  (1) Full faithfulness at the level of simplicial abelian groups and chain complexes:
      both `Gamma.obj ((single n).obj G) -> Gamma.obj ((single n).obj H)` and
      `(single n).obj G -> (single n).obj H` are in canonical bijection with `G -> H`
      (and are subsingletons when `m != n`).
  (2) Homotopy category of chain complexes: `Hom_{K(Ab)}(G[n], H[n])` is in canonical
      bijection with `G -> H`, because every chain homotopy between maps `G[n] -> H[n]`
      induces the same degree-`n` morphism.
  (3) Derived category (Dmitri Pavlov, comments [1]-[2]): for every `n : Z`,
      `Hom_{D(Ab)}((singleFunctor n).obj G, (singleFunctor n).obj H)` is in canonical
      bijection with `G -> H`, and `Ext^0(G, H) ~= (G -> H)`.
  (4) McCord `G`-linearization `B(G, X) = (X ->₀ G) / <single x0 g>`: its group homomorphisms
      into any abelian group `A` correspond bijectively to functions `phi : X -> (G ->+ A)`
      satisfying `phi x0 = 0`; in particular for `S^0 = Bool` with basepoint `false`,
      `Hom_Ab(B(G, Bool), B(H, Bool)) ~= (G ->+ H)`.

Not formalized: the Quillen equivalence between topological abelian groups and simplicial
abelian groups (geometric realization / singular complex), nor the weak equivalence of the
topological McCord space `B(G, S^n)` with `|Gamma(G[n])|`.

Credit: @yhay81
-/

namespace OMA.S_mo_349590

open CategoryTheory AlgebraicTopology

theorem main :
    (∀ (n : ℕ) (G H : AddCommGrpCat.{0}),
      Nonempty
        (((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj G ⟶
          (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj H) ≃
         (G ⟶ H)) ∧
      Nonempty
        (((CategoryTheory.Abelian.DoldKan.Γ.obj
            ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj G)) ⟶
          (CategoryTheory.Abelian.DoldKan.Γ.obj
            ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj H))) ≃
         (G ⟶ H)) ∧
      Nonempty
        (((HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.down ℕ)).obj
            ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj G) ⟶
          (HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.down ℕ)).obj
            ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj H)) ≃
         (G ⟶ H)) ∧
      ∀ (m : ℕ), m ≠ n →
        Subsingleton
          ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj G ⟶
           (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) m).obj H) ∧
        Subsingleton
          ((CategoryTheory.Abelian.DoldKan.Γ.obj
              ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj G)) ⟶
           (CategoryTheory.Abelian.DoldKan.Γ.obj
              ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) m).obj H)))) ∧
    (∀ [HasDerivedCategory.{1} AddCommGrpCat.{0}] [HasExt.{1} AddCommGrpCat.{0}] (n : ℤ) (G H : AddCommGrpCat.{0}),
      Nonempty
        (((DerivedCategory.singleFunctor AddCommGrpCat.{0} n).obj G ⟶
          (DerivedCategory.singleFunctor AddCommGrpCat.{0} n).obj H) ≃
         (G ⟶ H)) ∧
      Nonempty (Abelian.Ext G H 0 ≃ (G ⟶ H))) ∧
    (∀ (X : Type) (x0 : X) (G H A : Type) [AddCommGroup G] [AddCommGroup H] [AddCommGroup A],
      let K : AddSubgroup (X →₀ G) :=
        AddSubgroup.closure {v : X →₀ G | ∃ g : G, v = Finsupp.single x0 g}
      Nonempty (((X →₀ G) ⧸ K →+ A) ≃ {φ : X → (G →+ A) // φ x0 = 0}) ∧
      let K0G : AddSubgroup (Bool →₀ G) :=
        AddSubgroup.closure {v : Bool →₀ G | ∃ g : G, v = Finsupp.single false g}
      let K0H : AddSubgroup (Bool →₀ H) :=
        AddSubgroup.closure {v : Bool →₀ H | ∃ h : H, v = Finsupp.single false h}
      Nonempty ((((Bool →₀ G) ⧸ K0G) →+ ((Bool →₀ H) ⧸ K0H)) ≃ (G →+ H))) := by sorry

end OMA.S_mo_349590
