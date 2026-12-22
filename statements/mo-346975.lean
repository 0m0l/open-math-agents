import Mathlib.Topology.Category.TopCat.GrothendieckTopology
import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# A sheaf model of the covering axiom

Source: https://mathoverflow.net/questions/346975 (wlad)
Credit: @samuelkahessay

We ask for a model of intuitionistic higher-order logic given by a
Grothendieck topos of sheaves. Subcanonicity embeds all topological spaces
by Yoneda. A predicate φ on A and B is a subobject of their product,
written as two jointly monic projections p and q. Internal truth of
∀ x : A, ∃ y : B, φ(x,y) says exactly that p is an epimorphism.

At every point of A we ask for an open embedding containing the point,
a continuous map to B, and a factorization of its graph through the
predicate. These open neighborhoods cover A. The motivation about weak
countability is separate from the stated covering axiom.
-/

namespace OMA.S_mo_346975

open CategoryTheory

def CoveringAxiom (J : GrothendieckTopology TopCat.{0}) [J.Subcanonical] : Prop :=
  let y := J.uliftYoneda.{1}
  ∀ (A B : TopCat.{0}) (R : Sheaf J (Type 1)) (p : R ⟶ y.obj A) (q : R ⟶ y.obj B),
    (∀ (T : Sheaf J (Type 1)) (u v : T ⟶ R), u ≫ p = v ≫ p → u ≫ q = v ≫ q → u = v) →
    Epi p → ∀ x : A, ∃ (U : TopCat.{0}) (i : U ⟶ A) (f : U ⟶ B) (s : y.obj U ⟶ R),
      Topology.IsOpenEmbedding i ∧ x ∈ Set.range i ∧ s ≫ p = y.map i ∧ s ≫ q = y.map f

theorem main :
    ∃ (J : GrothendieckTopology TopCat.{0}) (_ : J.Subcanonical), CoveringAxiom J := by
  sorry

end OMA.S_mo_346975
