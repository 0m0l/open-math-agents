import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Why a component-trivial étale presentation yields a scheme (MO 365581, question 1)

Use the quotient sheaf F, restricted to the big Zariski site. Present
the atlas on affine charts U i. We record its usual properties explicitly:

* restricting the atlas to any open in an affine chart is representable étale;
  a covering refinement still covers on points after every scheme base change;
* K i is the image in the product of point spaces of the off-diagonal part of
  the internal relation over this chart. It is compact by quasi-compactness of
  the relation over the affine square and openness of the diagonal section.
  Distinct related test maps meet this off-diagonal somewhere, since the
  diagonal is open. This includes test schemes with nilpotents;
* component triviality says that the two projections of each off-diagonal
  point lie in different components, hence can be separated by a clopen on
  the affine chart (components of an affine spectrum are quasi-components).

The standard étale monomorphism theorem is a background hypothesis on
arbitrary schemes. No local representability by open subfunctors, openness
of components, gluing object, or Zariski local lifting is assumed.
-/

open CategoryTheory AlgebraicGeometry
namespace OMA.S_mo_365581

abbrev chart {F : Sheaf Scheme.zariskiTopology.{0} (Type 0)}
    {U : Scheme.{0}} (f : yoneda.obj U ⟶ F.obj) (V : U.Opens) :
    yoneda.obj V.toScheme ⟶ F.obj :=
  yoneda.map V.ι ≫ f

theorem main : ∀ (F : Sheaf Scheme.zariskiTopology.{0} (Type 0))
    (I : Type) (U : I → Scheme.{0}) (f : ∀ i, yoneda.obj (U i) ⟶ F.obj)
    (K : ∀ i, Set (U i × U i)),
    (∀ {A B : Scheme.{0}} (u : A ⟶ B), Etale u → Mono u → IsOpenImmersion u) →
    (∀ i (V : (U i).Opens), (show MorphismProperty Scheme from @Etale).presheaf
      (chart (F := F) (f i) V)) →
    (∀ (V : ∀ i, U i → (U i).Opens), (∀ i x, x ∈ V i x) →
      ∀ (T : Scheme.{0}) (g : yoneda.obj T ⟶ F.obj) (t : T),
      ∃ (i : I) (x : U i) (S : Scheme.{0}) (a : S ⟶ (V i x).toScheme)
          (b : S ⟶ T) (s : S),
        b s = t ∧ yoneda.map a ≫ chart (F := F) (f i) (V i x) = yoneda.map b ≫ g) →
    (∀ i, IsCompact (K i)) →
    (∀ i (T : Scheme.{0}) (a b : T ⟶ U i),
      (f i).app (Opposite.op T) a = (f i).app (Opposite.op T) b →
      a ≠ b → ∃ t : T, (a t, b t) ∈ K i) →
    (∀ i z, z ∈ K i → ∃ A : Set (U i), IsClopen A ∧ z.1 ∈ A ∧ z.2 ∉ A) →
    F.obj.IsRepresentable := by
  sorry

end OMA.S_mo_365581
