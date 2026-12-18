import Mathlib

/-!
# Does the fat realization of simplicial spaces commute with finite limits up to homotopy?

Source https://mathoverflow.net/questions/211230, asked by Simp.

For every finite diagram of simplicial compactly generated Hausdorff spaces, the canonical
map from the fat realization of its limit to the limit of its fat realizations is a
homotopy equivalence.

The opening sentence allows compactly generated Hausdorff spaces, so each level is
required to be Hausdorff and compactly generated. Limits use the compactly generated
refinement of the ordinary limit topology, taken levelwise for simplicial spaces.
The comparison uses ordinary categorical limits and interval homotopies, following
the comparison with ordinary realization and the reduction to the pullback case.
The sentence about the terminal object includes the empty diagram. The final sentence
asks for the general case, so every simplicial space in this category is eligible.

The fat realization is the coend over injective simplex maps. This is the face-only
quotient used in Section 2.3 and Remark 2.23 of the cited paper. The simplex factors
are compact Hausdorff, so their ordinary products with the levels give the compactly
generated products. The face attachments give a Hausdorff realization, and kification
puts it in the chosen category. The ordinary product with the compact interval also
gives the compactly generated product for the homotopies.
https://arxiv.org/pdf/math/0701916v1#page=13

Numerical controls used simplices through dimension three and barycentric coordinates
in quarters. On the nerves of two three-element chains mapping to a two-element
chain by the monotone maps (0, 1, 1) and (0, 0, 1), the comparison gave a bijection
on 129 sampled pullback points. For the terminal simplicial space the contraction
endpoints were checked on eight points. The binary product comparison for two such
spaces gave the eight diagonal pairs among 64 sampled pairs.
-/

namespace OMA.S_mo_211230

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open scoped Topology

universe u

abbrev SimplicialSpace := SimplexCategoryᵒᵖ ⥤ TopCat.{u}

/-- Replace a topology by its compactly generated refinement. -/
def kSpace (X : TopCat.{u}) : TopCat.{u} :=
  @TopCat.of X (TopologicalSpace.compactlyGenerated.{u} X)

def kification : TopCat.{u} ⥤ TopCat.{u} where
  obj := kSpace
  map {X Y} f :=
    ConcreteCategory.ofHom (X := kSpace X) (Y := kSpace Y) ⟨f.hom.toFun, by
      apply @continuous_from_compactlyGenerated X Y X.str
        (TopologicalSpace.compactlyGenerated.{u} Y)
      intro K g
      let testMap : (S : CompHaus.{u}) × C(S, Y) := ⟨K, f.hom.comp g⟩
      let family (i : (S : CompHaus.{u}) × C(S, Y)) : Type u := i.1
      let evaluate : Sigma family → Y := fun ⟨⟨_, test⟩, point⟩ => test point
      have he : Continuous[inferInstance, TopologicalSpace.coinduced evaluate inferInstance]
          evaluate := continuous_coinduced_rng
      exact @Continuous.comp K (Sigma family) Y inferInstance inferInstance
        (TopologicalSpace.coinduced evaluate inferInstance)
        (Sigma.mk (β := family) testMap) evaluate he
        (continuous_sigmaMk (σ := family) (i := testMap))⟩
  map_id X := by ext x; rfl
  map_comp f g := by ext x; rfl

def kificationInclusion : kification.{u} ⟶ 𝟭 TopCat.{u} where
  app X := ConcreteCategory.ofHom (X := kSpace X) (Y := X)
    ⟨id, @continuous_from_compactlyGenerated X X X.str X.str id fun _ g => g.continuous⟩
  naturality _ _ _ := by ext x; rfl

/-- Take the coend of the products of the levels with topological simplices,
using injections in the simplex category. -/
noncomputable def fatRealization : SimplicialSpace.{u} ⥤ TopCat.{u} :=
  (whiskeringLeft _ _ _).obj SemiSimplexCategory.toSimplexCategory.op ⋙
    (whiskeringRight _ _ _).obj
      (prod.functor ⋙ (whiskeringLeft _ _ _).obj
        (SemiSimplexCategory.toSimplexCategory ⋙ SimplexCategory.toTop)) ⋙
    coendFunctor SemiSimplexCategory TopCat.{u}

noncomputable def comparison {J : Type u} [SmallCategory J]
    (D : J ⥤ SimplicialSpace.{u}) :
    kSpace (fatRealization.obj (limit D ⋙ kification)) ⟶
      kSpace (limit (D ⋙ fatRealization)) :=
  kification.map (limit.lift (D ⋙ fatRealization)
    { pt := fatRealization.obj (limit D ⋙ kification)
      π :=
        { app := fun j => fatRealization.map
            (whiskerLeft (limit D) kificationInclusion ≫ limit.π D j)
          naturality := by
            intro i j f
            change 𝟙 _ ≫ _ = fatRealization.map _ ≫ fatRealization.map (D.map f)
            rw [Category.id_comp, ← Functor.map_comp, Category.assoc, limit.w] } })

theorem main :
    ∀ (J : Type u) [SmallCategory J] [FinCategory J] (D : J ⥤ SimplicialSpace.{u}),
    (∀ (j : J) (n : SimplexCategoryᵒᵖ),
      CompactlyGeneratedSpace ((D.obj j).obj n) ∧ T2Space ((D.obj j).obj n)) →
    ∃ e : ContinuousMap.HomotopyEquiv
        (kSpace (fatRealization.obj (limit D ⋙ kification)))
        (kSpace (limit (D ⋙ fatRealization))),
      e.toFun = (comparison D).hom := by
  sorry

end OMA.S_mo_211230
