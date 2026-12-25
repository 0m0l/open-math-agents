import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# MathOverflow 393849: Nonabelian variants of the Breen-Deligne resolution

Source: https://mathoverflow.net/questions/393849

Asked by Tyler Lawson: does there exist a functorial resolution of a group `G`
by a simplicial group that is levelwise a finite coproduct of groups of the form
`Free_{Grp}(G^n)`?

We formalize a functorial augmented simplicial group as a functor
`R : GrpCat.{u} ⥤ SimplicialObject GrpCat.{u}` equipped with a natural
augmentation `ε : R ⟶ SimplicialObject.const GrpCat.{u}` to the constant
simplicial group functor. The levelwise condition requires that for every
simplicial degree `q : ℕ`, the `q`-th level endofunctor `G ↦ (R.obj G) _⦋q⦌`
is a finite coproduct of functors `G ↦ FreeGroup (Fin n → G)` via natural
inclusions forming a colimit cofan in `GrpCat.{u}` for each `G`. The resolution
condition states that for every group `G`, the augmentation `ε.app G` is a weak
homotopy equivalence of simplicial groups (equivalently, by Moore's theorem, the
normalized Moore complex is exact over `G`: `ε₀` is surjective with kernel
`δ₀(ker δ₁)`, giving `π₀(R(G)) ≅ G`, and all higher Moore homotopy groups
`π_{q+1}(R(G), 1) = (⋂_{i=0}^{q+1} ker δ_i) / δ₀(⋂_{i=1}^{q+2} ker δ_i)` are
trivial).
-/

namespace OMA.S_mo_393849

universe u

open CategoryTheory CategoryTheory.Limits Opposite SimplexCategory Simplicial

/-- The endofunctor `G ↦ Free_{Grp}(G^n)` on `GrpCat.{u}`. -/
def freeGroupPowFunctor (n : ℕ) : GrpCat.{u} ⥤ GrpCat.{u} where
  obj G := GrpCat.of (FreeGroup (Fin n → G))
  map f := GrpCat.ofHom (FreeGroup.map (fun t i => f (t i)))
  map_id _ := GrpCat.hom_ext (FreeGroup.ext_hom _ _ (fun _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (FreeGroup.ext_hom _ _ (fun _ => rfl))

/-- An endofunctor `L : GrpCat.{u} ⥤ GrpCat.{u}` is functorially a finite
coproduct of groups of the form `Free_{Grp}(G^n)` if there are finitely many
exponents `d : Fin m → ℕ` and natural transformations
`ι i : freeGroupPowFunctor (d i) ⟶ L` forming a coproduct cofan in `GrpCat.{u}`
for every group `G`. -/
def IsFiniteCoprodOfFreeGroupPowers (L : GrpCat.{u} ⥤ GrpCat.{u}) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ)
    (ι : ∀ i : Fin m, freeGroupPowFunctor.{u} (d i) ⟶ L),
    ∀ G : GrpCat.{u},
      Nonempty (IsColimit (Cofan.mk (L.obj G) (fun i => (ι i).app G)))

/-- An augmentation `ε : X ⟶ const(G)` of a simplicial group `X` over `G` is a
simplicial resolution (weak homotopy equivalence) when its Moore complex is
acyclic over `G`: `ε₀` induces `π₀(X) = X₀ / δ₀(ker δ₁) ≅ G` and all higher
Moore homotopy groups `π_{q+1}(X, 1)` vanish. -/
def IsSimplicialGroupResolution {G : GrpCat.{u}}
    {X : SimplicialObject GrpCat.{u}}
    (ε : X ⟶ (SimplicialObject.const GrpCat.{u}).obj G) : Prop :=
  Function.Surjective (ε.app (op ⦋0⦌)) ∧
  (∀ x : X _⦋0⦌, ε.app (op ⦋0⦌) x = 1 →
    ∃ y : X _⦋1⦌, X.δ 0 y = x ∧ X.δ 1 y = 1) ∧
  (∀ (q : ℕ) (x : X _⦋q + 1⦌),
    (∀ i : Fin (q + 2), X.δ i x = 1) →
    ∃ y : X _⦋q + 2⦌, X.δ 0 y = x ∧ ∀ i : Fin (q + 2), X.δ i.succ y = 1)

/-- There exists a functorial resolution of a group `G` by a simplicial group
that is levelwise a finite coproduct of groups of the form `Free_{Grp}(G^n)`. -/
theorem main :
    ∃ (R : GrpCat.{u} ⥤ SimplicialObject GrpCat.{u})
      (ε : R ⟶ SimplicialObject.const GrpCat.{u}),
      (∀ q : ℕ, IsFiniteCoprodOfFreeGroupPowers.{u}
        (R ⋙ (evaluation SimplexCategoryᵒᵖ GrpCat.{u}).obj (op ⦋q⦌))) ∧
      (∀ G : GrpCat.{u}, IsSimplicialGroupResolution (ε.app G)) := by
  sorry

end OMA.S_mo_393849
