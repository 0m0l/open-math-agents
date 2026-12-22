import Mathlib

/-!
# Can homotopy limits of simplicial sheaves be calculated (correctly) using sheaves of Kan complexes?

Source: https://mathoverflow.net/questions/406365 (rvk, 16 October 2021)
Credit: @sobrien032

Question: Is the induced map $\widetilde X \to \widetilde Y$ a local weak equivalence?

To put it a bit informally: can homotopy limits be calculated correctly using Kan/locally fibrant models instead of injective/globally fibrant models?

`main` states the affirmative answer for an arbitrary small diagram on a Grothendieck site.

A site is a category `C` with a Grothendieck topology `J`, in a common arbitrary universe
for the site, index category and sets of simplices. A simplicial sheaf is a presheaf valued
in Mathlib's `SSet` whose evaluation at each simplex degree is a sheaf of sets.
A sheaf of Kan complexes has a Mathlib `SSet.KanComplex` of sections on every object of
the site. The natural transformation of diagrams is a local weak equivalence at every
index object. The test is valid on sites with or without enough points.

`sectionwiseHolim` uses the Bousfield–Kan equalizer model from the question. For a
covariant diagram `D` of simplicial sets, a degree `d` simplex consists of maps
`Δ[d] × N(I/i) ⟶ D(i)` natural in `i`, where `I/i` is the category of arrows
into `i` and acts by postcomposition. Naturality is the equalizer condition.
The simplex operators act by precomposition and a map of diagrams acts by
postcomposition. In each degree the construction uses products and equalizers
of the section sheaves, which are sheaves. The Bousfield–Kan model on a diagram
of Kan complexes is Kan.

`LocalWeakEquivalence` uses the local relative homotopy lifting criterion of
Dugger and Isaksen (Weak equivalences of simplicial presheaves). On the
sectionwise Kan objects in this statement it characterizes the usual local
weak equivalence. For each boundary inclusion, including the empty boundary
in degree zero, a square must admit a lift after restriction along a covering
sieve. The image of the lift may differ from the target simplex by a simplicial
homotopy that is constant on the boundary. With enough points the resulting
notion agrees with weak equivalence on all stalks.

The diagram is arbitrary small as in the displayed question, including empty,
finite and infinite shapes. The finite-diagram suggestion concerns an optional
restriction. The notes on stacks, globally fibrant objects, sectionwise
equivalences and factorization give context and possible approaches.
-/

namespace OMA.S_mo_406365

open CategoryTheory Opposite Simplicial MonoidalCategory
open CategoryTheory.Functor (whiskeringRight)

universe u

variable {C I : Type u} [SmallCategory C] [SmallCategory I]

/-- An ordinary sheaf in each simplicial degree. -/
def DegreewiseSheaf (J : GrothendieckTopology C) (X : Cᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ d : SimplexCategoryᵒᵖ, Presheaf.IsSheaf J (X ⋙ (evaluation _ _).obj d)

/-- The Bousfield–Kan weight whose value at `i` is the nerve of the category over `i`. -/
def overNerves (I : Type u) [SmallCategory I] : I ⥤ SSet.{u} :=
  Over.mapFunctor I ⋙ nerveFunctor

/-- The standard-simplex parameter for the Bousfield–Kan equalizer. -/
noncomputable def bkWeight (I : Type u) [SmallCategory I] :
    SimplexCategory ⥤ (I ⥤ SSet.{u}) :=
  (show SimplexCategory ⥤ SSet.{u} from SSet.stdSimplex) ⋙ Functor.const I ⋙
    tensorRight (overNerves I)

/-- In degree `d`, the sectionwise homotopy limit is the type of natural
families of maps from the product of the standard simplex and the overcategory nerve. -/
noncomputable def bk : (I ⥤ SSet.{u}) ⥤ SSet.{u} where
  obj D :=
    { obj := fun d => (bkWeight I).obj d.unop ⟶ D
      map := fun f => ↾fun a => (bkWeight I).map f.unop ≫ a
      map_id := by intro d; ext a; simp
      map_comp := by intro d e k f g; ext a; simp }
  map t :=
    { app := fun _ => ↾fun a => a ≫ t
      naturality := by intro d e f; ext a; simp }
  map_id := by intro D; ext d a; simp
  map_comp := by intro D E F t s; ext d a; simp

/-- The sectionwise Bousfield–Kan construction on presheaf-valued diagrams. -/
noncomputable def sectionwiseHolim :
    (I ⥤ Cᵒᵖ ⥤ SSet.{u}) ⥤ (Cᵒᵖ ⥤ SSet.{u}) :=
  flipFunctor _ _ _ ⋙ (whiskeringRight _ _ _).obj bk

/-- Local relative homotopy lifting against simplex boundaries, the criterion
for a local weak equivalence of sectionwise Kan simplicial presheaves. -/
def LocalWeakEquivalence (J : GrothendieckTopology C)
    {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (U : C) (n : ℕ)
    (a : (SSet.boundary n : SSet.{u}) ⟶ X.obj (op U))
    (b : (Δ[n] : SSet.{u}) ⟶ Y.obj (op U)),
    a ≫ f.app (op U) = (SSet.boundary n).ι ≫ b →
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
      ∃ (c : (Δ[n] : SSet.{u}) ⟶ X.obj (op V))
        (H : ((Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ Y.obj (op V)),
        (SSet.boundary n).ι ≫ c = a ≫ X.map g.op ∧
        SSet.ι₀ ≫ H = c ≫ f.app (op V) ∧
        SSet.ι₁ ≫ H = b ≫ Y.map g.op ∧
        ((SSet.boundary n).ι ▷ (Δ[1] : SSet.{u})) ≫ H =
          CartesianMonoidalCategory.fst _ _ ≫ a ≫ X.map g.op ≫ f.app (op V)

/-- The affirmative answer to the original question. -/
theorem main :
    ∀ (C : Type u) [SmallCategory C] (J : GrothendieckTopology C)
      (I : Type u) [SmallCategory I] (X Y : I ⥤ Cᵒᵖ ⥤ SSet.{u}) (f : X ⟶ Y),
      (∀ i, DegreewiseSheaf J (X.obj i)) →
      (∀ i, DegreewiseSheaf J (Y.obj i)) →
      (∀ i U, SSet.KanComplex ((X.obj i).obj U)) →
      (∀ i U, SSet.KanComplex ((Y.obj i).obj U)) →
      (∀ i, LocalWeakEquivalence J (f.app i)) →
      LocalWeakEquivalence J (sectionwiseHolim.map f) := by
  sorry

end OMA.S_mo_406365
