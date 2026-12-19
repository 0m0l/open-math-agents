import Mathlib

/-!
# Exit path categories of regular CW complexes

Source: https://mathoverflow.net/questions/437679 (Markus Zetto, 2 January 2023)
Credit: @sobrien032

Given a finite, regular CW complex $X$ (by regular, I mean that the gluing maps $D^n \to X$ from the closed unit ball to $X$ are homeomorphisms onto their image), denote by $S$ the finite partially ordered set of its cells, where the ordering is given by inclusions. I have been wondering about the claim that the $\infty$-category of exit-paths $\operatorname{Sing}^S (X)$ is equivalent to (the nerve of) $S$, but I couldn't find a reference for this - is it true?

`main` states the affirmative answer as an equivalence of quasicategories.

* `X` is a Hausdorff space with Mathlib's CW structure on the whole space and its
  finite CW hypothesis. All cell dimensions are allowed, including dimension zero,
  and the finite complex can be empty. Mathlib uses the maximum norm on
  `Fin n → ℝ`. Its closed unit ball and interior are radially homeomorphic
  as a pair to the Euclidean closed unit ball and its interior. Regularity is
  injectivity of each characteristic map on that closed ball. Each map is already
  continuous there, and compactness and Hausdorffness make this equivalent to
  being a homeomorphism onto its image.
* A cell is represented in the face poset by its closed carrier, ordered by inclusion,
  and its stratum is the corresponding open cell. The CW axioms ensure distinct
  cells have distinct closed carriers, since each frontier lies in lower-dimensional
  cells and open cells are pairwise disjoint. The nerve is Mathlib's ordinary
  category nerve of this poset.
* An exit simplex is a Mathlib singular simplex together with a chain of cells.
  A point with barycentric coordinates lands in the open cell of the last vertex
  with positive coordinate. The condition is expressed using images of points with
  all coordinates positive under simplex maps. Such an image lies in the relative
  interior of the face spanned by the image vertices. Every point is in the
  relative interior of its support face.
* Equivalence means a simplicial functor with an inverse up to natural equivalence
  in both directions. The natural equivalences are maps out of the product with
  Mathlib's nerve of the walking isomorphism.
* The request for a reference and the discussion of conical stratifications and
  exodromy are background and do not add mathematical claims to `main`.
-/

namespace OMA.S_mo_437679

open Set Metric Topology CategoryTheory CategoryTheory.Limits Simplicial Opposite
open scoped MonoidalCategory

universe u

abbrev CellIndex (X : Type u) [TopologicalSpace X] [CWComplex (Set.univ : Set X)] :=
  Σ n, RelCWComplex.cell (Set.univ : Set X) n

def closedCarrier {X : Type u} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
    (i : CellIndex X) : Set X :=
  CWComplex.closedCell i.1 i.2

abbrev Cell (X : Type u) [TopologicalSpace X] [CWComplex (Set.univ : Set X)] :=
  Set.range (closedCarrier (X := X))

noncomputable def stratum {X : Type u} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
    (s : Cell X) : Set X :=
  CWComplex.openCell s.property.choose.1 s.property.choose.2

def Regular (X : Type u) [TopologicalSpace X] [CWComplex (Set.univ : Set X)] : Prop :=
  ∀ (i : CellIndex X), InjOn (RelCWComplex.map i.1 i.2) (closedBall 0 1)

def ExitCondition {X : Type u} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
    {n : SimplexCategoryᵒᵖ}
    (a : (nerve (Cell X)).obj n) (f : (TopCat.toSSet.obj (TopCat.of X)).obj n) : Prop :=
  ∀ (m : SimplexCategory) (g : m ⟶ n.unop)
    (t : stdSimplex ℝ (Fin (m.len + 1))), (∀ j, 0 < t j) →
      (TopCat.of X).toSSetObjEquiv n f (stdSimplex.map g.toOrderHom t) ∈
        stratum (a.obj (g.toOrderHom (Fin.last m.len)))

noncomputable def exitSet (X : Type u) [TopologicalSpace X] [CWComplex (Set.univ : Set X)] :
    SSet.{u} where
  obj n := {a : (nerve (Cell X)).obj n × (TopCat.toSSet.obj (TopCat.of X)).obj n //
    ExitCondition a.1 a.2}
  map {n n'} g := ↾fun a => ⟨⟨(nerve (Cell X)).map g a.1.1,
    (TopCat.toSSet.obj (TopCat.of X)).map g a.1.2⟩, by
      intro m h t ht
      change (TopCat.of X).toSSetObjEquiv n a.1.2
        (stdSimplex.map g.unop.toOrderHom (stdSimplex.map h.toOrderHom t)) ∈
        stratum (a.1.1.obj (g.unop.toOrderHom (h.toOrderHom (Fin.last m.len))))
      rw [stdSimplex.map_comp_apply]
      exact a.2 m (h ≫ g.unop) t ht⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change ((nerve (Cell X)).map (𝟙 n) a.1.1,
      (TopCat.toSSet.obj (TopCat.of X)).map (𝟙 n) a.1.2) = a.1
    rw [(nerve (Cell X)).map_id, (TopCat.toSSet.obj (TopCat.of X)).map_id]
    rfl
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change ((nerve (Cell X)).map (g ≫ h) a.1.1,
      (TopCat.toSSet.obj (TopCat.of X)).map (g ≫ h) a.1.2) = _
    simp only [Functor.map_comp, ConcreteCategory.comp_apply]
    rfl

noncomputable def exitProjection (X : Type u) [TopologicalSpace X]
    [CWComplex (Set.univ : Set X)] : exitSet X ⟶ nerve (Cell X) where
  app _ := ↾fun a => a.1.1
  naturality _ _ _ := rfl

def endpoint (X : SSet.{u}) (i : SSet.coherentIso.{u} _⦋0⦌) :
    X ⟶ X ⊗ SSet.coherentIso.{u} where
  app n := ↾fun x => (x, (SSet.unitHomEquiv _).symm i |>.app n PUnit.unit)
  naturality n m f := by
    ext x
    apply Prod.ext rfl
    exact NatTrans.naturality_apply ((SSet.unitHomEquiv _).symm i) f PUnit.unit

def CategoricalEquivalence {A B : SSet.{u}} (p : A ⟶ B) : Prop :=
  A.Quasicategory ∧ B.Quasicategory ∧
    ∃ (q : B ⟶ A) (H : A ⊗ SSet.coherentIso.{u} ⟶ A) (K : B ⊗ SSet.coherentIso.{u} ⟶ B),
      endpoint A SSet.coherentIso.x₀ ≫ H = p ≫ q ∧
      endpoint A SSet.coherentIso.x₁ ≫ H = 𝟙 A ∧
      endpoint B SSet.coherentIso.x₀ ≫ K = q ≫ p ∧
      endpoint B SSet.coherentIso.x₁ ≫ K = 𝟙 B

/-- The exit-path quasicategory of a finite regular CW complex is equivalent to its face-poset nerve. -/
theorem main : ∀ (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)],
    Regular X → ∃ p : exitSet X ⟶ nerve (Cell X), CategoricalEquivalence p := by
  sorry

end OMA.S_mo_437679
