import Mathlib

/-!
# Inner fibrations are Kan fibrations on Map sets

Source: https://mathoverflow.net/questions/333945
Credit: @bufoproover

Let C be a simplicial set and let x and y be vertices of C, not
necessarily distinct. The simplicial set Map_C(x,y) is the fiber of
endpoint evaluation from the internal hom C^(Δ¹) over (x,y).
For each n ≥ 0, its n-simplices are maps Δⁿ × Δ¹ → C whose
restrictions to Δⁿ × {0} and Δⁿ × {1} are constant at x and y,
respectively. The simplicial operators act by precomposition in the
Δⁿ factor.

The source asks whether, for every inner fibration p : C → D of
simplicial sets and every pair of vertices x and y of C, the map
Map_C(x,y) → Map_D(px,py) induced by postcomposition with p is a
Kan fibration. The proposed answer is affirmative, with neither C
nor D assumed to be a quasicategory. Inner fibrations lift against the
horn inclusions Λᵢⁿ → Δⁿ with 0 < i < n. Kan fibrations lift against
all horn inclusions with n ≥ 1 and 0 ≤ i ≤ n. In both cases every
commutative lifting square must admit a diagonal making both triangles
commute, and the diagonal need not be unique.
-/

namespace OMA.S_mo_333945

open CategoryTheory
open scoped MonoidalCategory Simplicial

abbrev Vertex.{u} (X : SSet.{u}) :=
  X.obj (Opposite.op (SimplexCategory.mk 0))

noncomputable def simplexCylinder.{u} : SimplexCategory ⥤ SSet.{u} :=
  SSet.stdSimplex ⋙ MonoidalCategory.tensorRight Δ[1]

noncomputable def cylinderEndpoint.{u} (i : Fin 2) :
    SSet.stdSimplex.{u} ⟶ simplexCylinder.{u} where
  app n :=
    CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj n))
      (SSet.const (Y := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm i))
  naturality := by
    intro n m f
    first
    | exact SSet.hom_ext (fun k => by rfl)
    | apply SSet.hom_ext
      intro k
      apply ConcreteCategory.hom_ext
      intro a
      rfl
    | apply CartesianMonoidalCategory.hom_ext <;>
        simp [simplexCylinder, MonoidalCategory.tensorRight, Category.assoc, SSet.comp_const]

noncomputable def mappingSpace.{u} {C : SSet.{u}} (x y : Vertex C) : SSet.{u} where
  obj n := {a : simplexCylinder.obj n.unop ⟶ C //
    (cylinderEndpoint 0).app n.unop ≫ a = SSet.const x ∧
    (cylinderEndpoint 1).app n.unop ≫ a = SSet.const y}
  map f := ↾fun a => ⟨simplexCylinder.map f.unop ≫ a.val, by
    constructor
    · rw [← Category.assoc, ← (cylinderEndpoint 0).naturality f.unop,
        Category.assoc, a.property.1, SSet.comp_const]
    · rw [← Category.assoc, ← (cylinderEndpoint 1).naturality f.unop,
        Category.assoc, a.property.2, SSet.comp_const]⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change simplexCylinder.map (𝟙 n.unop) ≫ a.val = a.val
    calc
      _ = (𝟙 (simplexCylinder.obj n.unop)) ≫ a.val :=
        congrArg (fun h => h ≫ a.val) (simplexCylinder.map_id n.unop)
      _ = a.val := Category.id_comp _
  map_comp := by
    intro n m k f g
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change simplexCylinder.map (g.unop ≫ f.unop) ≫ a.val =
      simplexCylinder.map g.unop ≫ (simplexCylinder.map f.unop ≫ a.val)
    calc
      _ = (simplexCylinder.map g.unop ≫ simplexCylinder.map f.unop) ≫ a.val :=
        congrArg (fun h => h ≫ a.val) (simplexCylinder.map_comp g.unop f.unop)
      _ = _ := Category.assoc _ _ _

noncomputable def mappingSpaceMap.{u} {C D : SSet.{u}} (p : C ⟶ D) (x y : Vertex C) :
    mappingSpace x y ⟶
      mappingSpace (p.app (Opposite.op (SimplexCategory.mk 0)) x)
        (p.app (Opposite.op (SimplexCategory.mk 0)) y) where
  app n := ↾fun a => ⟨a.val ≫ p, by
    constructor
    · rw [← Category.assoc, a.property.1, SSet.const_comp]
    · rw [← Category.assoc, a.property.2, SSet.const_comp]⟩
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (simplexCylinder.map f.unop ≫ a.val) ≫ p =
      simplexCylinder.map f.unop ≫ (a.val ≫ p)
    exact Category.assoc _ _ _

theorem main :
    ∀ (C D : SSet) (p : C ⟶ D), SSet.innerFibrations p →
      ∀ (x y : Vertex C) (n : ℕ) (i : Fin (n + 2)),
        HasLiftingProperty (SSet.horn (n + 1) i).ι (mappingSpaceMap p x y) := by
  sorry

end OMA.S_mo_333945
