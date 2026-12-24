import OMAStatements.S_mo_481940

open OMA.S_mo_481940
open CategoryTheory

universe u

namespace PosetCover481940

variable {C : Type u} [SmallCategory C]

structure Vertex (C : Type u) [SmallCategory C] where
  arrow : Arrow C
  upper : Bool

def Edge (x y : Vertex C) : Prop :=
  x.arrow = y.arrow ∧ x.upper = false ∧ y.upper = true

instance : PartialOrder (Vertex C) where
  le x y := x = y ∨ Edge x y
  le_refl x := Or.inl rfl
  le_trans x y z h k := by
    change x = y ∨ Edge x y at h
    change y = z ∨ Edge y z at k
    rcases h with rfl | h
    · exact k
    rcases k with rfl | k
    · exact Or.inr h
    · cases k.2.1.symm.trans h.2.2
  le_antisymm x y h k := by
    change x = y ∨ Edge x y at h
    change y = x ∨ Edge y x at k
    rcases h with h | h
    · exact h
    rcases k with k | k
    · exact k.symm
    · cases k.2.1.symm.trans h.2.2

lemma edge_of_le_of_ne {x y : Vertex C} (h : x ≤ y) (e : x ≠ y) : Edge x y :=
  h.resolve_left e

def coverObj (x : Vertex C) : C :=
  if x.upper then x.arrow.right else x.arrow.left

noncomputable def coverMap {x y : Vertex C} (g : x ⟶ y) :
    coverObj x ⟶ coverObj y := by
  classical
  exact if e : x = y then eqToHom (congrArg coverObj e) else
    let h := edge_of_le_of_ne (leOfHom g) e
    eqToHom (show coverObj x = x.arrow.left by simp [coverObj, h.2.1]) ≫
      x.arrow.hom ≫
      eqToHom (show x.arrow.right = coverObj y by simp [coverObj, h.2.2, h.1])

noncomputable def coverFunctor (C : Type u) [SmallCategory C] : Vertex C ⥤ C where
  obj := coverObj
  map := coverMap
  map_id x := by simp [coverMap]
  map_comp := by
    intro x y z g h
    classical
    by_cases e : x = y
    · subst y
      rw [Subsingleton.elim g (𝟙 x)]
      simp [coverMap]
    by_cases f : y = z
    · subst z
      rw [Subsingleton.elim h (𝟙 y)]
      simp [coverMap]
    have hg := edge_of_le_of_ne (leOfHom g) e
    have hh := edge_of_le_of_ne (leOfHom h) f
    cases hh.2.1.symm.trans hg.2.2

end PosetCover481940

open PosetCover481940

theorem OMA.solution : type_of% @OMA.S_mo_481940.main := by
  intro C _
  refine ⟨Vertex C, inferInstance, coverFunctor C, ?_, ?_⟩
  · intro c
    exact ⟨⟨Arrow.mk (𝟙 c), false⟩, rfl⟩
  · intro f
    let x : Vertex C := ⟨f, false⟩
    let y : Vertex C := ⟨f, true⟩
    have h : x ≤ y := Or.inr ⟨rfl, rfl, rfl⟩
    have e : x ≠ y := by
      intro he
      cases congrArg Vertex.upper he
    refine ⟨x, y, homOfLE h, ?_⟩
    change Arrow.mk (coverMap (homOfLE h)) = f
    unfold coverMap
    rw [dif_neg e]
    change Arrow.mk (eqToHom (rfl : f.left = f.left) ≫
      f.hom ≫ eqToHom (rfl : f.right = f.right)) = f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    cases f
    rfl
