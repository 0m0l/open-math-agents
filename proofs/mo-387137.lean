import OMAStatements.S_mo_387137
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

section G6aux

variable {V : Type*} [Category V] [MonoidalCategory V]

def G6c {A B D : V} (e : A = 𝟙_ V) (e' : B = D) : A ⊗ B ⟶ D :=
  eqToHom e ▷ B ≫ (λ_ B).hom ≫ eqToHom e'

theorem G6_assoc {A B C D : V} (e : A = 𝟙_ V) (c : B ⊗ C ⟶ D) :
    (α_ A B C).inv ≫ (G6c e rfl) ▷ C ≫ c = A ◁ c ≫ G6c e rfl := by
  subst e
  simp [G6c]

theorem G6_comp_id {A : V} (e : A = 𝟙_ V) :
    (ρ_ A).inv ≫ A ◁ eqToHom e.symm ≫ G6c e rfl = 𝟙 A := by
  subst e
  simp [G6c, unitors_equal]

theorem G6_id_comp {A B : V} (e : A = 𝟙_ V) :
    (λ_ B).inv ≫ eqToHom e.symm ▷ B ≫ G6c e rfl = 𝟙 B := by
  subst e
  simp [G6c]

noncomputable def G6_init_left [HasInitial V] (hl : ∀ X : V, IsInitial ((⊥_ V) ⊗ X)) {I : V}
    (hI : IsInitial I) (X : V) : IsInitial (I ⊗ X) :=
  IsInitial.ofIso (hl X) (whiskerRightIso (initialIsInitial.uniqueUpToIso hI) X)

end G6aux

theorem OMA.solution : type_of% @OMA.S_mo_387137.main := by
  intro V _ _ _ hl hr S
  classical
  obtain ⟨H, hd, ho⟩ : ∃ H : S → S → V, (∀ x, H x x = 𝟙_ V) ∧
      (∀ x y, x ≠ y → H x y = ⊥_ V) :=
    ⟨fun x y => if x = y then 𝟙_ V else ⊥_ V, fun x => if_pos rfl, fun x y h => if_neg h⟩
  have hoi : ∀ x y, x ≠ y → IsInitial (H x y) := fun x y h =>
    (ho x y h).symm ▸ initialIsInitial
  refine ⟨{ Hom := H
            id := fun x => eqToHom (hd x).symm
            comp := fun x y z => if h : x = y then G6c (by rw [h]; exact hd y) (by rw [h])
              else (G6_init_left hl (hoi x y h) (H y z)).to _
            id_comp := ?_
            comp_id := ?_
            assoc := ?_ }, hd, ho⟩
  · intro X Y
    simp only [↓reduceDIte]
    exact G6_id_comp (hd X)
  · intro X Y
    by_cases h : X = Y
    · subst h
      simp only [↓reduceDIte]
      exact G6_comp_id (hd X)
    · exact (hoi X Y h).hom_ext _ _
  · intro W X Y Z
    by_cases h : W = X
    · subst h
      simp only [↓reduceDIte]
      exact G6_assoc (hd W) _
    · exact (G6_init_left hl (hoi W X h) _).hom_ext _ _
