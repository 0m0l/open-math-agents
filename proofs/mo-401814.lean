import OMAStatements.S_mo_401814
import Mathlib
open OMA.S_mo_401814 AddSubmonoid

theorem u : VeryAmple ((1,1) : Pic) := by
  intro s t
  have c (x y : ℤ) (_ : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) : (x,y) ∈ chartExp (1,1) s t '' sections (1,1) :=
    ⟨chartExp (1,1) s t (x,y), by cases s <;> cases t <;> simp [sections, chartExp] <;> omega⟩
  exact ⟨c 0 0 (by omega), fun i j => by simpa using add_mem (nsmul_mem (subset_closure (c 1 0 (by omega))) i) (nsmul_mem (subset_closure (c 0 1 (by omega))) j)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401814.main) := by
  rintro ⟨b, h⟩
  obtain ⟨p, hp, -⟩ := (h (1,1) (b 2 (-4) 0 + 1, -(b 2 (-4) 0 + 1)) ⟨1, one_pos, by simpa using u⟩ (b 2 (-4) 0) (by simp [inter, canonical]) false false).1
  simp [sections] at hp; omega
