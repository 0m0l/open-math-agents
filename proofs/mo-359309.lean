import OMAStatements.S_mo_359309
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_mo_359309
open Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_359309.main := by
  intro F _ _ _ hodd
  let sq : F → F := fun x => x ^ 2
  let squares := univ.image sq
  let nonzero : Finset F := univ.erase 0
  change (squares.erase 0).card = (Fintype.card F - 1) / 2 ∧
    squares.card = (Fintype.card F + 1) / 2 ∧
    (univ.image (Option.map sq)).card = (Fintype.card F - 1) / 2 + 2
  have hchar : ringChar F ≠ 2 := by
    intro h
    have heven := FiniteField.even_card_of_char_two (F := F) h
    have hmod := Nat.odd_iff.mp hodd
    omega
  have hzero : (0 : F) ∈ squares :=
    mem_image.mpr ⟨0, mem_univ _, by simp [sq]⟩
  have hcards := card_erase_add_one hzero
  have hdomain : nonzero.card + 1 = Fintype.card F := by
    simpa only [card_univ] using card_erase_add_one (mem_univ (0 : F))
  have hmap : (nonzero : Set F).MapsTo sq (squares.erase 0) := by
    intro x hx
    have hx0 := (mem_erase.mp (show x ∈ nonzero from hx)).1
    exact mem_erase.mpr ⟨pow_ne_zero _ hx0, mem_image_of_mem sq (mem_univ _)⟩
  have hfiber : ∀ y ∈ squares.erase 0, (nonzero.filter (fun x => sq x = y)).card = 2 := by
    intro y hy
    obtain ⟨a, _, ha⟩ := mem_image.mp (mem_erase.mp hy).2
    have ha0 : a ≠ 0 := by
      intro h
      exact (mem_erase.mp hy).1 (by simpa [h, sq] using ha.symm)
    have heq : nonzero.filter (fun x => sq x = y) = {a, -a} := by
      ext x
      simp only [nonzero, mem_filter, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
      rw [← ha]
      change x ≠ 0 ∧ x ^ 2 = a ^ 2 ↔ x = a ∨ x = -a
      rw [sq_eq_sq_iff_eq_or_eq_neg]
      constructor
      · exact And.right
      · rintro (rfl | rfl)
        · exact ⟨ha0, Or.inl rfl⟩
        · exact ⟨neg_ne_zero.mpr ha0, Or.inr rfl⟩
    rw [heq]
    exact card_pair fun h => ha0 ((Ring.eq_self_iff_eq_zero_of_char_ne_two hchar).mp h.symm)
  have hdouble : nonzero.card = (squares.erase 0).card * 2 :=
    (card_eq_sum_card_fiberwise hmap).trans (sum_const_nat hfiber)
  have hoption : univ.image (Option.map sq) = squares.insertNone := by
    ext o
    cases o with
    | none =>
        exact iff_of_true (mem_image.mpr ⟨none, mem_univ _, rfl⟩) none_mem_insertNone
    | some y =>
        rw [some_mem_insertNone, mem_image, show y ∈ squares ↔ ∃ x ∈ univ, sq x = y from mem_image]
        constructor
        · rintro ⟨x, _, hx⟩
          cases x with
          | none => contradiction
          | some x => exact ⟨x, mem_univ _, Option.some.inj hx⟩
        · rintro ⟨x, _, rfl⟩
          exact ⟨some x, mem_univ _, rfl⟩
  rw [hoption, card_insertNone]
  omega
