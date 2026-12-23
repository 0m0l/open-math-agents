import OMAStatements.S_mo_131880
import Mathlib

open OMA.S_mo_131880

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131880.main) := by
  intro H
  let S : Abelianization BinOct := Abelianization.of (PresentedGroup.of 0)
  let T : Abelianization BinOct := Abelianization.of (PresentedGroup.of 1)
  have r1 : (S * T) ^ 2 * (S ^ 3)⁻¹ = 1 := by
    have := congrArg Abelianization.of
      (PresentedGroup.one_of_mem (rels := rels) (Set.mem_insert _ _))
    simp only [map_mul, map_pow, map_inv, map_one] at this
    exact this
  have r2 : S ^ 3 * (T ^ 4)⁻¹ = 1 := by
    have := congrArg Abelianization.of
      (PresentedGroup.one_of_mem (rels := rels) (Set.mem_insert_of_mem _ rfl))
    simp only [map_mul, map_pow, map_inv, map_one] at this
    exact this
  have e1 : (S * T) ^ 2 = S ^ 3 := mul_inv_eq_one.mp r1
  have e2 : S ^ 3 = T ^ 4 := mul_inv_eq_one.mp r2
  have hT2S : T ^ 2 = S := by
    have : S ^ 2 * T ^ 2 = S ^ 2 * S := by
      rw [← mul_pow, e1, pow_succ]
    exact mul_left_cancel this
  have hT2 : T ^ 2 = 1 := by
    have : T ^ 4 * T ^ 2 = T ^ 4 * 1 := by
      rw [mul_one, ← pow_add, show T ^ (4 + 2) = (T ^ 2) ^ 3 by rw [← pow_mul], hT2S, e2]
    exact mul_left_cancel this
  have hS : S = 1 := by rw [← hT2S, hT2]
  have hTi : T⁻¹ = T := by
    rw [inv_eq_iff_mul_eq_one, ← hT2, sq]
  let f : Fin 2 → Abelianization BinOct := fun i => T ^ (i : ℕ)
  have hall : ∀ g : BinOct, Abelianization.of g = 1 ∨ Abelianization.of g = T := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin 2 → BinOct)) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hg using Subgroup.closure_induction'' with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      fin_cases i
      · left; exact hS
      · right; rfl
    | inv_mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      fin_cases i
      · left; rw [map_inv]; exact (congrArg _ hS).trans inv_one
      · right; rw [map_inv]; exact hTi
    | one => left; exact map_one _
    | mul a b _ _ ha hb =>
      rw [map_mul]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · left; exact one_mul 1
      · right; exact one_mul T
      · right; exact mul_one T
      · left; rw [← sq]; exact hT2
  have hsurj : Function.Surjective f := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
    rcases hall g with h | h
    · exact ⟨0, by simp [f]; exact h.symm⟩
    · exact ⟨1, by simp [f]; exact h.symm⟩
  have := Nat.card_le_card_of_surjective f hsurj
  rw [H, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega
