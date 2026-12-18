import OMAStatements.S_mo_343351
import Mathlib

open OMA.S_mo_343351

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343351.main) := by
  intro H
  apply H 2 3 1 1 Nat.prime_two Nat.prime_three (by norm_num) le_rfl (by norm_num) (by norm_num)
  let A : PresentedGroup (rels 2 3 1 1) := PresentedGroup.of 0
  let B : PresentedGroup (rels 2 3 1 1) := PresentedGroup.of 1
  have hA : A ^ 2 = 1 := by
    have := PresentedGroup.one_of_mem (rels := rels 2 3 1 1) (Set.mem_insert _ _)
    simp only [map_pow] at this; exact this
  have hB : B ^ 3 = 1 := by
    have := PresentedGroup.one_of_mem (rels := rels 2 3 1 1)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    simp only [map_pow, pow_one] at this; exact this
  have hC : B⁻¹ * A * B * (A ^ 1)⁻¹ = 1 := by
    have := PresentedGroup.one_of_mem (rels := rels 2 3 1 1)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    simp only [map_mul, map_inv, map_pow] at this; exact this
  have hcomm : A * B = B * A := by
    rw [pow_one, mul_inv_eq_one] at hC
    calc A * B = B * (B⁻¹ * A * B) := by group
      _ = B * A := by rw [hC]
  have hc : Commute A B := hcomm
  let g := A * B
  have hgA : g ^ 3 = A := by
    simp only [g, hc.mul_pow, hB, mul_one]
    rw [show A ^ 3 = A ^ 2 * A from pow_succ A 2, hA, one_mul]
  have hgB : g ^ 4 = B := by
    simp only [g, hc.mul_pow]
    rw [show A ^ 4 = (A ^ 2) ^ 2 by rw [← pow_mul], hA, one_pow, one_mul,
      show B ^ 4 = B ^ 3 * B from pow_succ B 3, hB, one_mul]
  refine ⟨⟨g, fun x => ?_⟩⟩
  have hx : x ∈ Subgroup.zpowers g := by
    have : Subgroup.closure (Set.range (PresentedGroup.of : Fin 2 → PresentedGroup (rels 2 3 1 1)))
        ≤ Subgroup.zpowers g := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨3, by simpa using hgA⟩
      · exact ⟨4, by simpa using hgB⟩
    rw [PresentedGroup.closure_range_of] at this
    exact this trivial
  exact hx
