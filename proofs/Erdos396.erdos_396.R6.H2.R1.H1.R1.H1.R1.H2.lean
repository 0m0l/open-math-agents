import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R1
import Mathlib

open Finset Nat
open scoped Classical

-- Credit: @mjkang-estrella
-- KNOWN elementary modular counting. Recover n from the multiplier and the shift.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R1.H2 := by
  intro M k s hM hs
  refine ⟨max (M ^ s) (2 * (k + 1)), fun T hT i hi A hA => ?_⟩
  have hroot : M ≤ nthRoot s T := (le_nthRoot_iff (by omega : s ≠ 0)).2 (by omega)
  let S := (range T).filter fun t =>
    M * (t + 1) - 1 - i ∈ smoothNumbers (nthRoot s T + 1)
  suffices A.card ≤ ((range M) ×ˢ S).card by simpa only [card_product, card_range] using this
  apply card_le_card_of_surjOn (fun p : ℕ × ℕ => (M * (p.2 + 1) - 1 - i) / (p.1 + 1))
  intro n hn
  obtain ⟨hlt, hcop, hsm⟩ := hA n hn
  -- Solve for j = c - 1, so even the zero residue gives a positive multiplier.
  let a := n + 1 + i
  obtain ⟨j, hj, hjm⟩ := exists_mul_mod_eq_of_coprime (M * a - a) hcop hM.ne'
  have ha : a ≤ M * a := Nat.le_mul_of_pos_left _ hM
  have hd : M ∣ n * (j + 1) + 1 + i := by
    apply Nat.dvd_of_mod_eq_zero
    rw [show n * (j + 1) + 1 + i = n * j + a by unfold a; ring,
        Nat.add_mod, hjm, ← Nat.add_mod, Nat.sub_add_cancel ha, Nat.mul_mod_right]
  obtain ⟨q, hq⟩ := hd
  have hbound : M * q ≤ M * T := calc
    _ = n * (j + 1) + 1 + i := hq.symm
    _ ≤ M * n + M * (1 + i) := by
      rw [mul_comm n, add_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hj) (Nat.le_mul_of_pos_left _ hM)
    _ ≤ M * T := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hqT := Nat.le_of_mul_le_mul_left hbound hM
  cases q with
  | zero => simp at hq
  | succ t =>
    have he : M * (t + 1) - 1 - i = n * (j + 1) := by omega
    refine ⟨(j, t), mem_product.mpr ⟨mem_range.mpr hj, mem_filter.mpr
      ⟨mem_range.mpr (by omega), ?_⟩⟩, ?_⟩
    · rw [he]
      exact mul_mem_smoothNumbers hsm (mem_smoothNumbers_of_lt (by omega) (by omega))
    · change (M * (t + 1) - 1 - i) / (j + 1) = n
      rw [he, Nat.mul_div_cancel _ (by omega)]
