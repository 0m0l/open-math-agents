import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H2

open Finset

private theorem ref_eq_kernel (m k : ℕ) (hk : k ≤ m) :
    let v := fun j : ℕ => (if j % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if j % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
    let r := fun j : ℕ => v j + if j = m then 0 else v (2 * m - j)
    let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
    r k = p (m - k) := by
  dsimp only
  by_cases hkm : k = m
  · rw [hkm, Nat.sub_self]
    have h1 : m % 5 ≠ (m + 1) % 5 := by omega
    have h2 : m % 5 ≠ (m + 2) % 5 := by omega
    simp [h1, h2]
  · have hmod : (m - k) % 5 < 5 := Nat.mod_lt _ (by decide)
    rw [if_neg hkm]
    interval_cases hd : (m - k) % 5
    · have h1 : k % 5 ≠ (m + 1) % 5 := by omega
      have h2 : k % 5 ≠ (m + 2) % 5 := by omega
      have h3 : (2 * m - k) % 5 ≠ (m + 1) % 5 := by omega
      have h4 : (2 * m - k) % 5 ≠ (m + 2) % 5 := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      norm_num
    · have h1 : k % 5 ≠ (m + 1) % 5 := by omega
      have h2 : k % 5 ≠ (m + 2) % 5 := by omega
      have h3 : (2 * m - k) % 5 = (m + 1) % 5 := by omega
      have h4 : (2 * m - k) % 5 ≠ (m + 2) % 5 := by omega
      rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4]
      norm_num
    · have h1 : k % 5 ≠ (m + 1) % 5 := by omega
      have h2 : k % 5 ≠ (m + 2) % 5 := by omega
      have h3 : (2 * m - k) % 5 ≠ (m + 1) % 5 := by omega
      have h4 : (2 * m - k) % 5 = (m + 2) % 5 := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
      norm_num
    · have h1 : k % 5 ≠ (m + 1) % 5 := by omega
      have h2 : k % 5 = (m + 2) % 5 := by omega
      have h3 : (2 * m - k) % 5 ≠ (m + 1) % 5 := by omega
      have h4 : (2 * m - k) % 5 ≠ (m + 2) % 5 := by omega
      rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4]
      norm_num
    · have h1 : k % 5 = (m + 1) % 5 := by omega
      have h2 : k % 5 ≠ (m + 2) % 5 := by omega
      have h3 : (2 * m - k) % 5 ≠ (m + 1) % 5 := by omega
      have h4 : (2 * m - k) % 5 ≠ (m + 2) % 5 := by omega
      rw [if_pos h1, if_neg h2, if_neg h3, if_neg h4]
      norm_num

theorem prove_h2 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H2 := by
  intro m
  let cut := m / 3 + 1
  let p := fun t : ℕ => if t % 5 = 1 ∨ t % 5 = 4 then (1 : ℤ) else if t % 5 = 2 ∨ t % 5 = 3 then -1 else 0
  have hcut_eq : (2 * m + 1) / 6 + 1 = cut := by dsimp [cut]; omega
  have hwidth_eq : m + 1 - cut = (2 * m + 2) / 3 := by dsimp [cut]; omega
  have hp0 : p 0 = 0 := by decide
  have hp_abs : ∀ t : ℕ, (p t).natAbs ≤ 1 := by
    intro t
    dsimp only [p]
    split_ifs <;> decide
  refine ⟨hcut_eq, hwidth_eq, hp0, hp_abs, ?_⟩
  have hcut_le : cut ≤ m + 1 := by dsimp [cut]; omega
  rw [Finset.sum_range_add_sum_Ico (fun k => p (m - k) * ((2 * m).choose k : ℤ)) hcut_le]
  let v := fun j : ℕ => (if j % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if j % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
  let r := fun j : ℕ => v j + if j = m then 0 else v (2 * m - j)
  have hsum_eq : (∑ k ∈ range (m + 1), p (m - k) * ((2 * m).choose k : ℤ)) =
      ∑ k ∈ range (m + 1), r k * ((2 * m).choose k : ℤ) := by
    apply sum_congr rfl
    intro k hk
    have hpt : r k = p (m - k) := ref_eq_kernel m k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    rw [hpt]
  rw [hsum_eq]
  have hbase : ∑ k ∈ range (m + 1), r k * ((2 * m).choose k : ℤ) = (Nat.fib (2 * m) : ℤ) := by
    simpa only [r, v, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right,
      ↓reduceIte, show ∀ k : ℕ, 2 * k = 2 * m ↔ k = m by intro k; omega] using Fib743.baseline (2 * m)
  exact hbase.symm

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H2 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H2.prove_h2
