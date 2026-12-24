import OMAReductions.R_oeis_a399743_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R2_H2

open Finset

private theorem ref_eq_kernel (m k : ℕ) (hk : k ≤ m) :
    let v := fun j : ℕ => (if j % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if j % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
    let r := fun j : ℕ => v j + if j = m then 0 else v (2 * m - j)
    let p := fun d : ℕ => if d % 5 = 1 ∨ d % 5 = 4 then (1 : ℤ) else if d % 5 = 2 ∨ d % 5 = 3 then -1 else 0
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

theorem prove_h2 : OMA.R_oeis_a399743_R1_H1_R2.H2 := by
  intro m
  let v := fun j : ℕ => (if j % 5 = (m + 1) % 5 then (1 : ℤ) else 0) - (if j % 5 = (m + 2) % 5 then (1 : ℤ) else 0)
  let r := fun j : ℕ => v j + if j = m then 0 else v (2 * m - j)
  let p := fun d : ℕ => if d % 5 = 1 ∨ d % 5 = 4 then (1 : ℤ) else if d % 5 = 2 ∨ d % 5 = 3 then -1 else 0
  change (∀ k ≤ m, r k = p (m - k)) ∧
    (∑ k ∈ range (m + 1), p (m - k) * ((2 * m).choose k : ℤ)) = (Nat.fib (2 * m) : ℤ)
  have hpt : ∀ k ≤ m, r k = p (m - k) := fun k hk => ref_eq_kernel m k hk
  refine ⟨hpt, ?_⟩
  have hsum_eq : (∑ k ∈ range (m + 1), p (m - k) * ((2 * m).choose k : ℤ)) =
      ∑ k ∈ range (m + 1), r k * ((2 * m).choose k : ℤ) := by
    apply sum_congr rfl
    intro k hk
    rw [hpt k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [hsum_eq]
  simpa only [r, v, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right,
    ↓reduceIte, show ∀ k : ℕ, 2 * k = 2 * m ↔ k = m by intro k; omega] using Fib743.baseline (2 * m)

end OMA.P_oeis_a399743_R1_H1_R2_H2

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R2.H2 :=
  OMA.P_oeis_a399743_R1_H1_R2_H2.prove_h2
