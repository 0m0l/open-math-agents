import OMAReductions.R_oeis_a166051_R1

/-!
# Reduction for `oeis-a166051.R1.H2` (Negative Jacobi partial sums for `k ≡ 5 mod 8`, squarefree)

Target (`OMA.R_oeis_a166051_R1.H2`):
  `∀ k : ℕ, 165 < k → k % 8 = 5 → Squarefree k → ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0`

## Structural mechanism proved unconditionally here
Using `jacobiSym 2 k = -1` (since `k % 8 = 5`), multiplicativity of `jacobiSym`, and
quadratic reciprocity for `3`:
1. **`k ≡ 5 (mod 24)` (`sum_3_mod5`)**: `jacobiSym 3 k = -1`, so `S(k, 3) = 1 - 1 - 1 = -1 < 0`.
   This unconditionally discharges ALL `k ≡ 5 (mod 24)` (one-third of all moduli!).
2. **`k ≡ 13 (mod 24)` (`sum_8_mod13`, `sum_11_mod13`)**: `jacobiSym 3 k = 1`, yielding
   - `S(k, 8) = jacobiSym 5 k + jacobiSym 7 k`
   - `S(k, 11) = 1 + jacobiSym 7 k + jacobiSym 11 k`
   This discharges every `k ≡ 13 (mod 24)` where either sum is negative.
3. **`k ≡ 21 (mod 24)` (`sum_8_mod21`, `sum_10_mod21`, `sum_11_mod21`, `sum_14_mod21`)**:
   `3 ∣ k` implies `jacobiSym 3 k = 0`, yielding
   - `S(k, 8) = jacobiSym 5 k + jacobiSym 7 k`
   - `S(k, 10) = jacobiSym 7 k` (discharges ALL `(7/k) = -1` unconditionally!)
   - `S(k, 11) = jacobiSym 7 k + jacobiSym 11 k`
   - `S(k, 14) = jacobiSym 11 k + jacobiSym 13 k`

## Remaining hypotheses
- `H1`: Residual `k ≡ 13 (mod 24)` with `0 ≤ (5/k) + (7/k)` and `0 ≤ 1 + (7/k) + (11/k)`.
- `H2`: Residual `k ≡ 21 (mod 24)` with `0 ≤ (7/k)`, `0 ≤ (5/k) + (7/k)`,
  `0 ≤ (7/k) + (11/k)`, and `0 ≤ (11/k) + (13/k)`.
-/

namespace A166051R1H2Helpers

open Finset

theorem symbol_two {k : ℕ} (h : k % 8 = 5) : jacobiSym 2 k = -1 := by
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight, h, Nat.odd_iff.mp ho]
  norm_num

theorem symbol_three_eq_mod {k : ℕ} (h : k % 8 = 5) :
    jacobiSym 3 k = jacobiSym ((k : ℤ) % 3) 3 := by
  have hrec : jacobiSym 3 k = jacobiSym (k : ℤ) 3 :=
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by omega)
  rw [hrec, jacobiSym.mod_left (k : ℤ) 3]
  norm_num

theorem symbol_three_mod5 {k : ℕ} (h24 : k % 24 = 5) : jacobiSym 3 k = -1 := by
  rw [symbol_three_eq_mod (by omega)]
  have hk3 : (k : ℤ) % 3 = 2 := by exact_mod_cast (show k % 3 = 2 by omega)
  rw [hk3]
  norm_num

theorem symbol_three_mod13 {k : ℕ} (h24 : k % 24 = 13) : jacobiSym 3 k = 1 := by
  rw [symbol_three_eq_mod (by omega)]
  have hk3 : (k : ℤ) % 3 = 1 := by exact_mod_cast (show k % 3 = 1 by omega)
  rw [hk3]
  norm_num

theorem symbol_three_mod21 {k : ℕ} (h24 : k % 24 = 21) : jacobiSym 3 k = 0 := by
  rw [symbol_three_eq_mod (by omega)]
  have hk3 : (k : ℤ) % 3 = 0 := by exact_mod_cast (show k % 3 = 0 by omega)
  rw [hk3]
  norm_num

theorem symbol_four {k : ℕ} (h : k % 8 = 5) : jacobiSym 4 k = 1 := by
  have h2 := symbol_two h
  have : (4 : ℤ) = 2 * 2 := by norm_num
  rw [this, jacobiSym.mul_left, h2]
  norm_num

theorem symbol_six {k : ℕ} (h : k % 8 = 5) : jacobiSym 6 k = -jacobiSym 3 k := by
  have h2 := symbol_two h
  have : (6 : ℤ) = 2 * 3 := by norm_num
  rw [this, jacobiSym.mul_left, h2]
  ring

theorem symbol_eight {k : ℕ} (h : k % 8 = 5) : jacobiSym 8 k = -1 := by
  have h2 := symbol_two h
  have h4 := symbol_four h
  have : (8 : ℤ) = 2 * 4 := by norm_num
  rw [this, jacobiSym.mul_left, h2, h4]
  norm_num

theorem symbol_nine {k : ℕ} : jacobiSym 9 k = jacobiSym 3 k * jacobiSym 3 k := by
  have : (9 : ℤ) = 3 * 3 := by norm_num
  rw [this, jacobiSym.mul_left]

theorem symbol_ten {k : ℕ} (h : k % 8 = 5) : jacobiSym 10 k = -jacobiSym 5 k := by
  have h2 := symbol_two h
  have : (10 : ℤ) = 2 * 5 := by norm_num
  rw [this, jacobiSym.mul_left, h2]
  ring

theorem symbol_twelve {k : ℕ} (h : k % 8 = 5) : jacobiSym 12 k = jacobiSym 3 k := by
  have h4 := symbol_four h
  have : (12 : ℤ) = 4 * 3 := by norm_num
  rw [this, jacobiSym.mul_left, h4]
  ring

theorem symbol_fourteen {k : ℕ} (h : k % 8 = 5) : jacobiSym 14 k = -jacobiSym 7 k := by
  have h2 := symbol_two h
  have : (14 : ℤ) = 2 * 7 := by norm_num
  rw [this, jacobiSym.mul_left, h2]
  ring

theorem sum_3_mod5 {k : ℕ} (h24 : k % 24 = 5) :
    ∑ i ∈ Icc (1 : ℕ) 3, jacobiSym (i : ℤ) k = -1 := by
  have hset : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat]
  rw [jacobiSym.one_left, symbol_two (by omega), symbol_three_mod5 h24]
  norm_num

theorem sum_8_mod13 {k : ℕ} (h24 : k % 24 = 13) :
    ∑ i ∈ Icc (1 : ℕ) 8, jacobiSym (i : ℤ) k = jacobiSym 5 k + jacobiSym 7 k := by
  have hset : Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat]
  have h8 : k % 8 = 5 := by omega
  rw [jacobiSym.one_left, symbol_two h8, symbol_three_mod13 h24, symbol_four h8,
    symbol_six h8, symbol_three_mod13 h24, symbol_eight h8]
  ring

theorem sum_11_mod13 {k : ℕ} (h24 : k % 24 = 13) :
    ∑ i ∈ Icc (1 : ℕ) 11, jacobiSym (i : ℤ) k = 1 + jacobiSym 7 k + jacobiSym 11 k := by
  have hset : Icc 1 11 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat]
  have h8 : k % 8 = 5 := by omega
  rw [jacobiSym.one_left, symbol_two h8, symbol_three_mod13 h24, symbol_four h8,
    symbol_six h8, symbol_eight h8, symbol_nine, symbol_three_mod13 h24, symbol_ten h8]
  ring

theorem sum_8_mod21 {k : ℕ} (h24 : k % 24 = 21) :
    ∑ i ∈ Icc (1 : ℕ) 8, jacobiSym (i : ℤ) k = jacobiSym 5 k + jacobiSym 7 k := by
  have hset : Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat]
  have h8 : k % 8 = 5 := by omega
  rw [jacobiSym.one_left, symbol_two h8, symbol_three_mod21 h24, symbol_four h8,
    symbol_six h8, symbol_three_mod21 h24, symbol_eight h8]
  ring

theorem sum_10_mod21 {k : ℕ} (h24 : k % 24 = 21) :
    ∑ i ∈ Icc (1 : ℕ) 10, jacobiSym (i : ℤ) k = jacobiSym 7 k := by
  have hset : Icc 1 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat]
  have h8 : k % 8 = 5 := by omega
  rw [jacobiSym.one_left, symbol_two h8, symbol_three_mod21 h24, symbol_four h8,
    symbol_six h8, symbol_eight h8, symbol_nine, symbol_three_mod21 h24, symbol_ten h8]
  ring

theorem sum_11_mod21 {k : ℕ} (h24 : k % 24 = 21) :
    ∑ i ∈ Icc (1 : ℕ) 11, jacobiSym (i : ℤ) k = jacobiSym 7 k + jacobiSym 11 k := by
  have hset : Icc 1 11 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat]
  have h8 : k % 8 = 5 := by omega
  rw [jacobiSym.one_left, symbol_two h8, symbol_three_mod21 h24, symbol_four h8,
    symbol_six h8, symbol_eight h8, symbol_nine, symbol_three_mod21 h24, symbol_ten h8]
  ring

theorem sum_14_mod21 {k : ℕ} (h24 : k % 24 = 21) :
    ∑ i ∈ Icc (1 : ℕ) 14, jacobiSym (i : ℤ) k = jacobiSym 11 k + jacobiSym 13 k := by
  have hset : Icc 1 14 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ) := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat]
  have h8 : k % 8 = 5 := by omega
  rw [jacobiSym.one_left, symbol_two h8, symbol_three_mod21 h24, symbol_four h8,
    symbol_six h8, symbol_eight h8, symbol_nine, symbol_twelve h8, symbol_three_mod21 h24,
    symbol_ten h8, symbol_fourteen h8]
  ring

end A166051R1H2Helpers

namespace OMA.R_oeis_a166051_R1_H2_R1

/-- Residual `k ≡ 13 (mod 24)` case surviving the `u = 8` and `u = 11` Jacobi-sum filters. -/
def H1 : Prop :=
  ∀ k : ℕ, 165 < k → k % 24 = 13 → Squarefree k →
    0 ≤ jacobiSym 5 k + jacobiSym 7 k →
    0 ≤ 1 + jacobiSym 7 k + jacobiSym 11 k →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0

/-- Residual `k ≡ 21 (mod 24)` case surviving the `u = 8, 10, 11, 14` Jacobi-sum filters. -/
def H2 : Prop :=
  ∀ k : ℕ, 165 < k → k % 24 = 21 → Squarefree k →
    0 ≤ jacobiSym 7 k →
    0 ≤ jacobiSym 5 k + jacobiSym 7 k →
    0 ≤ jacobiSym 7 k + jacobiSym 11 k →
    0 ≤ jacobiSym 11 k + jacobiSym 13 k →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0

theorem main : H1 → H2 → OMA.R_oeis_a166051_R1.H2 := by
  intro h1 h2 k hk h8 hsf
  by_cases h5 : k % 24 = 5
  · refine ⟨3, by omega, by omega, ?_⟩
    rw [A166051R1H2Helpers.sum_3_mod5 h5]
    norm_num
  · by_cases h13 : k % 24 = 13
    · by_cases hs8 : jacobiSym 5 k + jacobiSym 7 k < 0
      · refine ⟨8, by omega, by omega, ?_⟩
        rw [A166051R1H2Helpers.sum_8_mod13 h13]
        exact hs8
      · by_cases hs11 : 1 + jacobiSym 7 k + jacobiSym 11 k < 0
        · refine ⟨11, by omega, by omega, ?_⟩
          rw [A166051R1H2Helpers.sum_11_mod13 h13]
          exact hs11
        · exact h1 k hk h13 hsf (by omega) (by omega)
    · have h21 : k % 24 = 21 := by omega
      by_cases hs10 : jacobiSym 7 k < 0
      · refine ⟨10, by omega, by omega, ?_⟩
        rw [A166051R1H2Helpers.sum_10_mod21 h21]
        exact hs10
      · by_cases hs8 : jacobiSym 5 k + jacobiSym 7 k < 0
        · refine ⟨8, by omega, by omega, ?_⟩
          rw [A166051R1H2Helpers.sum_8_mod21 h21]
          exact hs8
        · by_cases hs11 : jacobiSym 7 k + jacobiSym 11 k < 0
          · refine ⟨11, by omega, by omega, ?_⟩
            rw [A166051R1H2Helpers.sum_11_mod21 h21]
            exact hs11
          · by_cases hs14 : jacobiSym 11 k + jacobiSym 13 k < 0
            · refine ⟨14, by omega, by omega, ?_⟩
              rw [A166051R1H2Helpers.sum_14_mod21 h21]
              exact hs14
            · exact h2 k hk h21 hsf (by omega) (by omega) (by omega) (by omega)

end OMA.R_oeis_a166051_R1_H2_R1
