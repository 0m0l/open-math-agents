import OMAStatements.S_oeis_a023861
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

open Finset PowerSeries OMA.S_oeis_a023861

theorem OMA.solution : type_of% @OMA.S_oeis_a023861.main := by
  have ps (n m : ℕ) : weightedSum n (m + 1) = weightedSum n m + (m + 1 : ℕ) * lucas (n - m) := by
    simp only [weightedSum, Finset.sum_range_succ]
  have pr (n m : ℕ) (hm : m ≤ n + 1) : weightedSum (n + 2) m = weightedSum (n + 1) m + weightedSum n m := by
    unfold weightedSum; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_range] at hk
      rw [show n + 2 - k = (n - k) + 2 by omega, lucas, show n + 1 - k = (n - k) + 1 by omega, mul_add]
  let d (n : ℕ) : ℤ := a (n + 2) - a (n + 1) - a n
  have de (n : ℕ) : d (2 * n) = (n + 1 : ℕ) * lucas n := by
    dsimp [d]; unfold a
    rw [show (2 * n + 2 + 1) / 2 = n + 1 by omega, show (2 * n + 1 + 1) / 2 = n + 1 by omega,
      show (2 * n + 1) / 2 = n by omega, ps (2 * n + 2), ps (2 * n + 1), pr (2 * n) n (by omega),
      show 2 * n + 2 - n = n + 2 by omega, show 2 * n + 1 - n = n + 1 by omega, lucas]; push_cast; ring
  have dod (n : ℕ) : d (2 * n + 1) = (n + 2 : ℕ) * lucas (n + 2) := by
    dsimp [d]; unfold a
    rw [show (2 * n + 1 + 2 + 1) / 2 = (n + 1) + 1 by omega, show (2 * n + 1 + 1 + 1) / 2 = n + 1 by omega,
      show (2 * n + 1 + 1) / 2 = n + 1 by omega, ps, pr (2 * n + 1) (n + 1) (by omega),
      show 2 * n + 1 + 2 - (n + 1) = n + 2 by omega]; push_cast; ring
  have wr (k offset c : ℕ) : (k + 4 + c : ℕ) * lucas (offset + k + 4) =
      2 * (k + 3 + c : ℕ) * lucas (offset + k + 3) + (k + 2 + c : ℕ) * lucas (offset + k + 2) -
      2 * (k + 1 + c : ℕ) * lucas (offset + k + 1) - (k + c : ℕ) * lucas (offset + k) := by
    have h2 : lucas (offset + k + 2) = lucas (offset + k + 1) + lucas (offset + k) := rfl
    have h3 : lucas (offset + k + 3) = lucas (offset + k + 2) + lucas (offset + k + 1) := rfl
    have h4 : lucas (offset + k + 4) = lucas (offset + k + 3) + lucas (offset + k + 2) := rfl
    simp only [h4, h3, h2, Nat.cast_add, Nat.cast_ofNat]; ring
  have dr (n : ℕ) : d (n + 8) = 2 * d (n + 6) + d (n + 4) - 2 * d (n + 2) - d n := by
    let k := n / 2
    obtain he | ho : n = 2 * k ∨ n = 2 * k + 1 := by omega
    · rw [show n + 8 = 2 * (k + 4) by omega, show n + 6 = 2 * (k + 3) by omega,
        show n + 4 = 2 * (k + 2) by omega, show n + 2 = 2 * (k + 1) by omega, he]
      simpa only [de, zero_add, Nat.cast_add, Nat.cast_ofNat, mul_assoc] using wr k 0 1
    · rw [show n + 8 = 2 * (k + 4) + 1 by omega, show n + 6 = 2 * (k + 3) + 1 by omega,
        show n + 4 = 2 * (k + 2) + 1 by omega, show n + 2 = 2 * (k + 1) + 1 by omega, ho]
      simp only [dod]; simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, mul_assoc] using wr k 2 2
  have fc (n : ℕ) : coeff n (((1 - X - X ^ 2 : ℤ⟦X⟧) * mk a)) =
      a n - (if 1 ≤ n then a (n - 1) else 0) - (if 2 ≤ n then a (n - 2) else 0) := by
    rw [show (1 - X - X ^ 2 : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 2 by simp]
    simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk]
  have fs (n : ℕ) : coeff (n + 2) (((1 - X - X ^ 2 : ℤ⟦X⟧) * mk a)) = d n := by
    rw [fc, if_pos (by omega), if_pos (by omega), show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  rw [mul_comm (1 - X - X ^ 2 : ℤ⟦X⟧), mul_assoc]; ext n
  have sc (P : ℤ⟦X⟧) : coeff n (((1 - X ^ 2 - X ^ 4 : ℤ⟦X⟧) ^ 2) * P) =
      coeff n P - 2 * (if 2 ≤ n then coeff (n - 2) P else 0) - (if 4 ≤ n then coeff (n - 4) P else 0) +
        2 * (if 6 ≤ n then coeff (n - 6) P else 0) + (if 8 ≤ n then coeff (n - 8) P else 0) := by
    rw [show ((1 - X ^ 2 - X ^ 4 : ℤ⟦X⟧) ^ 2) = 1 - C 2 * X ^ 2 - X ^ 4 + C 2 * X ^ 6 + X ^ 8 by simp; ring]
    simp only [sub_mul, add_mul, one_mul, map_add, map_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [sc]
  by_cases hn : n < 10
  · interval_cases n <;> simp only [map_add, map_sub, coeff_X, coeff_X_pow, coeff_C_mul] <;>
      norm_num [fc, a, weightedSum, lucas, Finset.sum_range_succ]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 10 := ⟨n - 10, by omega⟩
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show k + 10 = (k + 8) + 2 by omega, fs, show k + 8 + 2 - 2 = (k + 6) + 2 by omega, fs,
      show k + 8 + 2 - 4 = (k + 4) + 2 by omega, fs, show k + 8 + 2 - 6 = (k + 2) + 2 by omega, fs,
      show k + 8 + 2 - 8 = k + 2 by omega, fs, dr]
    simp only [map_add, map_sub, coeff_X, coeff_C_mul, coeff_X_pow]; split_ifs <;> omega
