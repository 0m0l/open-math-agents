import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2
import Mathlib

/-!
# Congruence Sieve (mod 32 and mod 27) for Collatz Trajectories

Proves `OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2.H1`:
every integer `n ≥ 2` with `¬ 3 ∣ n` outside the residual congruence classes
`(n % 32 ∈ {7, 15, 27, 31}) ∧ (n % 9 ∈ {1, 5, 7} ∨ n % 27 = 4)` either drops strictly
below `n` within `≤ 8` Collatz steps or admits a smaller predecessor `0 < x < n` with
`¬ 3 ∣ x` reaching `n` in `≤ 5` Collatz steps.
-/

/-
# Collatz Mod-32 Stopping-Time and Mod-27 Predecessor Congruence Sieve

Proves that every integer `n ≥ 2` with `¬ 3 ∣ n` lying outside the intersection of the residue
classes `{7, 15, 27, 31} (mod 32)` and `{1, 5, 7} (mod 9) ∪ {4} (mod 27)` either:
- drops strictly below `n` within `≤ 8` Collatz steps (`n % 2 = 0`, `n % 4 = 1`, `n % 16 = 3`,
  `n % 32 = 11`, or `n % 32 = 23`), or
- admits a positive non-multiple-of-3 predecessor `x < n` reaching `n` in `≤ 5` steps
  (`n % 9 ∈ {2, 8}` with `s = 2`, `x = (2n - 1) / 3`, or `n % 27 ∈ {13, 22}` with `s = 5`,
  `x = (8n - 5) / 9`).
-/

namespace CollatzCongruence

open CollatzConjecture

private lemma cstep_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  have he : Even n := ⟨n / 2, by omega⟩
  simp [collatzStep, he]

private lemma cstep_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  have hne : ¬ Even n := by rintro ⟨k, hk⟩; omega
  simp [collatzStep, hne]

private lemma cstep_two_mul (k : ℕ) : collatzStep (2 * k) = k := by
  rw [cstep_even (by omega)]; omega

private lemma cstep_two_mul_add_one (k : ℕ) : collatzStep (2 * k + 1) = 6 * k + 4 := by
  rw [cstep_odd (by omega)]; omega

/-- Every `n ≥ 2` with `¬ 3 ∣ n` outside `{7, 15, 27, 31} (mod 32) ∩ ({1, 5, 7} (mod 9) ∪ {4} (mod 27))`
either drops below `n` in `≤ 8` Collatz steps or has a smaller non-multiple-of-3 predecessor
within `≤ 5` steps. -/
theorem collatz_mod32_mod27_sieve :
    ∀ n : ℕ, 2 ≤ n → ¬ 3 ∣ n →
      ¬ ((n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) ∧
         (n % 9 = 1 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 27 = 4)) →
      (∃ t : ℕ, t ≤ 8 ∧ collatzStep^[t] n < n) ∨
      (∃ x s : ℕ, 0 < x ∧ x < n ∧ ¬ 3 ∣ x ∧ s ≤ 5 ∧ collatzStep^[s] x = n) := by
  intro n hn h3 hnot
  -- First dispatch the 28 residue classes mod 32 that drop in `≤ 8` steps.
  by_cases hmod32 : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31
  · -- Remaining case: `n % 32 ∈ {7, 15, 27, 31}`, so `n` violates the mod-27 condition.
    have hnot27 : ¬ (n % 9 = 1 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 27 = 4) := fun h => hnot ⟨hmod32, h⟩
    have hndvd3 : n % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    right
    -- Case F: `n % 9 = 2 ∨ n % 9 = 8` → predecessor `x = (2n - 1) / 3` in `s = 2` steps.
    by_cases h9 : n % 9 = 2 ∨ n % 9 = 8
    · refine ⟨(2 * n - 1) / 3, 2, by omega, by omega, ?_, by omega, ?_⟩
      · intro hd
        obtain ⟨k, hk⟩ := hd
        omega
      · have hx_odd : ((2 * n - 1) / 3) % 2 = 1 := by omega
        change collatzStep (collatzStep ((2 * n - 1) / 3)) = n
        rw [cstep_odd hx_odd, cstep_even (by omega)]
        omega
    · -- Case G: `n % 27 = 13 ∨ n % 27 = 22` → predecessor `x = (8n - 5) / 9` in `s = 5` steps.
      have h27 : n % 27 = 13 ∨ n % 27 = 22 := by omega
      have hq_eq : n = 27 * (n / 27) + 13 ∨ n = 27 * (n / 27) + 22 := by omega
      rcases hq_eq with h13 | h22
      · set q := n / 27
        refine ⟨24 * q + 11, 5, by omega, by omega, ?_, by omega, ?_⟩
        · intro hd; obtain ⟨k, hk⟩ := hd; omega
        · change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (24 * q + 11))))) = n
          rw [show 24 * q + 11 = 2 * (12 * q + 5) + 1 by omega, cstep_two_mul_add_one,
            show 6 * (12 * q + 5) + 4 = 2 * (36 * q + 17) by omega, cstep_two_mul,
            show 36 * q + 17 = 2 * (18 * q + 8) + 1 by omega, cstep_two_mul_add_one,
            show 6 * (18 * q + 8) + 4 = 2 * (54 * q + 26) by omega, cstep_two_mul,
            show 54 * q + 26 = 2 * (27 * q + 13) by omega, cstep_two_mul]
          omega
      · set q := n / 27
        refine ⟨24 * q + 19, 5, by omega, by omega, ?_, by omega, ?_⟩
        · intro hd; obtain ⟨k, hk⟩ := hd; omega
        · change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (24 * q + 19))))) = n
          rw [show 24 * q + 19 = 2 * (12 * q + 9) + 1 by omega, cstep_two_mul_add_one,
            show 6 * (12 * q + 9) + 4 = 2 * (36 * q + 29) by omega, cstep_two_mul,
            show 36 * q + 29 = 2 * (18 * q + 14) + 1 by omega, cstep_two_mul_add_one,
            show 6 * (18 * q + 14) + 4 = 2 * (54 * q + 44) by omega, cstep_two_mul,
            show 54 * q + 44 = 2 * (27 * q + 22) by omega, cstep_two_mul]
          omega
  · left
    -- Case A: `n % 2 = 0` → `t = 1`.
    by_cases h2 : n % 2 = 0
    · refine ⟨1, by omega, ?_⟩
      change collatzStep n < n
      rw [cstep_even h2]; omega
    -- Case B: `n % 4 = 1` → `t = 3`.
    · by_cases h4 : n % 4 = 1
      · set q := n / 4
        have hn4 : n = 4 * q + 1 := by omega
        refine ⟨3, by omega, ?_⟩
        rw [hn4]
        change collatzStep (collatzStep (collatzStep (4 * q + 1))) < 4 * q + 1
        rw [show 4 * q + 1 = 2 * (2 * q) + 1 by omega, cstep_two_mul_add_one,
          show 6 * (2 * q) + 4 = 2 * (6 * q + 2) by omega, cstep_two_mul,
          show 6 * q + 2 = 2 * (3 * q + 1) by omega, cstep_two_mul]
        omega
      -- Case C: `n % 16 = 3` → `t = 6`.
      · by_cases h16 : n % 16 = 3
        · set q := n / 16
          have hn16 : n = 16 * q + 3 := by omega
          refine ⟨6, by omega, ?_⟩
          rw [hn16]
          change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (16 * q + 3)))))) < 16 * q + 3
          rw [show 16 * q + 3 = 2 * (8 * q + 1) + 1 by omega, cstep_two_mul_add_one,
            show 6 * (8 * q + 1) + 4 = 2 * (24 * q + 5) by omega, cstep_two_mul,
            show 24 * q + 5 = 2 * (12 * q + 2) + 1 by omega, cstep_two_mul_add_one,
            show 6 * (12 * q + 2) + 4 = 2 * (36 * q + 8) by omega, cstep_two_mul,
            show 36 * q + 8 = 2 * (18 * q + 4) by omega, cstep_two_mul,
            show 18 * q + 4 = 2 * (9 * q + 2) by omega, cstep_two_mul]
          omega
        -- Remaining mod-32 cases: `n % 32 = 11` or `n % 32 = 23` → `t = 8`.
        · have h32 : n % 32 = 11 ∨ n % 32 = 23 := by omega
          rcases h32 with h11 | h23
          · set q := n / 32
            have hn32 : n = 32 * q + 11 := by omega
            refine ⟨8, by omega, ?_⟩
            rw [hn32]
            change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (32 * q + 11)))))))) < 32 * q + 11
            rw [show 32 * q + 11 = 2 * (16 * q + 5) + 1 by omega, cstep_two_mul_add_one,
              show 6 * (16 * q + 5) + 4 = 2 * (48 * q + 17) by omega, cstep_two_mul,
              show 48 * q + 17 = 2 * (24 * q + 8) + 1 by omega, cstep_two_mul_add_one,
              show 6 * (24 * q + 8) + 4 = 2 * (72 * q + 26) by omega, cstep_two_mul,
              show 72 * q + 26 = 2 * (36 * q + 13) by omega, cstep_two_mul,
              show 36 * q + 13 = 2 * (18 * q + 6) + 1 by omega, cstep_two_mul_add_one,
              show 6 * (18 * q + 6) + 4 = 2 * (54 * q + 20) by omega, cstep_two_mul,
              show 54 * q + 20 = 2 * (27 * q + 10) by omega, cstep_two_mul]
            omega
          · set q := n / 32
            have hn32 : n = 32 * q + 23 := by omega
            refine ⟨8, by omega, ?_⟩
            rw [hn32]
            change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (32 * q + 23)))))))) < 32 * q + 23
            rw [show 32 * q + 23 = 2 * (16 * q + 11) + 1 by omega, cstep_two_mul_add_one,
              show 6 * (16 * q + 11) + 4 = 2 * (48 * q + 35) by omega, cstep_two_mul,
              show 48 * q + 35 = 2 * (24 * q + 17) + 1 by omega, cstep_two_mul_add_one,
              show 6 * (24 * q + 17) + 4 = 2 * (72 * q + 53) by omega, cstep_two_mul,
              show 72 * q + 53 = 2 * (36 * q + 26) + 1 by omega, cstep_two_mul_add_one,
              show 6 * (36 * q + 26) + 4 = 2 * (108 * q + 80) by omega, cstep_two_mul,
              show 108 * q + 80 = 2 * (54 * q + 40) by omega, cstep_two_mul,
              show 54 * q + 40 = 2 * (27 * q + 20) by omega, cstep_two_mul]
            omega

end CollatzCongruence

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2.H1 :=
  CollatzCongruence.collatz_mod32_mod27_sieve
