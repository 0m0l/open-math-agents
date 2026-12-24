import OMAReductions.R_oeis_a152079_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a152079.R1 at B = 2.
  For every B ≤ 2, y = 3 satisfies B < 3, and k = 5 has moserDeBruijn 5 = 17,
  neither 5 nor 17 is divisible by any prime p ≤ 3, so sInf ≤ 5 and 5 ^ 2 = 25 < 27 = 3 ^ 3.
  The leftover is every B > 2.
-/

namespace OMA.R_oeis_a152079_R1_H1_R1

open OMA.S_oeis_a152079

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 2 → ∃ y : ℕ, B < y ∧
    (sInf {k : ℕ | y < k ∧ ∀ p : ℕ, p.Prime → p ≤ y →
      ¬ p ∣ k ∧ ¬ p ∣ moserDeBruijn k}) ^ 2 < y ^ 3

def H2 : Prop :=
  ∀ B : ℕ, 2 < B → ∃ y : ℕ, B < y ∧
    (sInf {k : ℕ | y < k ∧ ∀ p : ℕ, p.Prime → p ≤ y →
      ¬ p ∣ k ∧ ¬ p ∣ moserDeBruijn k}) ^ 2 < y ^ 3

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨3, by omega, ?_⟩
  have hmem : 5 ∈ {k : ℕ | 3 < k ∧ ∀ p : ℕ, p.Prime → p ≤ 3 →
      ¬ p ∣ k ∧ ¬ p ∣ moserDeBruijn k} := by
    refine ⟨by norm_num, ?_⟩
    intro p hp hple
    have hp2 : 2 ≤ p := hp.two_le
    have hcases : p = 2 ∨ p = 3 := by omega
    have hmb : moserDeBruijn 5 = 17 := by decide
    rw [hmb]
    rcases hcases with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hle : sInf {k : ℕ | 3 < k ∧ ∀ p : ℕ, p.Prime → p ≤ 3 →
      ¬ p ∣ k ∧ ¬ p ∣ moserDeBruijn k} ≤ 5 := Nat.sInf_le hmem
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hle 2) (by norm_num)

theorem main : H1 → H2 → OMA.R_oeis_a152079_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 2 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a152079_R1_H1_R1
