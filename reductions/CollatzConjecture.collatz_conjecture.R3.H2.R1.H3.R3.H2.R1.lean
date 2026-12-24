import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R3.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R3.H2

/-!
# Mod-6 Splitting and Fifth-Power Convexity for Collatz Zero-Density Sparsity

Splits the odd non-multiples of 3 into the two residue classes `1 mod 6` and `5 mod 6`, applies the
sharp fifth-power convexity inequality `(a + b)^5 <= 16 (a^5 + b^5)`, drops the redundant
`b % 6 = 5` parameter, and eliminates non-computable `Finset.filter` terms from the open sparsity
hypothesis.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1

open CollatzConjecture

/-- Odd non-multiples of `3` split disjointly into `1 mod 6` and `5 mod 6`, and fifth-power
convexity gives `|S|^5 <= 16 (|S_1|^5 + |S_5|^5)`. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ m ∈ S, m % 2 = 1 ∧ ¬ 3 ∣ m) →
    S.card ^ 5 ≤
      16 * ((S.filter (fun m => m % 6 = 1)).card ^ 5 +
        (S.filter (fun m => m % 6 = 5)).card ^ 5)

/-- Separate `mod 6` residue-class sub-`X^(3/5)` sparsity of zero-density targets without the
redundant `b % 6 = 5` congruence or non-computable filters. -/
def H2 : Prop :=
  ∀ c B : ℕ, 0 < c → ∃ X : ℕ, B < X ∧
    ∀ r : ℕ, (r = 1 ∨ r = 5) →
      ∀ S : Finset ℕ,
        (∀ m ∈ S, m < X ∧ m % 6 = r ∧
          ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
            ∃ T : Finset ℕ, (∀ n ∈ T, n < 2 ^ k ∧ ∃ t : ℕ, collatzStep^[t] n = m) ∧
              2 ^ k ≤ d * T.card) →
        32 * c * S.card ^ 5 < X ^ 3

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3.H2 := by
  classical
  intro h1 h2 b _ c hc
  obtain ⟨X, hXb, hXr⟩ := h2 c b hc
  refine ⟨X, hXb, ?_⟩
  suffices h :
      ∀ S : Finset ℕ,
        (∀ m ∈ S,
          m < X ∧ m % 2 = 1 ∧ ¬ 3 ∣ m ∧
            ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
              ∃ T : Finset ℕ, (∀ n ∈ T, n < 2 ^ k ∧ ∃ t : ℕ, collatzStep^[t] n = m) ∧
                2 ^ k ≤ d * T.card) →
        c * S.card ^ 5 < X ^ 3 by
    refine h _ (fun m hm => ?_)
    obtain ⟨hmX, hm2, hm3, hbad⟩ := Finset.mem_filter.mp hm
    refine ⟨Finset.mem_range.mp hmX, hm2, hm3, fun hgood => hbad ?_⟩
    obtain ⟨d, k0, hd, hk0⟩ := hgood
    refine ⟨d, k0, hd, fun k hk => ?_⟩
    obtain ⟨T, hTm, hcard⟩ := hk0 k hk
    refine le_trans hcard (Nat.mul_le_mul_left d (Finset.card_le_card ?_))
    intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hTm n hn).1, (hTm n hn).2⟩
  intro S hS
  have hpow := h1 S (fun m hm => ⟨(hS m hm).2.1, (hS m hm).2.2.1⟩)
  have h1lt : 32 * c * (S.filter (fun m => m % 6 = 1)).card ^ 5 < X ^ 3 := by
    refine hXr 1 (Or.inl rfl) (S.filter (fun m => m % 6 = 1)) (fun m hm => ?_)
    obtain ⟨hmS, hm6⟩ := Finset.mem_filter.mp hm
    exact ⟨(hS m hmS).1, hm6, (hS m hmS).2.2.2⟩
  have h5lt : 32 * c * (S.filter (fun m => m % 6 = 5)).card ^ 5 < X ^ 3 := by
    refine hXr 5 (Or.inr rfl) (S.filter (fun m => m % 6 = 5)) (fun m hm => ?_)
    obtain ⟨hmS, hm6⟩ := Finset.mem_filter.mp hm
    exact ⟨(hS m hmS).1, hm6, (hS m hmS).2.2.2⟩
  have hmul :
      2 * (c * S.card ^ 5) ≤
        32 * c * (S.filter (fun m => m % 6 = 1)).card ^ 5 +
          32 * c * (S.filter (fun m => m % 6 = 5)).card ^ 5 := by
    calc
      2 * (c * S.card ^ 5)
          ≤ 2 * (c * (16 * ((S.filter (fun m => m % 6 = 1)).card ^ 5 +
              (S.filter (fun m => m % 6 = 5)).card ^ 5))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c hpow)
      _ = 32 * c * (S.filter (fun m => m % 6 = 1)).card ^ 5 +
            32 * c * (S.filter (fun m => m % 6 = 5)).card ^ 5 := by ring
  omega

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1
