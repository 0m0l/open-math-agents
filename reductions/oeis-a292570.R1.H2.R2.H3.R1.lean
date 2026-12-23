import OMAReductions.R_oeis_a292570_R1_H2_R2
import Mathlib

/-!
Reduction of step oeis-a292570.R1.H2.R2.H3 (exactly six distinct low digits) by the leading digit `N / 10^9 % 10` of the ten low
digits of `N` and whether the digit 0 is a low digit. The low digit set is `(Finset.range 10).image (fun i => N / 10^i % 10)`.
-/

namespace OMA.R_oeis_a292570_R1_H2_R2_H3_R1

open OMA.S_oeis_a292570

-- Leading low digit at most 6.
def H1 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card = 6 ∧ N / 10^9 % 10 ≤ 6 →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

-- Leading low digit 9.
def H2 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card = 6 ∧ N / 10^9 % 10 = 9 →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

-- Leading low digit 8, and 0 is a low digit.
def H3 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card = 6 ∧ N / 10^9 % 10 = 8 ∧ 0 ∈ ((Finset.range 10).image (fun i => N / 10^i % 10)) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

-- Leading low digit 7, or 8 with 0 not a low digit.
def H4 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card = 6 ∧ (N / 10^9 % 10 = 7 ∨ (N / 10^9 % 10 = 8 ∧ 0 ∉ ((Finset.range 10).image (fun i => N / 10^i % 10)))) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a292570_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4 N hlo hhi hp hc
  have hl : N / 10^9 % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rcases Nat.lt_or_ge (N / 10^9 % 10) 7 with h | h
  · exact h1 N hlo hhi hp ⟨hc, by omega⟩
  · by_cases h9 : N / 10^9 % 10 = 9
    · exact h2 N hlo hhi hp ⟨hc, h9⟩
    · by_cases h8 : N / 10^9 % 10 = 8
      · by_cases h0 : 0 ∈ ((Finset.range 10).image (fun i => N / 10^i % 10))
        · exact h3 N hlo hhi hp ⟨hc, h8, h0⟩
        · exact h4 N hlo hhi hp ⟨hc, Or.inr ⟨h8, h0⟩⟩
      · exact h4 N hlo hhi hp ⟨hc, Or.inl (by omega)⟩

end OMA.R_oeis_a292570_R1_H2_R2_H3_R1
