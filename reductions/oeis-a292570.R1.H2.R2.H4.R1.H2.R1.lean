import OMAReductions.R_oeis_a292570_R1_H2_R2_H4_R1
import Mathlib

-- Reduction oeis-a292570.R1.H2.R2.H4.R1.H2.R1 of step oeis-a292570.R1.H2.R2.H4.R1.H2
-- Credit: @thijsmissiaen
-- Splits the 360 (R, l) cases of card=8 into 4 balanced buckets of 90 cases each
-- by (l + 3 * sum R) mod 4, so every child certificate fits well under 512 KiB.

namespace OMA.R_oeis_a292570_R1_H2_R2_H4_R1_H2_R1

open OMA.S_oeis_a292570

def H1 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    (((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 8) →
    ((N / 10 ^ 9 % 10 + 3 * ∑ d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10), d) % 4 = 0) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

def H2 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    (((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 8) →
    ((N / 10 ^ 9 % 10 + 3 * ∑ d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10), d) % 4 = 1) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

def H3 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    (((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 8) →
    ((N / 10 ^ 9 % 10 + 3 * ∑ d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10), d) % 4 = 2) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

def H4 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    (((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 8) →
    ((N / 10 ^ 9 % 10 + 3 * ∑ d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10), d) % 4 = 3) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a292570_R1_H2_R2_H4_R1.H2 := by
  intro h1 h2 h3 h4 N hN hBound hp hCard
  have hlt : (N / 10 ^ 9 % 10 + 3 * ∑ d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10), d) % 4 < 4 :=
    Nat.mod_lt _ (by norm_num)
  by_cases r0 : (N / 10 ^ 9 % 10 + 3 * ∑ d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10), d) % 4 = 0
  · exact h1 N hN hBound hp hCard r0
  by_cases r1 : (N / 10 ^ 9 % 10 + 3 * ∑ d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10), d) % 4 = 1
  · exact h2 N hN hBound hp hCard r1
  by_cases r2 : (N / 10 ^ 9 % 10 + 3 * ∑ d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10), d) % 4 = 2
  · exact h3 N hN hBound hp hCard r2
  exact h4 N hN hBound hp hCard (by omega)

end OMA.R_oeis_a292570_R1_H2_R2_H4_R1_H2_R1
