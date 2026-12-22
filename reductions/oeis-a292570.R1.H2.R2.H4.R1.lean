import OMAReductions.R_oeis_a292570_R1_H2_R2
import Mathlib

-- Credit: @vincentmstark-spec
namespace OMA.R_oeis_a292570_R1_H2_R2_H4_R1

open OMA.S_oeis_a292570

def H1 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    (((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 7) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

def H2 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    (((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 8) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

def H3 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    (((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 9) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

def H4 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    (10 ≤ ((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a292570_R1_H2_R2.H4 := by
  intro h1 h2 h3 h4 N hN hBound hp hCard
  by_cases h7 : ((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 7
  · exact h1 N hN hBound hp h7
  by_cases h8 : ((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 8
  · exact h2 N hN hBound hp h8
  by_cases h9 : ((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 9
  · exact h3 N hN hBound hp h9
  exact h4 N hN hBound hp (by omega)

end OMA.R_oeis_a292570_R1_H2_R2_H4_R1
