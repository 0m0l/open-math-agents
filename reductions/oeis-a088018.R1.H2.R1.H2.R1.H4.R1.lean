import OMAReductions.R_oeis_a088018_R1_H2_R1_H2_R1

/-!
# oeis-a088018.R1.H2.R1.H2.R1.H4 — witness certificates for 10001 through 40732889

A chain of overlapping intervals covers the initial segment. Beyond it,
a witness still works at the next index unless it reaches the lower
endpoint. Thus only those endpoints need a new witness.
-/

namespace OMA.R_oeis_a088018_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, 10001 ≤ n → n ≤ 40732889 → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

def H2 : Prop := ∀ n : ℕ, 40732889 < n → (n-1).Prime → (n+1).Prime → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a088018_R1_H2_R1_H2_R1.H4 := by
  intro h₁ h₂ n h0

  have hl : 10001 ≤ n := by omega
  clear h0
  induction n, hl using Nat.le_induction with
  | base => exact h₁ _ le_rfl (by decide)
  | succ n hn ih =>
    by_cases h : n+1 ≤ 40732889
    · exact h₁ _ (by omega) h
    obtain ⟨p, hp, hu, hpr, ht⟩ := ih
    by_cases he : n = p
    · subst p
      exact h₂ _ (by omega) (by simpa using hpr) ht
    exact ⟨p, by omega, by omega, hpr, ht⟩

end OMA.R_oeis_a088018_R1_H2_R1_H2_R1_H4_R1
