import OMAReductions.R_oeis_a259788_R1_H2_R1_H2_R1

/-!
# oeis-a259788.R1.H2.R1.H2.R1.H4 — witness certificates for 6501 through 52710682

A chain of overlapping intervals covers the initial segment. Beyond it,
a witness still works at the next index unless it reaches the lower
endpoint. Thus only those endpoints need a new witness.
-/

namespace OMA.R_oeis_a259788_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, 6501 ≤ n → n ≤ 52710682 → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p

def H2 : Prop := ∀ n : ℕ, 52710682 < n → OMA.S_oeis_a259788.IsSafePrime n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p

theorem main : H1 → H2 → OMA.R_oeis_a259788_R1_H2_R1_H2_R1.H4 := by
  intro h₁ h₂ n h0 h1

  have hl : 6501 ≤ n := by omega
  clear h0
  clear h1
  induction n, hl using Nat.le_induction with
  | base => exact h₁ _ le_rfl (by decide)
  | succ n hn ih =>
    by_cases h : n+1 ≤ 52710682
    · exact h₁ _ (by omega) h
    obtain ⟨p, hl, hu, hp⟩ := ih
    by_cases he : n+1 = p
    · subst p
      exact h₂ _ (by omega) hp
    exact ⟨p, by omega, by omega, hp⟩

end OMA.R_oeis_a259788_R1_H2_R1_H2_R1_H4_R1
