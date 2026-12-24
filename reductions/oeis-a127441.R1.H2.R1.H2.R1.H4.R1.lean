import OMAReductions.R_oeis_a127441_R1_H2_R1_H2_R1

/-!
# oeis-a127441.R1.H2.R1.H2.R1.H4 — witness certificates for 9001 through 41768

Each 16-bit field supplies a witness code. Lean checks the entire
representation, including all primality tests. A composite number at most
k² shares a divisor with k!, so one gcd suffices above k.
The companion proves H1. On the tail, a witness for n also works for n+1
unless it equals n+1. It therefore suffices to check prime inputs.
-/

namespace OMA.R_oeis_a127441_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, 9001 ≤ n → n ≤ 41768 → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n

def H2 : Prop := ∀ n : ℕ, 41768 < n → n.Prime → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n

theorem main : H1 → H2 → OMA.R_oeis_a127441_R1_H2_R1_H2_R1.H4 := by
  intro h₁ h₂ n h0

  have hl : 9001 ≤ n := by omega
  clear h0
  induction n, hl using Nat.le_induction with
  | base => exact h₁ _ le_rfl (by decide)
  | succ n hn ih =>
    by_cases h : n+1 ≤ 41768
    · exact h₁ _ (by omega) h
    obtain ⟨p, hp, hl, hu⟩ := ih
    by_cases he : n+1 = p
    · subst p
      exact h₂ _ (by omega) hp
    refine ⟨p, hp, by omega, le_trans ?_ (Nat.le_succ_of_le hu)⟩
    exact Nat.pow_le_pow_left (by omega) _

end OMA.R_oeis_a127441_R1_H2_R1_H2_R1_H4_R1
