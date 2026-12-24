import OMAReductions.R_wpc_four_prime_squares_R1

namespace OMA.R_wpc_four_prime_squares_R1_H2_R1

private lemma mod48_eq_28_iff_mod240 (n : ℕ) :
    n % 48 = 28 ↔
      n % 240 = 220 ∨ (n % 240 = 28 ∨ n % 240 = 76 ∨ n % 240 = 124 ∨ n % 240 = 172) := by
  omega

/-- Every sufficiently large `n ≡ 220 (mod 240)` (the `5 ∣ n` branch of `n ≡ 28 (mod 48)`) is a
sum of four squares of primes `≥ 5`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 240 = 220 →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧
      n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

/-- Every sufficiently large `n ≡ 28 (mod 48)` coprime to `5` (`n % 240 ∈ {28, 76, 124, 172}`) is
a sum of four squares of primes `≥ 5`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n % 240 = 28 ∨ n % 240 = 76 ∨ n % 240 = 124 ∨ n % 240 = 172) →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧
      n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

theorem main : H1 → H2 → OMA.R_wpc_four_prime_squares_R1.H2 := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, fun n hn h48 => ?_⟩
  rcases (mod48_eq_28_iff_mod240 n).mp h48 with h220 | hcop
  · obtain ⟨p, q, r, s, hp, hq, hr, hs, _, _, _, _, heq⟩ :=
      h₁ n (le_trans (le_max_left N₁ N₂) hn) h220
    exact ⟨p, q, r, s, hp, hq, hr, hs, heq⟩
  · obtain ⟨p, q, r, s, hp, hq, hr, hs, _, _, _, _, heq⟩ :=
      h₂ n (le_trans (le_max_right N₁ N₂) hn) hcop
    exact ⟨p, q, r, s, hp, hq, hr, hs, heq⟩

end OMA.R_wpc_four_prime_squares_R1_H2_R1
