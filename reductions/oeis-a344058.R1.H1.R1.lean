import OMAReductions.R_oeis_a344058_R1

-- Reduction oeis-a344058.R1.H1.R1 of step oeis-a344058.R1.H1
-- Credit: @Genovia35

namespace OMA.R_oeis_a344058_R1_H1_R1

/-- Known (Fermat/Euler for the form a^2+3b^2): a number that is 1 mod 4 and has every
prime factor congruent to 2 mod 3 to an even power is of the form u^2 + 12 r^2. -/
def H1 : Prop := ∀ N : ℕ, N % 4 = 1 →
  (∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p N)) →
  ∃ u r : ℕ, N = u^2 + 12*r^2

/-- Open core: for every odd n > 3 some 9 n^2 - 8 (2^k)^2 is positive and has every
prime factor congruent to 2 mod 3 to an even power. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n → ∃ k : ℕ, 8*(2^k)^2 < 9*n^2 ∧
  ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p (9*n^2 - 8*(2^k)^2))

theorem main : H1 → H2 → OMA.R_oeis_a344058_R1.H1 := by
  intro h1 h2 n hn hodd
  right
  obtain ⟨k, hlt, hp⟩ := h2 n hn hodd
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by
    obtain ⟨t, rfl⟩ := hodd
    omega
  have hA : n^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases hn4 with h | h <;> simp [h]
  have hmod : (9*n^2 - 8*(2^k)^2) % 4 = 1 := by
    generalize n^2 = A at *
    generalize (2^k)^2 = B at *
    omega
  obtain ⟨u, r, e⟩ := h1 _ hmod hp
  refine ⟨k, u, r, ?_⟩
  generalize n^2 = A at *
  generalize (2^k)^2 = B at *
  generalize u^2 = U at *
  generalize r^2 = R at *
  omega

end OMA.R_oeis_a344058_R1_H1_R1
