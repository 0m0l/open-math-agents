import OMAReductions.R_oeis_a227899_R1_H2_R1

-- Reduction oeis-a227899.R1.H2.R1.H2.R1 of step oeis-a227899.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a227899_R1_H2_R1_H2_R1

private def squareSum (n p : ℕ) : ℕ :=
  n ^ 2 + (n - p) ^ 2

/-- Simultaneous prime values with the first prime in a fixed progression
    and with positive difference between `n` and that prime. -/
private def progression (n a : ℕ) : Prop :=
  ∃ k d : ℕ, n = 10 * k + a + (d + 1) ∧
    (10 * k + a).Prime ∧ (30 * k + (3 * a - 4)).Prime ∧
    (n ^ 2 + (d + 1) ^ 2).Prime

def H1 : Prop :=
  ∀ n : ℕ, 1254 < n → n % 5 = 0 → ¬ (squareSum n 3).Prime →
    progression n 7 ∨ progression n 9 ∨ progression n 11

def H2 : Prop :=
  ∀ n : ℕ, 1254 < n → (n % 5 = 1 ∨ n % 5 = 2) →
    ¬ (squareSum n 5).Prime →
    progression n 7 ∨ (n % 5 = 1 ∧ progression n 11) ∨
      (n % 5 = 2 ∧ progression n 9)

def H3 : Prop :=
  ∀ n : ℕ, 1254 < n → n % 5 = 3 →
    ¬ (squareSum n 3).Prime → ¬ (squareSum n 5).Prime →
    progression n 11

def H4 : Prop :=
  ∀ n : ℕ, 1254 < n → n % 5 = 4 →
    ¬ (squareSum n 3).Prime → ¬ (squareSum n 5).Prime →
    progression n 9

private theorem progression_witness {n a : ℕ} (ha : 2 ≤ a)
    (h : progression n a) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧ (squareSum n p).Prime := by
  obtain ⟨k, d, hn, hp, hlinear, hquad⟩ := h
  have hdiff : n - (10 * k + a) = d + 1 := by omega
  have heq : 3 * (10 * k + a) - 4 = 30 * k + (3 * a - 4) := by omega
  exact ⟨10 * k + a, hp, by omega, heq ▸ hlinear, by simpa [squareSum, hdiff] using hquad⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a227899_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n _ hn
  by_cases hp3 : (squareSum n 3).Prime
  · exact ⟨3, by decide, by omega, by decide, hp3⟩
  by_cases hp5 : (squareSum n 5).Prime
  · exact ⟨5, by decide, by omega, by decide, hp5⟩
  have hr : n % 5 = 0 ∨ (n % 5 = 1 ∨ n % 5 = 2) ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    omega
  rcases hr with h0 | h12 | h3r | h4r
  · rcases h1 n hn h0 hp3 with h7 | h9 | h11
    · exact progression_witness (a := 7) (by decide) h7
    · exact progression_witness (a := 9) (by decide) h9
    · exact progression_witness (a := 11) (by decide) h11
  · rcases h2 n hn h12 hp5 with h7 | ⟨_, h11⟩ | ⟨_, h9⟩
    · exact progression_witness (a := 7) (by decide) h7
    · exact progression_witness (a := 11) (by decide) h11
    · exact progression_witness (a := 9) (by decide) h9
  · exact progression_witness (a := 11) (by decide) (h3 n hn h3r hp3 hp5)
  · exact progression_witness (a := 9) (by decide) (h4 n hn h4r hp3 hp5)

end OMA.R_oeis_a227899_R1_H2_R1_H2_R1
