import OMAReductions.R_oeis_a110077_R1

namespace OMA.R_oeis_a110077_R1_H2_R1

/-- Positive-2-exponent parity and odd-prime sieve on `(2^a * 5^b - 1)` for `a + b ≥ 35`: `a = 0` is always composite (even `5^b - 1 > 2`), while for `1 ≤ a`, `2^a * 5^b - 1` is odd and prime whenever no odd prime `q ≥ 3` with `q^2 ≤ 2^a * 5^b - 1` divides it. -/
def H1 : Prop :=
  ∀ a b : ℕ, 35 ≤ a + b → 1 ≤ a →
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ^ 2 ≤ 2 ^ a * 5 ^ b - 1 → ¬ q ∣ 2 ^ a * 5 ^ b - 1) →
    (2 ^ a * 5 ^ b - 1).Prime

/-- Balanced cone peel for `69 ≤ X + Y` restricted to `1 ≤ a ≤ X` and odd-prime trial division `3 ≤ q ≤ √(2^a * 5^b - 1)`. -/
def H2 : Prop :=
  ∀ X Y : ℕ, 3 * X ≤ 4 * Y → 3 * Y ≤ 4 * X → 69 ≤ X + Y →
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ X ∧ b ≤ Y ∧
      (∀ q : ℕ, q.Prime → 3 ≤ q → q ^ 2 ≤ 2 ^ a * 5 ^ b - 1 → ¬ q ∣ 2 ^ a * 5 ^ b - 1) ∧
      X + Y < 2 * (a + b) ∧
      16 ≤ (X - a) + (Y - b) ∧
      3 * (X - a) ≤ 4 * (Y - b) ∧
      3 * (Y - b) ≤ 4 * (X - a)

theorem main : H1 → H2 → OMA.R_oeis_a110077_R1.H2 := by
  intro h1 h2 X Y hc1 hc2 h69
  obtain ⟨a, b, ha1, haX, hbY, hsieve, htop, hrem16, hc1', hc2'⟩ := h2 X Y hc1 hc2 h69
  exact ⟨a, b, haX, hbY, h1 a b (by omega) ha1 hsieve, htop, hrem16, hc1', hc2'⟩

end OMA.R_oeis_a110077_R1_H2_R1
