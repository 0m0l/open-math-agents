import OMAReductions.R_mo_336352_R1

/-!
# Which positive multiples of six have a solution with `c = 2`?

Source: https://mathoverflow.net/questions/336352
Credit: @JoakimMunkhammar

Write `n = 6k`. For `c = 2`, the equation factors as
`(8a − 3)(4b − 1) = 4n² + 3 = 3(48k² + 1)`.
A divisor `d ≡ 7 (mod 8)` of this product gives `b = (d + 1)/4`;
its complementary factor `q ≡ 5 (mod 8)` gives `a = (q + 3)/8`.
The prime criterion below determines exactly when such a divisor exists.
For `k = 1`, the prime `7` supplies a solution; for `k = 2`, `193` is
prime and `1 mod 8`, so another value of `c` is needed.
-/

namespace OMA.R_mo_336352_R1_H2_R1

/-- Prime factor characterization of all solutions in the family `c = 2` at `n = 6k`. -/
def H1 : Prop :=
  ∀ k : ℕ,
    ((∃ a b : ℤ, 0 < a ∧ 0 < b ∧ ((6*k : ℕ) : ℤ)^2 = 2 * (4*a*b-a-b)-b) ↔
      ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ 48*k^2+1)

/-- Find a solution on the complementary prime factorizations. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → (∀ p : ℕ, p.Prime → p ∣ 48*k^2+1 → p % 8 = 1 ∨ p % 8 = 3) →
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ c ≠ 2 ∧
      ((6*k : ℕ) : ℤ)^2 = c * (4*a*b-a-b)-b

theorem main : H1 → H2 → OMA.R_mo_336352_R1.H2 := by
  intro h1 h2 n hn h6
  obtain ⟨k, rfl⟩ := h6
  by_cases hd : ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ 48*k^2+1
  · obtain ⟨a, b, ha, hb, h⟩ := (h1 k).2 hd
    exact ⟨a, b, 2, ha, hb, by decide, h⟩
  · have residual (p : ℕ) (hp : p.Prime) (hpdiv : p ∣ 48*k^2+1) : p % 8 = 1 ∨ p % 8 = 3 := by
      have hbad : ¬ (p % 8 = 5 ∨ p % 8 = 7) := fun h => hd ⟨p, hp, h, hpdiv⟩
      have hodd : ¬ 2 ∣ p := fun h => by have := h.trans hpdiv; omega
      omega
    obtain ⟨a, b, c, ha, hb, hc, _, h⟩ := h2 k (by omega) residual
    exact ⟨a, b, c, ha, hb, hc, h⟩

end OMA.R_mo_336352_R1_H2_R1
