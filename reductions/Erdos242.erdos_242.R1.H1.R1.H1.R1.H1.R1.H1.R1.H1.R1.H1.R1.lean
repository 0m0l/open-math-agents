import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1

/-!
# Unique Mod-840 Residue Collapse (`p ≡ 169 mod 840`), `p > 10000` Sieving, and Pure-`ℕ` Clearing

Simplifies the `p ≡ 1 (mod 7)` residual Erdős–Straus branch by:
1. Proving that `p % 7 = 1` and `(p + 4).Coprime (4 * p + 1)` collapse all six mod-840 classes
   `{1, 121, 169, 289, 361, 529}` to the single class `p % 840 = 169` (eliminating `1` via the
   common factor `5 ∣ gcd(p + 4, 4 * p + 1)` and dropping the now-redundant `p % 24 = 1` and
   `p % 7 = 1` hypotheses);
2. Ruling out all twelve candidates `p = 169 + 840 * k ≤ 10000` via primality, mod-11/13
   congruences, and `67 ∣ 4 * 5209 + 1`;
3. Clearing denominators to the pure-`ℕ` Diophantine equation
   `4 * x * y * z = p * (y * z + x * z + x * y)`.
-/

namespace OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Collapse of the six mod-840 classes to `p % 840 = 169` with `10000 < p`, together with exact
clearing of denominators for three-term Egyptian fractions. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime →
    (p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨ p % 840 = 361 ∨ p % 840 = 529) →
    (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
    (p % 13 = 1 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 5 ∨
      p % 13 = 7 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 12) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    (p + 4).Coprime (4 * p + 1) →
    p % 7 = 1 →
    p % 840 = 169 ∧ 10000 < p) ∧
  (∀ p x y z : ℕ, 0 < p → 1 ≤ x → x < y → y < z →
    4 * x * y * z = p * (y * z + x * z + x * y) →
    (4 / p : ℚ) = 1 / x + 1 / y + 1 / z)

/-- Pure-`ℕ` Erdős–Straus residual for primes `p > 10000` with `p % 840 = 169`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 840 = 169 → 10000 < p →
    (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
    (p % 13 = 1 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 5 ∨
      p % 13 = 7 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 12) →
    (∀ q : ℕ, q ∣ p + 4 → q % 4 ≠ 3) →
    (∀ q : ℕ, q ∣ 4 * p + 1 → q % 4 ≠ 3) →
    (p + 4).Coprime (4 * p + 1) →
    (∀ c d : ℕ, 0 < c → 0 < d → c ^ 2 * d ≤ 144 → ∀ q : ℕ, q ∣ 4 * c ^ 2 * d * p + 1 →
      q % (4 * c * d) = 4 * c * d - 1 → q * q = 4 * c ^ 2 * d * p + 1) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ 4 * x * y * z = p * (y * z + x * z + x * y)

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 p hp _ h840 h11 h13 hp4 h4p1 hcop htype h7
  obtain ⟨h169, hgt⟩ := h1.1 p hp h840 h11 h13 h4p1 hcop h7
  obtain ⟨x, y, z, hx, hxy, hyz, heq⟩ := h2 p hp h169 hgt h11 h13 hp4 h4p1 hcop htype
  exact ⟨x, y, z, hx, hxy, hyz, h1.2 p x y z hp.pos hx hxy hyz heq⟩

end OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
