import Mathlib

/-!
# Discriminant and c_4 of Y^2 + 3cXY + aY = X^3 when a + b = c^3

Source: https://mathoverflow.net/questions/485632 ("About the ramification of field extension to
obtain semi-stable elliptic curve"), question body: "Let a, b, c be non-zero coprime integers
such that a + b = c^3 and define E : Y^2 + 3cXY + aY = X^3. ... we have Δ(E) = 27 a^3 b,
c_4(E) = 9c(a + 9b), j(E) = 27c^3(a+9b)^3/(a^3 b). Hence we can see that E is semi-stable at v_p
for p ≠ 3."

Stated here, for integers a, b, c with a + b = c^3 and a, b coprime (`IsCoprime a b`; then c is
coprime to both), for the Mathlib `WeierstrassCurve ℤ` with a₁ = 3c, a₂ = 0, a₃ = a,
a₄ = a₆ = 0:
1. Δ = 27 a^3 b;
2. c₄ = 9c(a + 9b);
3. j = c₄^3/Δ equals 27c^3(a+9b)^3/(a^3 b) in ℚ (for a, b ≠ 0);
4. the arithmetic fact behind semistability away from 3: no prime p ≠ 3 divides both Δ and c₄
   (so at p ≠ 3 the model is minimal with good or multiplicative reduction).

Credit: @yhay81

Not stated: the reduction types themselves (Tate's algorithm), and the question's ask about
extensions F with bounded discriminant making E semistable at 3.
-/

namespace OMA.S_mo_485632

/-- E : Y^2 + 3cXY + aY = X^3. -/
def E (a c : ℤ) : WeierstrassCurve ℤ := ⟨3 * c, 0, a, 0, 0⟩

theorem main :
    ∀ a b c : ℤ, a + b = c ^ 3 → IsCoprime a b →
      (E a c).Δ = 27 * a ^ 3 * b ∧ (E a c).c₄ = 9 * c * (a + 9 * b) ∧
      (a ≠ 0 → b ≠ 0 → ((E a c).c₄ : ℚ) ^ 3 / ((E a c).Δ : ℚ) =
        27 * (c : ℚ) ^ 3 * (a + 9 * b) ^ 3 / ((a : ℚ) ^ 3 * b)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 3 → ¬ ((p : ℤ) ∣ (E a c).Δ ∧ (p : ℤ) ∣ (E a c).c₄) := by
  sorry

end OMA.S_mo_485632
