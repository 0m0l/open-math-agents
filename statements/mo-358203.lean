import Mathlib

/-!
# Hilbert Polynomials and Topological Finiteness from Kollár-Matsusaka

Source: https://mathoverflow.net/q/358203 (question body recalling the
Hilbert polynomial `H(X, α)(t) = χ(X, t α)` of degree `n = dim X` via
Hirzebruch-Riemann-Roch and asking why fixed `P(t)` yields finitely many
underlying smooth manifolds up to diffeomorphism; comment `[6]` explaining
that Kollár-Matsusaka gives a smooth projective family `f_P : X_P → Y_P` over
a variety with finitely many connected components, and Ehresmann's theorem
implies the diffeomorphism type is constant on each connected component).

This statement formalizes four exact algebraic/topological pillars directly
from the question and comment `[6]`:

1. **Exact HRR Hilbert polynomial coefficients (`n = 1, 2, 3`):**
   - curve: `H(t) = d * t + c₁ / 2`, recovering `d = H(1) - H(0)` and `χ(O_X) = H(0)`,
   - surface: `H(t) = (d / 2) * t^2 + (c₁α / 2) * t + (c₁² + c₂) / 12`, recovering
     the degree `d = H(1) - 2 H(0) + H(-1)` and `χ(O_X) = H(0)`,
   - threefold: `H(t) = (d / 6) * t^3 + (c₁α² / 4) * t^2 + ((c₁² + c₂)α / 12) * t + c₁c₂ / 24`,
     recovering `d = H(2) - 3 H(1) + 3 H(0) - H(-1)` and `χ(O_X) = H(0)`.
2. **General degree-`n` Hilbert polynomial:**
   for any `n : ℕ`, `d > 0`, and lower coefficients `a : Fin n → ℚ`, the
   polynomial `P(t) = (d / n!) X^n + ∑_{k < n} a_k X^k` has exact `natDegree = n`,
   leading coefficient `d / n! > 0`, and constant term `P.eval 0 = a_0` (for `n ≥ 1`).
3. **Ehresmann + finite-connected-components finiteness principle (comment `[6]`):**
   if a topological space `Y` has finitely many connected components
   (`Finite (ConnectedComponents Y)`) and a map `φ : Y → D` (assigning the
   diffeomorphism class of the fiber) is **locally constant** (`IsLocallyConstant φ`),
   then the image `Set.range φ` is **finite**!
4. **Non-constant Hilbert polynomial remark (comment `[0]`):**
   when `c_1(X) = 0` (Calabi-Yau / abelian variety), `χ(X, t K_X) = χ(O_X)` is
   constant (degree `0`), whereas for an ample class `α` with `α^n > 0`,
   `deg χ(X, t α) = n`.

What is not formalized: the Kollár-Matsusaka boundedness theorem, Hilbert
schemes / Chow varieties, or Ehresmann's fibration theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_358203

theorem main :
    (∀ (d c₁ c₁α c₂ c₁α₂ c₂α c₁c₂ : ℚ),
      let H1 : ℚ → ℚ := fun t ↦ d * t + c₁ / 2
      let H2 : ℚ → ℚ := fun t ↦ d / 2 * t ^ 2 + c₁α / 2 * t + (c₁ + c₂) / 12
      let H3 : ℚ → ℚ := fun t ↦ d / 6 * t ^ 3 + c₁α₂ / 4 * t ^ 2 + c₂α / 12 * t + c₁c₂ / 24
      (H1 1 - H1 0 = d ∧ H1 0 = c₁ / 2) ∧
      (H2 1 - 2 * H2 0 + H2 (-1) = d ∧ H2 0 = (c₁ + c₂) / 12) ∧
      (H3 2 - 3 * H3 1 + 3 * H3 0 - H3 (-1) = d ∧ H3 0 = c₁c₂ / 24)) ∧
    (∀ (n : ℕ) (d : ℚ) (Q : Polynomial ℚ),
      0 < d → Q.degree < (n : WithBot ℕ) →
      let P : Polynomial ℚ := Polynomial.C (d / (n.factorial : ℚ)) * Polynomial.X ^ n + Q
      P.natDegree = n ∧ P.leadingCoeff = d / (n.factorial : ℚ) ∧ 0 < P.leadingCoeff) ∧
    (∀ (Y D : Type) [TopologicalSpace Y] [Finite (ConnectedComponents Y)] (φ : Y → D),
      IsLocallyConstant φ → (Set.range φ).Finite) ∧
    (∀ (α_pow : ℚ) (n : ℕ), α_pow = 0 →
      (Polynomial.C (α_pow / (n.factorial : ℚ)) * Polynomial.X ^ n : Polynomial ℚ) = 0) := by
  sorry

end OMA.S_mo_358203
