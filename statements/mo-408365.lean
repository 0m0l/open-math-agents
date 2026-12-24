import Mathlib

/-!
# Quantum `sl_2` Chebyshev calculus and Jones polynomials of the trefoil and figure-eight knots

Source: https://mathoverflow.net/questions/408365
Where the claims appear:
- Question body: discusses the Reshetikhin-Turaev invariants associated to the irreducible
  representations `V_1` (`dim 2`, ordinary Jones polynomial) and `V_n` (`dim n + 1`, colored
  Jones polynomial) of the quantum group `U_q(sl_2)`, and asks about the relative strength of
  `V_n` invariants across colors.

This formalization establishes the exact algebraic foundation of the colored Jones invariants
coming from `U_q(sl_2)` representations `V_n`:
1. Chebyshev polynomials of the second kind `S_n : Polynomial ℤ` (`S_0 = 1`, `S_1 = X`,
   `S_{n+2} = X S_{n+1} - S_n`), which govern the cabling decomposition of `V_n` in the
   representation ring `Rep(U_q(sl_2))`:
   - Exact degree and monicity: `S_n.natDegree = n` and `S_n.leadingCoeff = 1` for all `n : ℕ`.
   - Exact parity: `S_n(-X) = (-1)^n S_n(X)` (distinguishing `SO(3)` even colors `V_{2m}` from
     half-integer spin colors `V_{2m+1}`).
   - Exact quantum-dimension evaluation: for every `q ∈ ℂ` with `q ≠ 0` and every `n : ℕ`,
     `(q - q⁻¹) * S_n(q + q⁻¹) = q^{n+1} - q^{-(n+1)}`, and at the classical limit `q = 1`,
     `S_n(2) = n + 1 = dim V_n` (while `S_n(-2) = (-1)^n (n + 1)`).
   - Exact Clebsch-Gordan decomposition rule for ALL `m n : ℕ`:
     `S_m * S_n = ∑ k ∈ Finset.range (min m n + 1), S_{m + n - 2 * k}`
     (in particular `S_1^2 = S_2 + S_0`, `S_2^2 = S_4 + S_2 + S_0`, `S_1 * S_2 = S_3 + S_1`).
2. Exact Laurent-polynomial Jones invariants of the right-handed trefoil `3_1`, left-handed
   trefoil `3_1^*`, and figure-eight knot `4_1`:
   - `V(3_1; t) = t + t^3 - t^4` and `V(3_1^*; t) = t^{-1} + t^{-3} - t^{-4}` satisfy
     `V(3_1; 1) = 1`, `V'(3_1; 1) = 0`, `V''(3_1; 1) = -6`, `V(3_1; -1) = -3` (determinant `3`),
     `V(3_1^*; t) = V(3_1; t⁻¹)`, and chirality `V(3_1; 2) ≠ V(3_1^*; 2)`.
   - `V(4_1; t) = t^{-2} - t^{-1} + 1 - t + t^2` satisfies `V(4_1; 1) = 1`, `V(4_1; -1) = 5`
     (determinant `5`), amphicheirality `V(4_1; t⁻¹) = V(4_1; t)` for all `t ∈ ℂ^*`, and for its
     shifted polynomial `P(t) = t^2 V(4_1; t)`, `P'(1) = 2` and `P''(1) = 8` (corresponding to
     `V'(4_1; 1) = 0` and `V''(4_1; 1) = 6`).
3. Exact root-of-unity vanishing of the quantum dimension: for `q = e^{iπ/3}` (`q^2 - q + 1 = 0`),
   `S_2(q + q⁻¹) = 0` (`[3]_q = 0`) while `S_1(q + q⁻¹) = 1` (`[2]_q = 1 ≠ 0`), showing `V_2`
   degenerates at `q = e^{iπ/3}` while `V_1` remains non-zero.

Not formalized here: constructing two non-equivalent knots with identical `V_1` (resp. `V_2`)
invariant and distinct `V_2` (resp. `V_1`) invariant, or the general relative-strength conjecture
across all colors `N`.

Credit: @yhay81
-/

namespace OMA.S_mo_408365

/-- Chebyshev polynomials of the second kind (`U_q(sl_2)` representation-ring basis `S_n`). -/
noncomputable def chebS : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * chebS (n + 1) - chebS n

/-- Jones polynomial of the right-handed trefoil `3_1`. -/
noncomputable def jonesTrefoil (t : ℂ) : ℂ :=
  t + t ^ 3 - t ^ 4

/-- Jones polynomial of the left-handed (mirror) trefoil `3_1^*`. -/
noncomputable def jonesMirrorTrefoil (t : ℂ) : ℂ :=
  t⁻¹ + t⁻¹ ^ 3 - t⁻¹ ^ 4

/-- Jones polynomial of the figure-eight knot `4_1`. -/
noncomputable def jonesFig8 (t : ℂ) : ℂ :=
  t⁻¹ ^ 2 - t⁻¹ + 1 - t + t ^ 2

/-- Formal first and second derivatives at `t = 1` of the trefoil and figure-eight Jones
polynomials (written via `Polynomial ℤ` for the polynomial parts). -/
noncomputable def polyTrefoil : Polynomial ℤ :=
  Polynomial.X + Polynomial.X ^ 3 - Polynomial.X ^ 4

/-- `t^2 * V(4_1; t) = 1 - t + t^2 - t^3 + t^4`. -/
noncomputable def polyFig8Shifted : Polynomial ℤ :=
  1 - Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4

theorem main :
    ((∀ n : ℕ, (chebS n).natDegree = n ∧ (chebS n).leadingCoeff = 1) ∧
      (∀ n : ℕ, (chebS n).comp (-Polynomial.X) = (-1 : Polynomial ℤ) ^ n * chebS n) ∧
      (∀ (n : ℕ) (q : ℂ), q ≠ 0 →
        (q - q⁻¹) * Polynomial.eval₂ (Int.castRingHom ℂ) (q + q⁻¹) (chebS n) =
          q ^ (n + 1) - (q⁻¹) ^ (n + 1)) ∧
      (∀ n : ℕ, (chebS n).eval 2 = (n : ℤ) + 1 ∧
        (chebS n).eval (-2) = (-1 : ℤ) ^ n * ((n : ℤ) + 1)) ∧
      (∀ m n : ℕ, chebS m * chebS n =
        ∑ k ∈ Finset.range (min m n + 1), chebS (m + n - 2 * k))) ∧
    ((jonesTrefoil 1 = 1 ∧ jonesTrefoil (-1) = -3 ∧
        polyTrefoil.derivative.eval 1 = 0 ∧
        polyTrefoil.derivative.derivative.eval 1 = -6 ∧
        (∀ t : ℂ, jonesMirrorTrefoil t = jonesTrefoil t⁻¹) ∧
        jonesTrefoil 2 ≠ jonesMirrorTrefoil 2) ∧
      (jonesFig8 1 = 1 ∧ jonesFig8 (-1) = 5 ∧
        polyFig8Shifted.derivative.eval 1 = 2 ∧
        polyFig8Shifted.derivative.derivative.eval 1 = 8 ∧
        ∀ t : ℂ, t ≠ 0 → jonesFig8 t⁻¹ = jonesFig8 t)) ∧
    (∀ q : ℂ, q ^ 2 - q + 1 = 0 →
      Polynomial.eval₂ (Int.castRingHom ℂ) (q + q⁻¹) (chebS 1) = 1 ∧
      Polynomial.eval₂ (Int.castRingHom ℂ) (q + q⁻¹) (chebS 2) = 0) := by
  sorry

end OMA.S_mo_408365
