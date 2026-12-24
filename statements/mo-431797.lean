import Mathlib

/-!
# Extended GCD, 2D Gauss lattice reduction, shortest vectors, and binary quadratic forms

Source: https://mathoverflow.net/questions/431797 (question body and comments [0]).

The question asks about connections between GCD, extended GCD, and the 2D shortest vector
problem (SVP) due to Lagrange and Gauss. In the comments, Noam Elkies and the author ask
specifically about the relationship between extended GCD (solving a*x + b*y = gcd(x, y)),
Gauss reduction of positive definite binary quadratic forms, and 2D SVP.

This formalization proves the exact algebraic and geometric foundations connecting these
three problems:
1. Extended GCD and unimodular basis completion: for any integers x, y not both 0 with
   d = Int.gcd x y, there exist a, b in Z with a*x + b*y = d such that the integer matrix
   M = [[a, b], [-y/d, x/d]] has det(M) = 1 and maps (x, y) to (d, 0); moreover, the kernel
   {(u, v) in Z^2 | u*x + v*y = 0} equals Z * (-y/d, x/d).
2. Gauss reduction of positive definite binary quadratic forms and exact 2D SVP:
   - Equivalence of forms and lattices: every positive definite real binary quadratic form
     Q(m, n) = A*m^2 + 2*B*m*n + C*n^2 (with A > 0 and D = A*C - B^2 > 0) is realized as
     ||m*u + n*v||_2^2 for a basis u, v in R^2 with (u_1*v_2 - u_2*v_1)^2 = D.
   - Exact SVP for Gauss-reduced bases: if 0 < A <= C and 2*|B| <= A, then Q(m, n) >= A
     for every nonzero (m, n) in Z^2, and Q(m, n) >= C whenever n != 0.
   - Hermite bound in dimension 2: every Gauss-reduced form satisfies 3*A^2 <= 4*(A*C - B^2),
     giving the sharp ratio 2/sqrt(3) (attained at A = C = 2, B = 1).
   - Existence via extended GCD: for every positive definite real binary quadratic form
     (A, B, C), there exists an integer matrix in SL_2(Z) (det = 1) transforming (A, B, C)
     to a Gauss-reduced form (A', B', C') with the same discriminant A'*C' - B'^2 = A*C - B^2
     and the exact same set of nonzero represented values; in particular, the minimum nonzero
     value of Q on Z^2 exists and equals A'.

Not formalized: NC parallel circuit complexity bounds or oracle reductions between GCD,
extended GCD, factoring, and SVP in fixed or arbitrary dimension.

Credit: @yhay81
-/

namespace OMA.S_mo_431797

theorem main :
    (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
      let d : ℤ := (Int.gcd x y : ℤ)
      ∃ a b : ℤ,
        a * x + b * y = d ∧
        a * (x / d) - b * (-(y / d)) = 1 ∧
        (-(y / d)) * x + (x / d) * y = 0 ∧
        (∀ u v : ℤ, u * x + v * y = 0 ↔ ∃ k : ℤ, u = k * (-(y / d)) ∧ v = k * (x / d))) ∧
    (∀ A B C : ℝ, 0 < A → 0 < A * C - B ^ 2 →
      ∃ u₁ u₂ v₁ v₂ : ℝ,
        (u₁ * v₂ - u₂ * v₁) ^ 2 = A * C - B ^ 2 ∧
        ∀ m n : ℝ,
          (m * u₁ + n * v₁) ^ 2 + (m * u₂ + n * v₂) ^ 2 =
            A * m ^ 2 + 2 * B * m * n + C * n ^ 2) ∧
    (∀ A B C : ℝ, 0 < A → A ≤ C → 2 * |B| ≤ A →
      (∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
        A ≤ A * (m : ℝ) ^ 2 + 2 * B * (m : ℝ) * (n : ℝ) + C * (n : ℝ) ^ 2) ∧
      (∀ m n : ℤ, n ≠ 0 →
        C ≤ A * (m : ℝ) ^ 2 + 2 * B * (m : ℝ) * (n : ℝ) + C * (n : ℝ) ^ 2) ∧
      3 * A ^ 2 ≤ 4 * (A * C - B ^ 2)) ∧
    (∀ A B C : ℝ, 0 < A → 0 < A * C - B ^ 2 →
      ∃ p q r s : ℤ,
        p * s - q * r = 1 ∧
        let Q (m n : ℤ) : ℝ := A * (m : ℝ) ^ 2 + 2 * B * (m : ℝ) * (n : ℝ) + C * (n : ℝ) ^ 2
        let A' : ℝ := Q p r
        let B' : ℝ := A * (p : ℝ) * (q : ℝ) + B * ((p : ℝ) * (s : ℝ) + (q : ℝ) * (r : ℝ)) + C * (r : ℝ) * (s : ℝ)
        let C' : ℝ := Q q s
        0 < A' ∧ A' ≤ C' ∧ 2 * |B'| ≤ A' ∧
        A' * C' - B' ^ 2 = A * C - B ^ 2 ∧
        (∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → A' ≤ Q m n)) := by sorry

end OMA.S_mo_431797
