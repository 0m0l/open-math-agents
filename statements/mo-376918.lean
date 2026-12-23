import Mathlib

/-!
# Spectral decomposition of x versus the operator L_x in a Euclidean Jordan algebra
Source: https://mathoverflow.net/questions/376918

The asker wants to know how the spectral decomposition `x = ∑ λ_k c_k` of an element of a Euclidean
Jordan algebra (with respect to a Jordan frame `c_1, ..., c_r`) is related to the spectral
decomposition of the self-adjoint operator `L_x`, and how Jordan frames relate to bases of `J`.

Setting: `A` is a real commutative Jordan algebra (Mathlib `IsCommJordan`) with a unit `e`,
carrying a positive definite symmetric bilinear form `B` that is associative, `B (x*y) z = B y (x*z)`
(this is exactly a Euclidean Jordan algebra; no finite dimension is needed).  Let `c : Fin r → A`
be a complete system of orthogonal idempotents (every Jordan frame is one; primitivity is not
needed) and `x = ∑ lam k • c k`.  For `i, j` call `w` a Peirce vector for `(i, j)` if
`c k * w = (δ_{ki} + δ_{kj})/2 • w` for all `k`.

The theorem states:
1. (Peirce decomposition) every `y` is a sum `∑ i, ∑ j, w i j` of Peirce vectors;
2. every Peirce vector for `(i, j)` is an eigenvector of `L_x` with eigenvalue `(lam i + lam j)/2`;
3. consequently, every eigenvalue of `L_x` has the form `(lam i + lam j)/2`.
So `L_x` is diagonalizable with eigenvalues the half-sums of the eigenvalues of `x`, and the
eigenspaces are sums of Peirce spaces of the Jordan frame.
-/

namespace OMA.S_mo_376918

theorem main : ∀ (A : Type) [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]
    [IsScalarTower ℝ A A] [IsCommJordan A] (B : LinearMap.BilinForm ℝ A),
    (∀ x y, B x y = B y x) → (∀ y, y ≠ 0 → 0 < B y y) →
    (∀ x y z : A, B (x * y) z = B y (x * z)) →
    ∀ (e : A), (∀ y, e * y = y) →
    ∀ (r : ℕ) (c : Fin r → A), (∀ k, c k * c k = c k) → (∀ i j, i ≠ j → c i * c j = 0) →
    ∑ k, c k = e →
    ∀ (lam : Fin r → ℝ) (x : A), x = ∑ k, lam k • c k →
    (∀ y : A, ∃ w : Fin r → Fin r → A, y = ∑ i, ∑ j, w i j ∧
      ∀ i j k, c k * w i j =
        (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • w i j) ∧
    (∀ (i j : Fin r) (w : A),
      (∀ k, c k * w = (((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2 : ℝ) • w) →
      x * w = ((lam i + lam j) / 2) • w) ∧
    (∀ (μ : ℝ) (y : A), y ≠ 0 → x * y = μ • y → ∃ i j : Fin r, μ = (lam i + lam j) / 2) := by
  sorry

end OMA.S_mo_376918
