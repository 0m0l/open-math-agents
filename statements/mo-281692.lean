import Mathlib

/-!
# Brill-Noether dimensions for collinear divisors on smooth plane curves

Source: https://mathoverflow.net/questions/281692 (question body computing
`h^0(C, D) = 1 + n - g + h^0(C, (d-3)H - D)` for a smooth plane curve `C` of
degree `d` and comparing `C(d-1-q, 2) - r` with `C(d-2-q, 2)` for `n = qd + r`).

## Formalized claims

1. Homogeneous plane forms `homForms K m` (degree-`m` homogeneous polynomials
   in `K[X_0, X_1, X_2]`):
   - Exact dimension `Module.finrank K (homForms K m) = Nat.choose (m + 2) 2`
     (matching `(m + 1)(m + 2) / 2`).
   - Exact divisibility / Bezout theorem for a line `X_2 = 0`: if `F in homForms K m`
     vanishes at `m + 1` distinct affine points `[1 : t_j : 0]` on the line
     `X_2 = 0`, then `X_2 | F`.
   - Exact dimension of the space `vanishOnLine K m t` of degree-`m` forms
     vanishing at `r` distinct points `[1 : t_j : 0]` on the line `X_2 = 0`:
     `Nat.choose (m + 2) 2 - r` if `r <= m + 1`, and `Nat.choose m 2`? More
     precisely `Nat.choose (m + 1) 2` if `m + 1 <= r` (agreeing at `r = m + 1`).
     (Wait: `dim homForms K (m - 1) = Nat.choose (m + 1) 2` for `m >= 1`, and `0`
     for `m = 0`.)
2. Exact phase transition and Riemann-Roch formula for `q` lines plus `r`
   collinear points on a smooth degree-`d` plane curve (`g = (d-1)(d-2)/2`):
   - `C(d-1-q, 2) - C(d-2-q, 2) = d - 2 - q` for `q + 3 <= d`, so
     `C(d-2-q, 2) >= C(d-1-q, 2) - r` iff `r >= d - 2 - q`.
   - For `q + 3 <= d` and `r <= d - 2 - q`:
     `1 + (q*d + r) - g + (C(d-1-q, 2) - r) = C(q + 2, 2)`.
   - For `q + 4 <= d` and `d - 2 - q <= r < d`:
     `1 + (q*d + r) - g + C(d-2-q, 2) = C(q + 2, 2) + (r - (d - 2 - q))`.
   - For `d = 5, n = 4` (`q = 0, r = 4`), `C(3, 2) = 3 > 2 = C(4, 2) - 4`, giving
     the `g^1_4` (`h^0 = 2`) from 4 collinear points on a smooth plane quintic;
     and Clifford's bound `2 * (h^0 - 1) <= n` holds for all `d >= 4`,
     `0 <= q <= d - 3`, `0 <= r < d`.

## What is not formalized

The global optimality claim that no divisor `D in Pic^n(C)` achieves a strictly
larger `h^0(C, D)` than this collinear configuration (Noether / Coppens-Martens
theorem for smooth plane curves), and the sheaf-cohomological adjunction
isomorphism on `C subset P^2`, are not formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_281692

noncomputable def homForms (K : Type) [Field K] (m : ℕ) :
    Submodule K (MvPolynomial (Fin 3) K) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) K m

noncomputable def lineEval (K : Type) [Field K] {r : ℕ} (t : Fin r → K)
    (m : ℕ) : homForms K m →ₗ[K] (Fin r → K) where
  toFun F j := MvPolynomial.eval ![1, t j, 0] F.1
  map_add' F G := by funext j; simp
  map_smul' c F := by funext j; simp

def planeGenus (d : ℕ) : ℕ := (d - 1) * (d - 2) / 2

def maxCollinearH0 (d q r : ℕ) : ℕ :=
  if r ≤ d - 2 - q then Nat.choose (q + 2) 2
  else Nat.choose (q + 2) 2 + (r - (d - 2 - q))

theorem main : (∀ (K : Type) [Field K] (m : ℕ), Module.finrank K (homForms K m) = Nat.choose (m + 2) 2) ∧ (∀ (K : Type) [Field K] (m r : ℕ) (t : Fin r → K), Function.Injective t → m + 1 ≤ r → ∀ F : homForms K m, lineEval K t m F = 0 → (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K) ∣ F.1) ∧ (∀ (K : Type) [Field K] (m r : ℕ) (t : Fin r → K), Function.Injective t → (r ≤ m + 1 → Module.finrank K (LinearMap.ker (lineEval K t m)) = Nat.choose (m + 2) 2 - r) ∧ (m + 1 ≤ r → Module.finrank K (LinearMap.ker (lineEval K t m)) = if m = 0 then 0 else Nat.choose (m + 1) 2)) ∧ (∀ d q r : ℕ, q + 3 ≤ d → Nat.choose (d - 1 - q) 2 = Nat.choose (d - 2 - q) 2 + (d - 2 - q) ∧ (Nat.choose (d - 1 - q) 2 - r ≤ Nat.choose (d - 2 - q) 2 ↔ d - 2 - q ≤ r)) ∧ (∀ d q r : ℕ, q + 3 ≤ d → r ≤ d - 2 - q → 1 + (q * d + r) + (Nat.choose (d - 1 - q) 2 - r) = planeGenus d + Nat.choose (q + 2) 2) ∧ (∀ d q r : ℕ, q + 4 ≤ d → d - 2 - q ≤ r → r < d → 1 + (q * d + r) + Nat.choose (d - 2 - q) 2 = planeGenus d + (Nat.choose (q + 2) 2 + (r - (d - 2 - q)))) ∧ (planeGenus 5 = 6 ∧ Nat.choose 4 2 - 4 = 2 ∧ Nat.choose 3 2 = 3 ∧ maxCollinearH0 5 0 4 = 2 ∧ maxCollinearH0 5 1 0 = 3) ∧ (∀ d q r : ℕ, 4 ≤ d → q + 3 ≤ d → r < d → q * d + r ≤ 2 * planeGenus d - 2 → 2 * (maxCollinearH0 d q r - 1) ≤ q * d + r) := by sorry

end OMA.S_mo_281692
