import Mathlib

/-!
# Ramanujan's ternary quadratic forms and genus obstruction

Source: https://mathoverflow.net/questions/426632
Question body and comment on the genus of the two ternary quadratic forms
`φ₁(x, y, z) = x^2 + y^2 + 10 z^2` and
`φ₂(x, y, z) = 2 x^2 + 2 y^2 + 3 z^2 - 2 x z`.

## Mathematical statement formalized
For `N : ℕ`, let `R1 N` and `R2 N` denote the numbers of integer representations
`(x, y, z) ∈ ℤ^3` of `N` by `φ₁` and `φ₂`, respectively, counted inside the box
`[-N, N]^3`, and let `a N = (R1 N - R2 N) / 4`. We state:
1. Both forms are positive definite, have symmetric integral Gram matrices of
   determinant `10`, and every integer solution `(x, y, z) ∈ ℤ^3` to
   `φᵢ(x, y, z) = N` lies in `[-N, N]^3` (so `R1 N` and `R2 N` count all
   integer representations).
2. For every `N : ℕ`, `4 ∣ ((R1 N : ℤ) - (R2 N : ℤ))`, so every coefficient
   `a N` of the difference series `f(z) = ∑ a(n) q^n` is an integer, with
   `a 0 = 0`.
3. Every positive integer of the form `4^k (16 m + 6)` (`k, m : ℕ`) is
   represented by neither `φ₁` nor `φ₂` over `ℤ`, hence
   `R1 (4^k (16 m + 6)) = 0`, `R2 (4^k (16 m + 6)) = 0`, and
   `a (4^k (16 m + 6)) = 0`.
4. For every `q : ℂ` with `‖q‖ < 1`, the Fourier series
   `∑ n, (a n : ℂ) * q^n` converges absolutely.

## Conventions
- `gram1` and `gram2` are the `3 × 3` symmetric integer matrices representing
  `φ₁` and `φ₂` as `vᵀ G v`.
- `R1`, `R2` are cardinalities of filtered `Finset` boxes `[-N, N]^3`.

## What is not formalized
We do not formalize modularity of `f` of weight `3/2`, the Shimura
correspondence to a weight `2` modular form `F`, Waldspurger's formula relating
`a(n)^2` to `L(1/2, F × χ_{-40n})`, the implication from the Lindelöf hypothesis
to Ramanujan-type bounds, or that every eligible integer not of the form
`4^k (16 m + 6)` is represented by at least one of `φ₁, φ₂`.

Credit: @yhay81
-/

namespace OMA.S_mo_426632

def phi1 (x y z : ℤ) : ℤ :=
  x ^ 2 + y ^ 2 + 10 * z ^ 2

def phi2 (x y z : ℤ) : ℤ :=
  2 * x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 - 2 * x * z

def gram1 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 10]]

def gram2 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![2, 0, -1], ![0, 2, 0], ![-1, 0, 3]]

noncomputable def box (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N)

noncomputable def R1 (N : ℕ) : ℕ :=
  ((box N).filter fun t ↦ phi1 t.1 t.2.1 t.2.2 = (N : ℤ)).card

noncomputable def R2 (N : ℕ) : ℕ :=
  ((box N).filter fun t ↦ phi2 t.1 t.2.1 t.2.2 = (N : ℤ)).card

noncomputable def a (N : ℕ) : ℚ :=
  ((R1 N : ℚ) - (R2 N : ℚ)) / 4

theorem main :
    (∀ x y z : ℤ, 0 ≤ phi1 x y z ∧ (phi1 x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0)) ∧
    (∀ x y z : ℤ, 0 ≤ phi2 x y z ∧ (phi2 x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0)) ∧
    (gram1.det = 10 ∧ gram2.det = 10) ∧
    (∀ (N : ℕ) (x y z : ℤ), phi1 x y z = (N : ℤ) → (x, y, z) ∈ box N) ∧
    (∀ (N : ℕ) (x y z : ℤ), phi2 x y z = (N : ℤ) → (x, y, z) ∈ box N) ∧
    (∀ N : ℕ, ∃ m : ℤ, a N = (m : ℚ)) ∧
    a 0 = 0 ∧
    (∀ (k m : ℕ),
      (∀ x y z : ℤ, phi1 x y z ≠ (4 ^ k * (16 * m + 6) : ℤ)) ∧
      (∀ x y z : ℤ, phi2 x y z ≠ (4 ^ k * (16 * m + 6) : ℤ)) ∧
      R1 (4 ^ k * (16 * m + 6)) = 0 ∧
      R2 (4 ^ k * (16 * m + 6)) = 0 ∧
      a (4 ^ k * (16 * m + 6)) = 0) ∧
    (∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖((a n : ℚ) : ℂ) * q ^ n‖) := by
  sorry

end OMA.S_mo_426632
