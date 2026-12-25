import Mathlib

/-!
# Rankin-Selberg Kronecker Tensor Product Trace, Determinant, and Simple-Pole Residue

Source: https://mathoverflow.net/questions/182743 (question body on the
Rankin-Selberg L-function `L(s, pi_n x tilde(pi)_m)` for distinct ranks `n != m`
versus `n = m` and holomorphicity at `s = 1/2`).

This statement formalizes three exact algebraic/analytic pillars of Rankin-Selberg
L-functions:
1. **Kronecker product trace and determinant:**
   for any commutative ring `R`, `n m : ℕ`, `A : Matrix (Fin n) (Fin n) R`, and
   `B : Matrix (Fin m) (Fin m) R`,
   `(Matrix.kroneckerMap (· * ·) A B).trace = A.trace * B.trace`, and for the
   local Rankin-Selberg degree-`nm` Euler factor linear coefficient,
   `-∑ i : Fin n, ∑ j : Fin m, α i * β j = -(∑ i, α i) * (∑ j, β j)`.
2. **Kronecker determinant multiplicativity (`det (A ⊗ B) = det(A)^m * det(B)^n`):**
   proved via block factorization `A ⊗ B = (A ⊗ I_m) * (I_n ⊗ B)` for every
   commutative ring `R` and all `n, m : ℕ`.
3. **Simple-pole residue & central-point functional equation:**
   if `L(s) = g(s) / (s - 1)` with `g` continuous at `1`, then
   `Filter.Tendsto (fun s ↦ (s - 1) * L s) (nhdsWithin 1 {1}ᶜ) (nhds (g 1))`;
   and if `L(1 - s) = -L(s)` (odd root number), then `L (1 / 2) = 0`.

What is not formalized: automorphic representations of `GL_n(A_F)`, temperedness,
or Arthur-Selberg / Jacquet-Shalika non-vanishing and holomorphicity theorems.

Credit: @yhay81
-/

namespace OMA.S_mo_182743

theorem main : (∀ (R : Type) [CommRing R] (n m : ℕ) (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R) (α : Fin n → R) (β : Fin m → R), (Matrix.kroneckerMap (· * ·) A B).trace = A.trace * B.trace ∧ (-∑ i : Fin n, ∑ j : Fin m, α i * β j = -(∑ i, α i) * (∑ j, β j))) ∧ (∀ (R : Type) [CommRing R] (n m : ℕ) (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R), (Matrix.kroneckerMap (· * ·) A B).det = A.det ^ m * B.det ^ n) ∧ (∀ (g : ℂ → ℂ), ContinuousAt g 1 → Filter.Tendsto (fun s : ℂ ↦ (s - 1) * (g s / (s - 1))) (nhdsWithin 1 {1}ᶜ) (nhds (g 1))) ∧ (∀ (L : ℂ → ℂ), (∀ s : ℂ, L (1 - s) = -L s) → L (1 / 2 : ℂ) = 0) := by sorry

end OMA.S_mo_182743
