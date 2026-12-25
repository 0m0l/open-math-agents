import Mathlib

/-!
# CM Endomorphism Rigidity, Complex Matrix Commutant, and Quadratic Discriminant Parity

Source: https://mathoverflow.net/questions/304118 (comments on CM elliptic curves,
tangent-space rigidity of endomorphisms, and quadratic character parity in the
Chowla-Selberg / stable Faltings height formula).

This statement formalizes three exact algebraic/arithmetic cores:
1. **Complex structure commutant in `M_2(ℝ)`:**
   for `J = !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ`, we have `J ^ 2 = -1`,
   and a matrix `A : Matrix (Fin 2) (Fin 2) ℝ` commutes with `J` iff
   `A = !![a, -b; b, a]` for some `a, b : ℝ` (giving an injective ring
   homomorphism `ℂ →+* Matrix (Fin 2) (Fin 2) ℝ` sending `i ↦ J`).
2. **CM field embedding & tangent-space rigidity:**
   if `K` is a field and `EndE` is a ring with an injective ring homomorphism
   `t : EndE →+* ℂ` (action on the 1-dimensional tangent space), then any ring
   homomorphism `i : K →+* EndE` is injective, and any two endomorphisms with
   the same tangent-space scalar are equal.
3. **Quadratic discriminant character parity:**
   for every odd prime `p` and integer `D` with `¬ ((p : ℤ) ∣ D)`, the Legendre
   symbol satisfies `legendreSym p D = 1 ∨ legendreSym p D = -1` and
   `legendreSym p D = 1 ↔ IsSquare (D : ZMod p)`.

What is not formalized: Neron models, bad reduction classification for general
dimension `g`, or the Chowla-Selberg formula.

Credit: @yhay81
-/

namespace OMA.S_mo_304118

theorem main : (let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]; J ^ 2 = -1 ∧ (∀ A : Matrix (Fin 2) (Fin 2) ℝ, J * A = A * J ↔ A 0 0 = A 1 1 ∧ A 0 1 = -A 1 0) ∧ ∃ φ : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ, Function.Injective φ ∧ φ Complex.I = J) ∧ (∀ (K EndE : Type) [Field K] [Ring EndE] [Nontrivial EndE] (t : EndE →+* ℂ) (i : K →+* EndE), Function.Injective t → Function.Injective i ∧ ∀ f g : EndE, t f = t g → f = g) ∧ (∀ (p : ℕ) [Fact p.Prime] (D : ℤ), p ≠ 2 → ¬ ((p : ℤ) ∣ D) → (legendreSym p D = 1 ∨ legendreSym p D = -1) ∧ (legendreSym p D = 1 ↔ IsSquare (D : ZMod p))) := by sorry

end OMA.S_mo_304118
