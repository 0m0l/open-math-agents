import Mathlib

/-!
# Generalized Eigenfunctions of Schrodinger Operators

Source: https://mathoverflow.net/q/478524
(Question body: generalized eigenfunctions of Schrodinger operators
`P = -Delta + q(x)` on `R^n` satisfying `P phi_{lambda,omega} = lambda^2 phi_{lambda,omega}`
with `phi_{lambda,omega}(x) - e^{i lambda omega . x}` decaying.)

What is formalized here (self-contained analytic and algebraic foundations of
Scrodinger generalized eigenfunctions and 1D scattering theory):
1. Free plane waves `exp(i * lam * (omega . x))` solve `-Delta f = lam^2 f` on `R^n`
   for unit wavevectors `omega` and satisfy `|f(x)| = 1`.
2. Translation invariance, complex-conjugation reality (for real potential `q`),
   and parabolic rescaling symmetry of `P = -Delta + q`.
3. 1D Wronskian constancy for any two `C^2` solutions of `-f'' + q f = E f`, and
   exact scattering probability conservation `|R|^2 + |T|^2 = 1` for real `q, E = k^2`
   (`k != 0`).
4. 1D outgoing Helmholtz / Lippmann-Schwinger Green kernel
   `G_k(r) = (i / (2k)) * exp(i k |r|)`: even symmetry, uniform bound `1 / (2|k|)`,
   homogeneous equation `-G_k'' - k^2 G_k = 0` for `r != 0`, and unit derivative
   jump `G_k'(0^+) - G_k'(0^-) = -1`.
5. Reflectionless Poschl-Teller potential `q(x) = -2 sech^2(x)`: exact generalized
   eigenfunction `psi_k(x) = exp(i k x) (tanh x - i k)` solving `-psi_k'' + q psi_k = k^2 psi_k`,
   normalized scattering solution `phi_k = psi_k / (1 - i k)` with explicit exponential
   decay `|phi_k(x) - exp(i k x)| <= 2 exp(-2x) / sqrt(1 + k^2)` as `x -> +infty`,
   unit-modulus transmission amplitude `T(k) = -(1 + i k) / (1 - i k)`, and
   exponential decay `|phi_k(x) - T(k) exp(i k x)| <= 2 exp(2x) / sqrt(1 + k^2)`
   as `x -> -infty`.
6. Poschl-Teller discrete bound state `psi_b(x) = sech(x)` at energy `E = -1`:
   exact PDE solution, positive and exponentially decaying `psi_b(x) <= 2 exp(-|x|)`,
   exact norm limit `integral_{-R}^R psi_b^2 -> 2`, and asymptotic orthogonality
   `integral_{-R}^R psi_k(x) psi_b(x) dx -> 0` as `R -> +infty` for every `k in R`.

What is NOT formalized:
- Existence/completeness of distorted plane waves via Fredholm theory for general
  short-range potentials `q` on `R^n`, or the spectral measure decomposition.

Conventions:
- Partial derivatives use `deriv` along `Function.update x j`.
- `schrodOp n q f x = -(sum_j partial_j^2 f(x)) + (q x : C) * f x`.
- Integrals on `[-R, R]` use Mathlib `intervalIntegral`.

Credit: @yhay81
-/

namespace OMA.S_mo_478524

open Complex Filter MeasureTheory

noncomputable def pDerivC (n : ℕ) (j : Fin n) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  deriv (fun t : ℝ => f (Function.update x j t)) (x j)

noncomputable def schrodOp (n : ℕ) (q : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  -(∑ j : Fin n, pDerivC n j (pDerivC n j f) x) + (q x : ℂ) * f x

noncomputable def planeWave (n : ℕ) (lam : ℝ) (ω x : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * (lam : ℂ) * ∑ j : Fin n, (ω j : ℂ) * (x j : ℂ))

noncomputable def wronskian1D (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  f x * deriv g x - deriv f x * g x

noncomputable def green1D (k r : ℝ) : ℂ :=
  (Complex.I / (2 * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * ((|r| : ℝ) : ℂ))

noncomputable def ptPot (x : ℝ) : ℝ :=
  -2 / Real.cosh x ^ 2

noncomputable def ptPsi (k x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * ((Real.tanh x : ℂ) - Complex.I * (k : ℂ))

noncomputable def ptPhi (k x : ℝ) : ℂ :=
  ptPsi k x / (1 - Complex.I * (k : ℂ))

noncomputable def ptTrans (k : ℝ) : ℂ :=
  -(1 + Complex.I * (k : ℂ)) / (1 - Complex.I * (k : ℂ))

noncomputable def ptBound (x : ℝ) : ℝ :=
  (Real.cosh x)⁻¹

theorem main : (∀ (n : ℕ) (lam : ℝ) (ω x : Fin n → ℝ), (∑ j : Fin n, ω j ^ 2) = 1 → schrodOp n (fun _ => 0) (planeWave n lam ω) x = ((lam ^ 2 : ℝ) : ℂ) * planeWave n lam ω x ∧ ‖planeWave n lam ω x‖ = 1) ∧ (∀ (n : ℕ) (q : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → ℂ) (x a : Fin n → ℝ), schrodOp n (fun y => q (y + a)) (fun y => f (y + a)) x = schrodOp n q f (x + a)) ∧ (∀ (n : ℕ) (q : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ), schrodOp n q (fun y => starRingEnd ℂ (f y)) x = starRingEnd ℂ (schrodOp n q f x)) ∧ (∀ (n : ℕ) (q : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (a : ℝ), schrodOp n (fun y => a ^ 2 * q (a • y)) (fun y => f (a • y)) x = ((a ^ 2 : ℝ) : ℂ) * schrodOp n q f (a • x)) ∧ (∀ (q : ℝ → ℂ) (E : ℂ) (f g : ℝ → ℂ), ContDiff ℝ 2 f → ContDiff ℝ 2 g → (∀ x, -deriv (deriv f) x + q x * f x = E * f x) → (∀ x, -deriv (deriv g) x + q x * g x = E * g x) → ∀ x y : ℝ, wronskian1D f g x = wronskian1D f g y) ∧ (∀ (q : ℝ → ℝ) (k L : ℝ) (R T : ℂ) (f : ℝ → ℂ), k ≠ 0 → 0 < L → ContDiff ℝ 2 f → (∀ x, -deriv (deriv f) x + (q x : ℂ) * f x = ((k ^ 2 : ℝ) : ℂ) * f x) → (∀ x, x < -L → f x = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) + R * Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))) → (∀ x, L < x → f x = T * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) → ‖R‖ ^ 2 + ‖T‖ ^ 2 = 1) ∧ (∀ (k : ℝ), k ≠ 0 → (∀ r : ℝ, green1D k (-r) = green1D k r ∧ ‖green1D k r‖ = 1 / (2 * |k|)) ∧ (∀ r : ℝ, r ≠ 0 → -deriv (deriv (green1D k)) r - ((k ^ 2 : ℝ) : ℂ) * green1D k r = 0) ∧ Tendsto (deriv (green1D k)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 2 : ℂ))) ∧ Tendsto (deriv (green1D k)) (nhdsWithin 0 (Set.Iio 0)) (nhds (1 / 2 : ℂ))) ∧ (∀ (k : ℝ), (∀ x : ℝ, -deriv (deriv (ptPsi k)) x + (ptPot x : ℂ) * ptPsi k x = ((k ^ 2 : ℝ) : ℂ) * ptPsi k x) ∧ (∀ x : ℝ, -deriv (deriv (ptPhi k)) x + (ptPot x : ℂ) * ptPhi k x = ((k ^ 2 : ℝ) : ℂ) * ptPhi k x) ∧ (∀ x : ℝ, ‖ptPhi k x - Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤ 2 / Real.sqrt (1 + k ^ 2) * Real.exp (-2 * x)) ∧ Tendsto (fun x => ‖ptPhi k x - Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖) atTop (nhds 0) ∧ ‖ptTrans k‖ = 1 ∧ (∀ x : ℝ, ‖ptPhi k x - ptTrans k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤ 2 / Real.sqrt (1 + k ^ 2) * Real.exp (2 * x)) ∧ Tendsto (fun x => ‖ptPhi k x - ptTrans k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖) atBot (nhds 0)) ∧ ((∀ x : ℝ, -deriv (deriv ptBound) x + ptPot x * ptBound x = -ptBound x ∧ 0 < ptBound x ∧ ptBound x ≤ 2 * Real.exp (-|x|)) ∧ Tendsto (fun R : ℝ => ∫ x in (-R)..R, ptBound x ^ 2) atTop (nhds 2) ∧ ∀ k : ℝ, Tendsto (fun R : ℝ => ∫ x in (-R)..R, ptPsi k x * (ptBound x : ℂ)) atTop (nhds 0)) := by sorry

end OMA.S_mo_478524
