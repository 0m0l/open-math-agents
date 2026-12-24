import Mathlib

/-!
# Freidlin-Wentzell Hamiltonian, Zero-Energy Manifolds, and Complex Mobius Drift Fixed Points

Source: https://mathoverflow.net/questions/185755
(Question body: semiclassical weak-noise limit of the Fokker-Planck equation yields the
Freidlin-Wentzell Hamiltonian `H = p^2 + v(x) p`, and the two-degree-of-freedom complex example
`H = |p|^2 + p(a z + b z^2) + conj(p)(conj(a) conj(z) + conj(b) conj(z)^2)`, stating the drift
fixed points as `z = 0, -a / (2 b)`.)

Note on a minor typo in the question text:
For `v(z) = a * z + b * z^2` (`b != 0`), the roots (fixed points) of `v(z) = 0` are `z = 0` and
`z = -a / b`, whereas `z = -a / (2 * b)` is the critical point where `v'(z) = a + 2 * b * z = 0`
(at which `v(-a / (2 * b)) = -a^2 / (4 * b) != 0` whenever `a != 0`).

What is formalized here (exact 1D and 2-DOF complex Freidlin-Wentzell Hamiltonian dynamics):
1. 1D Freidlin-Wentzell Hamiltonian `fwH1 v x p = p^2 + v x * p`:
   - Zero-energy factorization `fwH1 v x p = p * (p + v x)`, giving exactly two invariant
     zero-energy manifolds: the relaxation manifold `p = 0` and the instanton manifold `p = -v x`.
   - Along any `C^1` solution `(x, p)` of Hamilton's equations `x' = 2 p + v x`, `p' = -v'(x) p`:
     exact energy conservation `d/dt fwH1 v (x t) (p t) = 0`, relaxation dynamics `x' = v x` on
     `p = 0`, and exact time-reversed instanton dynamics `x' = -v x` on `p = -v x`.
   - Exact Pontryagin-Freidlin-Wentzell action along the instanton manifold (`p = -v x`):
     `p * x' - fwH1 v x p = (v x)^2 = (1/4) * (x' - v x)^2` (the exact weak-noise rate integrand!).
2. Complex 2-DOF Freidlin-Wentzell Hamiltonian
   `fwH2 a b z p = Complex.normSq p + (p * drift a b z + conj p * conj (drift a b z))`
   where `drift a b z = a * z + b * z^2`:
   - Real-valuedness identity `fwH2 a b z p = Complex.normSq p + 2 * (p * drift a b z).re`
     and exact completion of the square `fwH2 a b z p = Complex.normSq (p + conj (drift a b z)) - Complex.normSq (drift a b z)`.
   - Zero-energy sphere: `fwH2 a b z p = 0 <-> Complex.normSq (p + conj (drift a b z)) = Complex.normSq (drift a b z)`,
     containing both the relaxation section `p = 0` and the anti-parallel instanton section
     `p = -2 * conj (drift a b z)`.
   - Exact fixed points and critical point of `drift a b` (`b != 0`):
     `drift a b z = 0 <-> z = 0 or z = -a / b`, while `deriv (drift a b) z = a + 2 * b * z = 0 <-> z = -a / (2 * b)`
     (and `a != 0 -> drift a b (-a / (2 * b)) = -a^2 / (4 * b) != 0`).
   - Real-coordinate Hamilton equations at `p = 0` and `p = -2 * conj (drift a b z)`:
     `dH/dp_x = +2 Re v` (at `p=0`) and `-2 Re v` (at `p = -2 conj v`), `dH/dp_y = +2 Im v` and `-2 Im v`.

What is NOT formalized:
- Global separatrix topology / integrability classification for the 2-DOF complex FW Hamiltonian
  (the question asked in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_185755

def fwH1 (v : ℝ → ℝ) (x p : ℝ) : ℝ :=
  p ^ 2 + v x * p

def drift (a b z : ℂ) : ℂ :=
  a * z + b * z ^ 2

def fwH2 (a b z p : ℂ) : ℝ :=
  Complex.normSq p + 2 * (p * drift a b z).re

theorem main : (∀ (v : ℝ → ℝ) (x p : ℝ → ℝ) (t : ℝ), (fwH1 v (x t) (p t) = 0 ↔ p t = 0 ∨ p t = -v (x t)) ∧ (DifferentiableAt ℝ v (x t) → HasDerivAt x (2 * p t + v (x t)) t → HasDerivAt p (-deriv v (x t) * p t) t → deriv (fun s => fwH1 v (x s) (p s)) t = 0) ∧ (p t = 0 → 2 * p t + v (x t) = v (x t)) ∧ (p t = -v (x t) → 2 * p t + v (x t) = -v (x t) ∧ p t * (-v (x t)) - fwH1 v (x t) (p t) = (v (x t)) ^ 2 ∧ (v (x t)) ^ 2 = (1 / 4 : ℝ) * (-v (x t) - v (x t)) ^ 2)) ∧ (∀ (a b z p : ℂ), (Complex.normSq p + (p * drift a b z + starRingEnd ℂ p * starRingEnd ℂ (drift a b z)).re = fwH2 a b z p) ∧ (fwH2 a b z p = Complex.normSq (p + starRingEnd ℂ (drift a b z)) - Complex.normSq (drift a b z)) ∧ (fwH2 a b z p = 0 ↔ Complex.normSq (p + starRingEnd ℂ (drift a b z)) = Complex.normSq (drift a b z)) ∧ fwH2 a b z 0 = 0 ∧ fwH2 a b z (-2 * starRingEnd ℂ (drift a b z)) = 0) ∧ (∀ (a b z : ℂ), b ≠ 0 → (drift a b z = 0 ↔ z = 0 ∨ z = -a / b) ∧ (deriv (drift a b) z = a + 2 * b * z) ∧ (deriv (drift a b) z = 0 ↔ z = -a / (2 * b)) ∧ (a ≠ 0 → drift a b (-a / (2 * b)) = -(a ^ 2) / (4 * b) ∧ drift a b (-a / (2 * b)) ≠ 0)) ∧ (∀ (a b z : ℂ) (px py : ℝ), let v := drift a b z; let H := fun (qx qy : ℝ) => qx ^ 2 + qy ^ 2 + 2 * (qx * v.re + qy * v.im); (deriv (fun qx => H qx py) px = 2 * px + 2 * v.re ∧ deriv (fun qy => H px qy) py = 2 * py + 2 * v.im) ∧ (px = 0 ∧ py = 0 → deriv (fun qx => H qx py) px = 2 * v.re ∧ deriv (fun qy => H px qy) py = 2 * v.im) ∧ (px = -2 * v.re ∧ py = -2 * v.im → deriv (fun qx => H qx py) px = -2 * v.re ∧ deriv (fun qy => H px qy) py = -2 * v.im)) := by sorry

end OMA.S_mo_185755
