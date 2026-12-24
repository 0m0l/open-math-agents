import Mathlib

/-!
# Unitary Minimal Models Central Charges, Kac Weights, and 2-Site Jordan-Wigner CAR

Source: https://mathoverflow.net/q/257896 (answer score 2 on the 2D Ising CFT
as free Majorana fermions via the Jordan-Wigner transformation and the minimal
models `M_{p, q}` with unitary series `M_{p, p+1}` having central charges
`c = 1 - 6 / (p * (p + 1))`).

This statement formalizes three exact algebraic/analytic facts from the answer:

1. Minimal model central charges `minimalC p q = 1 - 6 * (p - q)^2 / (p * q)`:
   - For the unitary series `q = p + 1` (`p ≥ 2`): `minimalC p (p + 1) = 1 - 6 / (p * (p + 1))`,
     `0 ≤ minimalC p (p + 1)`, strict monotonicity `minimalC p (p + 1) < minimalC (p + 1) (p + 2) < 1`,
     and `minimalC p (p + 1) → 1` as `p → ∞`.
   - Exact values cited in the answer:
     `M_{2,3}` gives `0` (trivial), `M_{3,4}` gives `1/2` (Ising),
     `M_{4,5}` gives `7/10` (tricritical Ising), `M_{5,6}` gives `4/5` (3-state Potts),
     and `M_{2,5}` gives `-22/5` (Yang-Lee edge singularity).
2. Kac conformal weights `kacH p q r s = ((q * r - p * s)^2 - (q - p)^2) / (4 * p * q)`:
   - Reflection symmetry `kacH p q (p - r) (q - s) = kacH p q r s`, vacuum `kacH p q 1 1 = 0`.
   - Ising `M_{3,4}` weights: `h_{1,1} = 0`, `h_{2,1} = 1/2` (Majorana fermion),
     `h_{1,2} = 1/16` (spin field).
   - Unitary positivity: for `p ≥ 2` and integers `r, s` with `1 ≤ r ≤ p - 1` and
     `1 ≤ s ≤ p`, `0 ≤ kacH p (p + 1) r s`.
3. Exact 2-site Jordan-Wigner canonical anticommutation relations (CAR) and
   Majorana Clifford algebra on `Matrix (Fin 4) (Fin 4) ℂ`:
   defining `jwC1, jwC2` as the exact `4 x 4` Jordan-Wigner annihilation operators
   (`sigma^- ⊗ I` and `sigma^z ⊗ sigma^-`), they satisfy:
   - `jwC1^2 = 0`, `jwC2^2 = 0`, `jwC1 * jwC2 + jwC2 * jwC1 = 0`,
   - `jwC1 * jwC1^H + jwC1^H * jwC1 = 1`, `jwC2 * jwC2^H + jwC2^H * jwC2 = 1`,
   - `jwC1 * jwC2^H + jwC2^H * jwC1 = 0`,
   - and the Majorana operators `psi1 = jwC1 + jwC1^H`, `psi2 = jwC2 + jwC2^H`
     satisfy the Clifford relations `psi1^2 = 1`, `psi2^2 = 1`, `psi1 * psi2 + psi2 * psi1 = 0`.

What is not formalized: the continuum scaling limit of the 2D Ising lattice
model, Virasoro representation theory/unitarity classification (FQS theorem),
or a Lagrangian path-integral formulation.

Credit: @yhay81
-/

namespace OMA.S_mo_257896

/-- Minimal model central charge `c_{p,q} = 1 - 6 (p - q)^2 / (p q)`. -/
def minimalC (p q : ℤ) : ℚ := 1 - 6 * ((p - q) : ℚ) ^ 2 / ((p : ℚ) * (q : ℚ))

/-- Kac conformal weight `h_{r,s}(p, q) = ((q r - p s)^2 - (q - p)^2) / (4 p q)`. -/
def kacH (p q r s : ℤ) : ℚ :=
  (((q * r - p * s : ℤ) : ℚ) ^ 2 - ((q - p : ℤ) : ℚ) ^ 2) / (4 * (p : ℚ) * (q : ℚ))

/-- First 2-site Jordan-Wigner annihilation operator `sigma^- ⊗ I`. -/
def jwC1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Second 2-site Jordan-Wigner annihilation operator `sigma^z ⊗ sigma^-`. -/
def jwC2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, -1;
     0, 0, 0, 0]

theorem main :
    ((∀ p : ℕ, 2 ≤ p →
        minimalC p (p + 1) = 1 - 6 / ((p : ℚ) * ((p : ℚ) + 1)) ∧
        0 ≤ minimalC p (p + 1) ∧
        minimalC p (p + 1) < minimalC (p + 1) (p + 2) ∧
        minimalC p (p + 1) < 1) ∧
      Filter.Tendsto (fun p : ℕ ↦ (minimalC p (p + 1) : ℝ)) Filter.atTop (nhds 1) ∧
      minimalC 2 3 = 0 ∧ minimalC 3 4 = 1 / 2 ∧ minimalC 4 5 = 7 / 10 ∧
      minimalC 5 6 = 4 / 5 ∧ minimalC 2 5 = -22 / 5) ∧
    ((∀ p q r s : ℤ, p ≠ 0 → q ≠ 0 →
        kacH p q (p - r) (q - s) = kacH p q r s ∧ kacH p q 1 1 = 0) ∧
      kacH 3 4 1 1 = 0 ∧ kacH 3 4 2 1 = 1 / 2 ∧ kacH 3 4 1 2 = 1 / 16 ∧
      (∀ p r s : ℤ, 2 ≤ p → 1 ≤ r → r ≤ p - 1 → 1 ≤ s → s ≤ p →
        0 ≤ kacH p (p + 1) r s)) ∧
    (jwC1 * jwC1 = 0 ∧ jwC2 * jwC2 = 0 ∧
      jwC1 * jwC2 + jwC2 * jwC1 = 0 ∧
      jwC1 * jwC1.conjTranspose + jwC1.conjTranspose * jwC1 = 1 ∧
      jwC2 * jwC2.conjTranspose + jwC2.conjTranspose * jwC2 = 1 ∧
      jwC1 * jwC2.conjTranspose + jwC2.conjTranspose * jwC1 = 0 ∧
      (jwC1 + jwC1.conjTranspose) * (jwC1 + jwC1.conjTranspose) = 1 ∧
      (jwC2 + jwC2.conjTranspose) * (jwC2 + jwC2.conjTranspose) = 1 ∧
      (jwC1 + jwC1.conjTranspose) * (jwC2 + jwC2.conjTranspose) +
        (jwC2 + jwC2.conjTranspose) * (jwC1 + jwC1.conjTranspose) = 0) := by
  sorry

end OMA.S_mo_257896
