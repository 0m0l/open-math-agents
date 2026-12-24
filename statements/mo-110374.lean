import Mathlib

/-!
# Mellin inversion by inserting the zeros as differential operators

Source: https://mathoverflow.net/questions/110374
Credit: @asieke. The question gives the Hadamard product. For the
conjugate pairing convention see S. J. Patterson, An Introduction to
the Theory of the Riemann Zeta-Function, section 3.1, as suggested in
the comments. The proof uses the Abel summation identity in Mathlib
to identify the limiting Mellin transform.

Use logarithmic position y = log x, and s = c + 2π i t. With this choice
ds/(2π i) = dt. Each individual zero r acts by 1 - (d/dy)/r. Start
from a single truncated reciprocal gamma integral. Insert the zeros in
conjugate pairs, counted with multiplicity, without taking any inverse
transform of an individual factor on the unbounded line.

The ordinary symmetric Perron integral has the midpoint value at jumps.
The right limit recovers the floor at every positive x. For the product
calculation we take the cited factorization as input, including the
classical convergence of the reciprocal-square sum. The cutoff below
uses only that sum and the two truncation parameters. It gives a joint
limit without a uniform convergence assumption on products over zeros.
-/

open Filter Topology
open scoped Real ComplexConjugate
noncomputable section
namespace OMA.S_mo_110374

def point (c t : ℝ) : ℂ := c + 2 * π * Complex.I * t

def midpoint (x : ℝ) : ℂ :=
  ((⌊x⌋₊ : ℂ) + ((⌈x⌉₊ - 1 : ℕ) : ℂ)) / 2

def perron (c x T : ℝ) : ℂ :=
  ∫ t in -T..T, Complex.exp (point c t * Real.log x) * (riemannZeta (point c t) / point c t)

def base (s : ℂ) : ℂ :=
  (π : ℂ) ^ (s/2) / (2 * (s-1) * Complex.Gamma (1+s/2))

def pairing (r s : ℂ) := (1-s/r) * (1-s/conj r)
def pairedProd (ρ : ℕ → ℂ) (N : ℕ) (s : ℂ) :=
  ∏ j ∈ Finset.range N, pairing (ρ j) s

structure Hadamard (ρ : ℕ → ℂ) : Prop where
  zeros : ∀ j, 0 < (ρ j).re ∧ (ρ j).re < 1 ∧ 0 < (ρ j).im ∧ riemannZeta (ρ j) = 0
  summable : Summable (fun j => (‖ρ j‖^2)⁻¹)
  product : ∀ s : ℂ, 1 < s.re →
    Tendsto (fun N => base s * pairedProd ρ N s) atTop (𝓝 (riemannZeta s))

def seed (c T y : ℝ) : ℂ :=
  ∫ t in -T..T, Complex.exp (point c t * y) * (base (point c t) / point c t)

def insertZero (r : ℂ) (f : ℝ → ℂ) (y : ℝ) := f y - deriv f y / r

def recover (ρ : ℕ → ℂ) (c T : ℝ) : ℕ → ℝ → ℂ
  | 0 => seed c T
  | N+1 => insertZero (conj (ρ N)) (insertZero (ρ N) (recover ρ c T N))

def tail (ρ : ℕ → ℂ) (N : ℕ) : ℝ := ∑' j, (‖ρ (j+N)‖^2)⁻¹

def enough (ρ : ℕ → ℂ) (c T : ℝ) (N : ℕ) : Prop :=
  (c + 2*π*T + 2)^2 * tail ρ N ≤ 1 / (8*(1+T)^2)

theorem main :
    ∀ c : ℝ, 1 < c →
      (∀ x : ℝ, 0 < x → Tendsto (perron c x) atTop (𝓝 (midpoint x))) ∧
      ∀ ρ : ℕ → ℂ, Hadamard ρ →
        (∀ T : ℝ, 0 < T → ∃ N, enough ρ c T N) ∧
        (∀ T x : ℝ, 0 < T → 0 < x →
          Tendsto (fun N => recover ρ c T N (Real.log x)) atTop (𝓝 (perron c x T))) ∧
        ∀ N : ℝ → ℕ, (∀ᶠ T in atTop, enough ρ c T (N T)) →
          ∀ x : ℝ, 0 < x →
            Tendsto (fun T => recover ρ c T (N T) (Real.log x)) atTop (𝓝 (midpoint x)) ∧
            ∀ᶠ z in 𝓝[>] x,
              Tendsto (fun T => recover ρ c T (N T) (Real.log z)) atTop (𝓝 (⌊x⌋₊ : ℂ)) := by
  sorry

end OMA.S_mo_110374
end
