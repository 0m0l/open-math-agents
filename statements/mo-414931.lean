import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Insufficiency of Fourier Pseudorandomness for 4-Term Arithmetic Progressions

Source: https://mathoverflow.net/questions/414931

We formalize Gowers's quadratic Bohr-set construction (Exercises 1.3.4 and 1.3.5 in Terence Tao's
*Higher Order Fourier Analysis*) showing that Fourier pseudorandomness of a subset
`A ⊆ ZMod N` is insufficient to force the number of 4-term arithmetic progressions in `A` to be
`(δ⁴ + o(1)) N²`.

Specifically, there exists an absolute constant `c > 0` (explicitly `c = 1 / 2744`) such that for
every density `δ ∈ (0, 1)`, there is a strictly increasing sequence of moduli `N : ℕ → ℕ` and
subsets `A m ⊆ ZMod (N m)` satisfying:
1. `|A m| ≤ δ * N m` for all sufficiently large `m`, and `|A m| / N m → δ` as `m → ∞`;
2. `sup_{ξ ≠ 0} |fourierCoeff (N m) (A m) ξ| → 0` as `m → ∞` (Fourier pseudorandomness);
3. For every `ε > 0`, eventually `count4AP (N m) (A m) ≥ (c * δ³ - ε) * (N m)²`, which for all
   `δ ∈ (0, c)` strictly exceeds `δ⁴ * (N m)²`.
-/

namespace OMA.S_mo_414931

/-- Standard additive character `x ↦ exp(2π i x.val / N)` on `ZMod N`. -/
noncomputable def addChar (N : ℕ) (x : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (N : ℂ))

/-- Normalized Fourier coefficient `N⁻¹ ∑_{n ∈ A} e_N(-ξ n)` of the indicator of `A ⊆ ZMod N`. -/
noncomputable def fourierCoeff (N : ℕ) (A : Finset (ZMod N)) (ξ : ZMod N) : ℂ :=
  (1 / (N : ℂ)) * ∑ n ∈ A, addChar N (-(ξ * n))

/-- Number of 4-term arithmetic progressions `(n, r) ∈ (ZMod N)²` with
`n, n + r, n + 2r, n + 3r ∈ A`. -/
def count4AP (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : ℕ :=
  ((Finset.univ : Finset (ZMod N × ZMod N)).filter fun p =>
    p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.1 + 3 * p.2 ∈ A).card

/-- For every `δ ∈ (0, 1)`, there exists a strictly increasing sequence of moduli `N m` and
Fourier-pseudorandom subsets `A m ⊆ ZMod (N m)` of asymptotic density `δ` (with `|A m| ≤ δ N m`
eventually) having at least `(c δ³ - o(1)) (N m)²` four-term arithmetic progressions for an
absolute constant `c > 0`. In particular, for `0 < δ < c`, this strictly exceeds `δ⁴ (N m)²`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ (N : ℕ → ℕ) (_ : ∀ m, NeZero (N m)) (A : ∀ m, Finset (ZMod (N m))),
          StrictMono N ∧
          (∃ M : ℕ, ∀ m ≥ M, ((A m).card : ℝ) ≤ δ * (N m : ℝ)) ∧
          Filter.Tendsto (fun m => ((A m).card : ℝ) / (N m : ℝ)) Filter.atTop (nhds δ) ∧
          (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ ξ : ZMod (N m), ξ ≠ 0 →
            ‖fourierCoeff (N m) (A m) ξ‖ < ε) ∧
          (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M,
            (c * δ ^ 3 - ε) * (N m : ℝ) ^ 2 ≤ (count4AP (N m) (A m) : ℝ)) ∧
          (δ < c → ∃ M : ℕ, ∀ m ≥ M,
            δ ^ 4 * (N m : ℝ) ^ 2 < (count4AP (N m) (A m) : ℝ)) := by
  sorry

end OMA.S_mo_414931
