import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Interval.Finset.Defs

/-!
# Formalization of MO-332174

Hörmander–Mikhlin Fourier multipliers on the torus `𝕋^n`:

Given a Fourier multiplier `m : ℤ^n → ℂ` acting on trigonometric polynomials
on `𝕋^n` by `(m(D) u)(x) = ∑_{k ∈ ℤ^n} m(k) û(k) e^{2π i k · x}`, we establish
from first principles:
1. Exact `L²(𝕋^n)` characterization: `m(D)` is bounded on `L²(𝕋^n)` with
   operator norm `≤ M` if and only if `sup_{k ∈ ℤ^n} ‖m(k)‖ ≤ M`.
2. The discrete Hörmander–Mikhlin finite-difference condition on `ℤ`
   (`(1 + |k|)^r ‖Δ^r m(k)‖ ≤ B` for `r = 0, 1, 2`), discrete summation by
   parts, exact dyadic Littlewood–Paley tent partition of unity, exact order-2
   dyadic kernel decay `(2 sin(π x))² ‖K_j(m, x)‖ ≤ 30 B / 2^j`, and the
   uniform Calderón–Zygmund pointwise kernel bound
   `‖∑_{j=2}^M K_j(m, x)‖ ≤ 19 B / |sin(π x)|` independent of `M`.
3. Continuous-to-discrete transference on `ℝ^n → ℤ^n`: any continuous
   Hörmander–Mikhlin multiplier satisfying `|ξ| |∂_i m(ξ)| ≤ B` on `|ξ| ≥ 1`
   restricts to a lattice multiplier on `ℤ^n` satisfying the discrete
   first-difference condition `|k| |Δ_i m(k)| ≤ 2 B` for all `|k| ≥ 2`.
4. Sharp necessity beyond `ℓ^∞(ℤ)`: the Dirichlet box multipliers
   `m_N = 1_{[-N, N]}` are uniformly `ℓ^∞`-bounded by `1`, yet their exact
   Dirichlet kernels `D_N(x) = sin((2N+1)πx) / sin(πx)` have unbounded
   Riemann-sample `L¹` averages as `N → ∞`.
-/

namespace OMA.S_mo_332174

open scoped BigOperators

/-- One-dimensional torus character `e^{2π i k x}`. -/
noncomputable def torusChar (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

/-- Discrete first forward difference `(Δ m)(k) = m(k + 1) - m(k)` on `ℤ`. -/
def fwdDiff1 (m : ℤ → ℂ) (k : ℤ) : ℂ :=
  m (k + 1) - m k

/-- Discrete second forward difference `(Δ² m)(k) = (Δ m)(k + 1) - (Δ m)(k)` on `ℤ`. -/
def fwdDiff2 (m : ℤ → ℂ) (k : ℤ) : ℂ :=
  fwdDiff1 (fwdDiff1 m) k

/-- Discrete Hörmander–Mikhlin condition of order 2 on `ℤ`:
`‖m(k)‖ ≤ B`, `(1 + |k|) ‖Δ m(k)‖ ≤ B`, and `(1 + |k|)² ‖Δ² m(k)‖ ≤ B`. -/
def IsDiscreteMikhlin1 (m : ℤ → ℂ) (B : ℝ) : Prop :=
  (∀ k : ℤ, ‖m k‖ ≤ B) ∧
  (∀ k : ℤ, (1 + |(k : ℝ)|) * ‖fwdDiff1 m k‖ ≤ B) ∧
  (∀ k : ℤ, (1 + |(k : ℝ)|) ^ 2 * ‖fwdDiff2 m k‖ ≤ B)

/-- Triangular Littlewood–Paley tent function `φ_j` on `ℤ` supported on `[2^{j-1}, 2^{j+1}]`
(with `φ_0(k) = max(0, 2 - k)` for `k ≥ 1`). -/
noncomputable def dyadicTent (j : ℕ) (k : ℤ) : ℝ :=
  if j = 0 then
    if k = 1 then 1 else 0
  else
    let a : ℝ := (2 : ℝ) ^ (j - 1)
    let b : ℝ := (2 : ℝ) ^ j
    let c : ℝ := (2 : ℝ) ^ (j + 1)
    if (2 : ℤ) ^ (j - 1) ≤ k ∧ k ≤ (2 : ℤ) ^ j then
      ((k : ℝ) - a) / a
    else if (2 : ℤ) ^ j < k ∧ k ≤ (2 : ℤ) ^ (j + 1) then
      (c - (k : ℝ)) / b
    else
      0

/-- Tapered dyadic Fourier multiplier kernel
`K_j(m, x) = ∑_{k = 2^{j-1}}^{2^{j+1}} φ_j(k) m(k) e^{2π i k x}`. -/
noncomputable def dyadicKernel (m : ℤ → ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc ((2 : ℤ) ^ (j - 1)) ((2 : ℤ) ^ (j + 1)),
    ((dyadicTent j k : ℝ) : ℂ) * m k * torusChar k x

/-- Squared Euclidean norm `|ξ|²` on `ℝ^n`. -/
def euclidNormSqN {n : ℕ} (ξ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (ξ i) ^ 2

/-- Euclidean norm `|ξ| = √(∑ ξ_i²)` on `ℝ^n`. -/
noncomputable def euclidNormN {n : ℕ} (ξ : Fin n → ℝ) : ℝ :=
  Real.sqrt (euclidNormSqN ξ)

/-- Embedding of the integer lattice `ℤ^n` into `ℝ^n`. -/
def intToRealN {n : ℕ} (k : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (k i : ℝ)

/-- Discrete coordinate forward difference `(Δ_i m)(k) = m(k + e_i) - m(k)` on `ℤ^n`. -/
def fwdDiffN {n : ℕ} (i : Fin n) (m : (Fin n → ℤ) → ℝ) (k : Fin n → ℤ) : ℝ :=
  m (Function.update k i (k i + 1)) - m k

/-- Dirichlet kernel `D_N(x) = ∑_{k = -N}^{N} e^{2π i k x}` on `𝕋`. -/
noncomputable def dirichletKernel (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), torusChar k x

/-- Main theorem establishing the `L²` characterization, discrete Hörmander–Mikhlin
dyadic kernel decay and uniform Calderón–Zygmund bound on `𝕋`, continuous-to-discrete
Hörmander–Mikhlin transference on `ℝ^n → ℤ^n`, and Dirichlet kernel `L¹` blow-up. -/
theorem main :
    -- (1) Exact `L²(𝕋^n)` boundedness characterization (`ℓ^∞(ℤ^n)` criterion)
    (∀ (n : ℕ) (m : (Fin n → ℤ) → ℂ) (M : ℝ), 0 ≤ M →
      ((∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ),
          ∑ k ∈ S, ‖m k * u k‖ ^ 2 ≤ M ^ 2 * ∑ k ∈ S, ‖u k‖ ^ 2) ↔
        ∀ k : Fin n → ℤ, ‖m k‖ ≤ M)) ∧
    -- (2) Discrete Hörmander–Mikhlin condition: summation by parts, tent partition,
    --     order-2 dyadic kernel decay, and uniform Calderón–Zygmund `1 / |sin(π x)|` bound
    ((∀ (m : ℤ → ℂ) (a b : ℤ) (hab : a ≤ b) (x : ℝ),
        (torusChar 1 x - 1) * ∑ k ∈ Finset.Icc a b, m k * torusChar k x =
          m b * torusChar (b + 1) x - m a * torusChar a x -
            ∑ k ∈ Finset.Icc a (b - 1), fwdDiff1 m k * torusChar (k + 1) x) ∧
      (∀ (M : ℕ) (k : ℤ), 1 ≤ M → 1 ≤ k → k ≤ (2 : ℤ) ^ M →
        ∑ j ∈ Finset.range (M + 1), dyadicTent j k = 1) ∧
      (∀ (m : ℤ → ℂ) (B : ℝ), 0 ≤ B → IsDiscreteMikhlin1 m B →
        (∀ (j : ℕ) (x : ℝ), 2 ≤ j →
          ‖dyadicKernel m j x‖ ≤ (2 : ℝ) ^ (j + 1) * B ∧
          (2 * Real.sin (Real.pi * x)) ^ 2 * ‖dyadicKernel m j x‖ ≤
            30 * B / (2 : ℝ) ^ j) ∧
        (∀ (M : ℕ) (x : ℝ), Real.sin (Real.pi * x) ≠ 0 →
          ‖∑ j ∈ Finset.Icc 2 M, dyadicKernel m j x‖ ≤
            19 * B / |Real.sin (Real.pi * x)|))) ∧
    -- (3) Continuous-to-discrete Hörmander–Mikhlin transference on `ℝ^n → ℤ^n`
    (∀ (n : ℕ) (m : (Fin n → ℝ) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ (k : Fin n → ℤ) (i : Fin n),
        2 ≤ euclidNormN (intToRealN k) →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          ∃ d : ℝ,
            HasDerivAt (fun s : ℝ => m (Function.update (intToRealN k) i ((k i : ℝ) + s))) d t ∧
            euclidNormN (Function.update (intToRealN k) i ((k i : ℝ) + t)) * |d| ≤ B) →
      ∀ (k : Fin n → ℤ) (i : Fin n),
        2 ≤ euclidNormN (intToRealN k) →
        euclidNormN (intToRealN k) * |fwdDiffN i (fun z => m (intToRealN z)) k| ≤ 2 * B) ∧
    -- (4) Exact Dirichlet kernel formula and unboundedness of `L¹` Riemann averages
    ((∀ (N : ℕ) (x : ℝ), Real.sin (Real.pi * x) ≠ 0 →
        dirichletKernel N x =
          ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ)) ∧
      (∀ C : ℝ, ∃ N : ℕ,
        C < (1 / (2 * (N : ℝ) + 1)) *
          ∑ j ∈ Finset.range N,
            ‖dirichletKernel N ((2 * (j : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1))‖)) := by
  sorry

end OMA.S_mo_332174
