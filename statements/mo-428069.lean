import Mathlib

/-!
# Lorentzian Mass-Shell Hyperboloid Measure, Boost Invariance, and Fourier Transform

Source: https://mathoverflow.net/q/428069 (question body).

This statement formalizes core structural properties of the Lorentzian inner product
`⟨x, y⟩ = -x 0 * y 0 + ∑ i, x i.succ * y i.succ` on `ℝ^{d+1}`, the upper mass-shell
hyperboloid `H_m = {p : Fin (d + 1) → ℝ | ⟨p, p⟩ = -m^2 ∧ 0 < p 0}`, its induced
measures, Lorentz boost invariance, and the Lorentzian Fourier transform in `(1 + 1)`D.

Note on source discrepancy: the question states that the *Euclidean* induced metric
from `ℝ^{d+1}` on `p = (sqrt(‖p⃗‖^2 + m^2), p⃗)` has volume density
`m / sqrt(‖p⃗‖^2 + m^2)`. In fact (part 2 below), the Euclidean induced metric Gram
determinant is `(2 ‖p⃗‖^2 + m^2) / (‖p⃗‖^2 + m^2)`, while the *Lorentzian* (Minkowski)
induced metric Gram determinant is `m^2 / (‖p⃗‖^2 + m^2)`, whose square root gives
the Lorentz-invariant density `m / sqrt(‖p⃗‖^2 + m^2)` (strictly smaller than the
Euclidean density for every `p⃗ ≠ 0`). The question also writes `f, g ∈ S(ℝ^d)` while
integrating over `ℝ^{d+1}` and asks for an explicit formula for `⟨F f, F ḡ⟩_H`; the
full closed-form distributional kernel (modified Bessel function `K_ν` / Wightman
two-point function) is not formalized here.

Conventions: `Fin (d + 1) → ℝ` represents `ℝ^{d+1}` with time coordinate `0` and
spatial coordinates `Fin.succ i`. `MeasureTheory.volume` is Lebesgue measure on `ℝ`.
`Credit: @yhay81`.
-/

namespace OMA.S_mo_428069

open MeasureTheory Complex Real

/-- Lorentzian bilinear form `⟨x, y⟩ = -x 0 * y 0 + ∑ i, x (i.succ) * y (i.succ)`. -/
def mink (d : ℕ) (x y : Fin (d + 1) → ℝ) : ℝ :=
  -(x 0 * y 0) + ∑ i : Fin d, x i.succ * y i.succ

/-- Graph parametrization of the upper mass-shell hyperboloid `H_m`. -/
noncomputable def shellParam (d : ℕ) (m : ℝ) (p : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (Real.sqrt ((∑ i : Fin d, (p i) ^ 2) + m ^ 2)) p

/-- `(1 + 1)`D Lorentz boost with rapidity `η`. -/
noncomputable def boost11 (η : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.cosh η * x 0 + Real.sinh η * x 1, Real.sinh η * x 0 + Real.cosh η * x 1]

/-- Lorentzian Fourier transform on `(1 + 1)`D. -/
noncomputable def lorFT11 (f : (Fin 2 → ℝ) → ℂ) (p : Fin 2 → ℝ) : ℂ :=
  ∫ x : Fin 2 → ℝ, f x * Complex.exp (-(2 * Real.pi * Complex.I * (mink 1 p x : ℂ)))

/-- Mass-shell inner product in `(1 + 1)`D with Lorentz-invariant measure. -/
noncomputable def shellInner11 (m : ℝ) (F G : (Fin 2 → ℝ) → ℂ) : ℂ :=
  ∫ ξ : ℝ,
    ((m / Real.sqrt (ξ ^ 2 + m ^ 2) : ℝ) : ℂ) *
      F (shellParam 1 m (fun _ => ξ)) *
      starRingEnd ℂ (G (shellParam 1 m (fun _ => ξ)))

/-- Structural properties of the hyperboloid `H_m`, Lorentz vs Euclidean induced
volume elements, boost invariance, and Lorentzian Fourier transform covariance /
Klein–Gordon annihilation. -/
theorem main :
    -- (1) Mass-shell parametrization is a bijection onto H_m for m > 0.
    (∀ (d : ℕ) (m : ℝ), 0 < m →
      (∀ p : Fin d → ℝ,
        mink d (shellParam d m p) (shellParam d m p) = -m ^ 2 ∧
        0 < shellParam d m p 0) ∧
      (∀ q : Fin (d + 1) → ℝ,
        mink d q q = -m ^ 2 → 0 < q 0 →
        ∃! p : Fin d → ℝ, shellParam d m p = q)) ∧
    -- (2) Matrix-determinant lemma comparison: for `g = ∇p^0 = p / p^0`, the Lorentzian
    --     Gram matrix `I - g gᵀ` has determinant `m^2 / (‖p‖^2 + m^2)` while the
    --     Euclidean Gram matrix `I + g gᵀ` has determinant `(2‖p‖^2 + m^2) / (‖p‖^2 + m^2)`.
    (∀ (d : ℕ) (m : ℝ) (p : Fin d → ℝ), 0 < m →
      let s := (∑ i : Fin d, (p i) ^ 2) + m ^ 2
      let g : Fin d → ℝ := fun i => p i / Real.sqrt s
      Matrix.det (1 - Matrix.of (fun i j => g i * g j)) = m ^ 2 / s ∧
      Matrix.det (1 + Matrix.of (fun i j => g i * g j)) =
        (2 * (∑ i : Fin d, (p i) ^ 2) + m ^ 2) / s ∧
      (p ≠ 0 →
        m / Real.sqrt s < Real.sqrt ((2 * (∑ i : Fin d, (p i) ^ 2) + m ^ 2) / s))) ∧
    -- (3) `(1 + 1)`D Lorentz boosts preserve `mink 1`, preserve the upper mass shell `H_m`,
    --     and leave the measure `(m / √(ξ^2 + m^2)) dξ` invariant for integrable functions.
    (∀ (η m : ℝ), 0 < m →
      (∀ x y : Fin 2 → ℝ, mink 1 (boost11 η x) (boost11 η y) = mink 1 x y) ∧
      (∀ F : ℝ → ℂ,
        Integrable (fun ξ : ℝ => ((m / Real.sqrt (ξ ^ 2 + m ^ 2) : ℝ) : ℂ) * F ξ) →
        ∫ ξ : ℝ,
          ((m / Real.sqrt (ξ ^ 2 + m ^ 2) : ℝ) : ℂ) *
            F (Real.sinh η * Real.sqrt (ξ ^ 2 + m ^ 2) + Real.cosh η * ξ) =
        ∫ ξ : ℝ, ((m / Real.sqrt (ξ ^ 2 + m ^ 2) : ℝ) : ℂ) * F ξ)) ∧
    -- (4) Conjugation symmetry, boost covariance, and nonnegativity of the mass-shell
    --     inner product for `L^1` functions on `(1 + 1)`D.
    (∀ (f : (Fin 2 → ℝ) → ℂ) (p : Fin 2 → ℝ) (η : ℝ),
      starRingEnd ℂ (lorFT11 (fun x => starRingEnd ℂ (f x)) p) =
        ∫ x : Fin 2 → ℝ, f x * Complex.exp (2 * Real.pi * Complex.I * (mink 1 p x : ℂ)) ∧
      lorFT11 (fun x => f (boost11 (-η) x)) p = lorFT11 f (boost11 (-η) p)) ∧
    (∀ (m : ℝ) (F : (Fin 2 → ℝ) → ℂ), 0 < m →
      (shellInner11 m F F).im = 0 ∧ 0 ≤ (shellInner11 m F F).re) ∧
    -- (5) Every plane wave `x ↦ exp(-2πi ⟨p, x⟩)` with `p ∈ H_m` satisfies the
    --     Klein–Gordon equation `(−∂₀² + ∂₁² − 4π² m²) e = 0`.
    (∀ (m : ℝ) (p : Fin 2 → ℝ) (x : Fin 2 → ℝ),
      mink 1 p p = -m ^ 2 →
      let e : (Fin 2 → ℝ) → ℂ :=
        fun y => Complex.exp (-(2 * Real.pi * Complex.I * (mink 1 p y : ℂ)))
      (-(deriv (fun t => deriv (fun s => e ![s, x 1]) t) (x 0))) +
      deriv (fun t => deriv (fun s => e ![x 0, s]) t) (x 1) -
      ((4 * Real.pi ^ 2 * m ^ 2 : ℝ) : ℂ) * e x = 0) := by
  sorry

end OMA.S_mo_428069
