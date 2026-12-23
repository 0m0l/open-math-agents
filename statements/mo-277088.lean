import Mathlib

/-!
# Continuity of the shift operator on the real Hardy space `H^1(ℝ^n)`

Source: https://mathoverflow.net/questions/277088

Let `φ` be a Schwartz function on `ℝ^n` with `∫ x, φ x = 1`. For `t > 0`, define the
`L^1`-normalized dilation `φ_t(x) := t^(-n) * φ(x / t)`. For an integrable function
`f : ℝ^n → ℂ`, the radial maximal function is
`M_φ(f)(x) := sup_{t > 0} ‖(f * φ_t)(x)‖`,
and the real Hardy space `H^1(ℝ^n)` consists of those `f ∈ L^1(ℝ^n)` with finite `H^1`-norm
`‖f‖_{H^1} := ∫ M_φ(f)(x) dx < ∞`.

The question asks whether, for every `f ∈ H^1(ℝ^n)`, the translation map
`x ↦ τ_x(f)` (where `(τ_x(f))(y) := f(y - x)`) is continuous from `ℝ^n` to `H^1(ℝ^n)`.
Here continuity at every `x₀ ∈ ℝ^n` is stated directly as
`‖τ_x(f) - τ_{x₀}(f)‖_{H^1} → 0` as `x → x₀`, for every dimension `n : ℕ` and every
Schwartz function `φ` with `∫ φ = 1`.
-/

namespace OMA.S_mo_277088

open MeasureTheory

/-- The translation (shift) operator `(τ_x f)(y) = f(y - x)` on `ℝ^n`. -/
def translate {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fun y => f (y - x)

/-- The `L^1`-normalized dilation `φ_t(y) = t^(-n) • φ(t⁻¹ • y)` for `t > 0`. -/
noncomputable def dilate {n : ℕ} (t : ℝ)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (y : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((t ^ n)⁻¹ : ℝ) • φ (t⁻¹ • y)

/-- The radial maximal function `M_φ(f)(x) = sup_{t > 0} ‖(f * φ_t)(x)‖` valued in `ℝ≥0∞`. -/
noncomputable def radialMaximal {n : ℕ}
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ⨆ t : {t : ℝ // 0 < t}, ‖∫ y, f (x - y) * dilate t.1 φ y‖ₑ

/-- The `H^1`-norm `∫⁻ x, M_φ(f)(x)` of a function on `ℝ^n` associated with `φ`. -/
noncomputable def hardyNorm {n : ℕ}
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : ENNReal :=
  ∫⁻ x, radialMaximal φ f x

/-- **MathOverflow #277088**: For every dimension `n`, every Schwartz function `φ` on `ℝ^n`
with `∫ φ = 1`, and every `f ∈ H^1(ℝ^n)` (i.e. `f ∈ L^1(ℝ^n)` with finite `H^1`-norm),
the translation map `x ↦ τ_x(f)` is continuous in the `H^1`-norm at every `x₀ ∈ ℝ^n`. -/
theorem main :
    ∀ (n : ℕ) (φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ),
      (∫ x, φ x = 1) →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ),
        Integrable f →
        hardyNorm φ f < ⊤ →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Filter.Tendsto
            (fun x => hardyNorm φ (fun y => translate x f y - translate x₀ f y))
            (nhds x₀) (nhds 0) := by
  sorry

end OMA.S_mo_277088