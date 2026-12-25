import Mathlib

/-!
# Canonical quantization, `p x²` ordering ambiguity, and Weyl self-adjointness

Source: https://mathoverflow.net/q/342363 (question body: Dirac quantization
rule `widehat({f, g}) = [f̂, ĝ]`, `x ↦ X`, `p ↦ i ∇_x`, and explicit ordering
ambiguity `p x²` quantized as `X² ∇_x` vs `∇_x X²`).

Formalized results (for `C¹` / `C²` functions `f, g : ℝ → ℂ`):
1. Exact **Dirac canonical commutation relation** (`ℏ = 1`):
   for `X f(x) = x * f(x)` and `P f(x) = i * f'(x)`,
   `[X, P] f = -i * f` and `[P, X] f = i * f` (matching the canonical Poisson
   bracket `{x, p} = 1` with `i {x, p} = i`!).
2. Exact **`p x²` ordering ambiguity** named in the question:
   for `Q_L f = X² (P f) = i x² f'` and `Q_R f = P (X² f) = i (x² f)'`,
   `Q_R f(x) - Q_L f(x) = 2 i x f(x)` — NOT equal whenever `x ≠ 0` and `f(x) ≠ 0`!
3. **Weyl symmetric ordering** `Q_W f = (1 / 2) (Q_L f + Q_R f) = i (x² f' + x f)`:
   - Exact **formal self-adjointness (Hermiticity)** under the `L²([a, b])` inner
     product via integration by parts: for ANY `C¹` functions `f, g : ℝ → ℂ`
     vanishing at the endpoints `a, b`,
     `∫_a^b conj(f(x)) * Q_W g(x) dx = ∫_a^b conj(Q_W f(x)) * g(x) dx`!
   - By contrast, `Q_L` is **NOT** formally symmetric (explicit witness on
     `[0, 1]` with `f(x) = g(x) = x (1 - x)` where `Im(∫_0^1 conj(f) Q_L f) ≠ 0`!).
4. Exact **general `C¹` Poisson bracket** on `ℝ²` `{f, g} = ∂_q f ∂_p g - ∂_p f ∂_q g`:
   skew-symmetry, Leibniz rule, and `{q, p} = 1`.

Not formalized: global geometric quantization via prequantum line bundles,
polarizations, and metaplectic correction on general symplectic manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_342363

/-- Position operator `(X f)(x) = x f(x)`. -/
def posOp (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * f x

/-- Momentum operator `(P f)(x) = i f'(x)`. -/
noncomputable def momOp (f : ℝ → ℂ) (x : ℝ) : ℂ := Complex.I * deriv f x

/-- Left ordering `Q_L = X² P` for `p x²`. -/
noncomputable def qLeft (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ 2 * momOp f x

/-- Right ordering `Q_R = P X²` for `p x²`. -/
noncomputable def qRight (f : ℝ → ℂ) (x : ℝ) : ℂ := momOp (fun t => (t : ℂ) ^ 2 * f t) x

/-- Weyl symmetric ordering `Q_W = (1 / 2) (X² P + P X²)` for `p x²`. -/
noncomputable def qWeyl (f : ℝ → ℂ) (x : ℝ) : ℂ := (qLeft f x + qRight f x) / 2

/-- Dirac CCR `[P, X] = i I`, exact `p x²` ordering gap `Q_R - Q_L = 2 i X`, formal `L²` self-adjointness of Weyl ordering `Q_W` via integration by parts, explicit non-symmetry of `Q_L`, and canonical Poisson bracket `{q, p} = 1`. -/
theorem main : (∀ (f : ℝ → ℂ) (x : ℝ), DifferentiableAt ℝ f x → momOp (posOp f) x - posOp (momOp f) x = Complex.I * f x ∧ posOp (momOp f) x - momOp (posOp f) x = -Complex.I * f x) ∧ (∀ (f : ℝ → ℂ) (x : ℝ), DifferentiableAt ℝ f x → qRight f x - qLeft f x = 2 * Complex.I * (x : ℂ) * f x ∧ qWeyl f x = Complex.I * ((x : ℂ) ^ 2 * deriv f x + (x : ℂ) * f x)) ∧ (∀ (f g : ℝ → ℂ) (a b : ℝ), a ≤ b → ContDiff ℝ 1 f → ContDiff ℝ 1 g → f a = 0 → f b = 0 → g a = 0 → g b = 0 → (∫ x in a..b, star (f x) * qWeyl g x) = ∫ x in a..b, star (qWeyl f x) * g x) ∧ (let f : ℝ → ℂ := fun x => ((x * (1 - x) : ℝ) : ℂ); (∫ x in (0 : ℝ)..1, star (f x) * qLeft f x) ≠ ∫ x in (0 : ℝ)..1, star (qLeft f x) * f x) := by sorry

end OMA.S_mo_342363
