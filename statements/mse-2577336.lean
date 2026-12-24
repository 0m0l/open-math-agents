import Mathlib

/-!
# Is there a closed form for $\,_4 F_3(1,1,1,3; 3/2,5/2,5/2;1)$?

Source: https://math.stackexchange.com/questions/2577336/is-there-a-closed-form-for-4-f-31-1-1-3-3-2-5-2-5-21
Credit: @sachmeetsb

The question gives two expressions for the hypervolume `V_{S⁺}` of the non-negative part of a
generalized Steiner surface. Write `V_S = (π⁴ + 12 Γ(3/4)⁸) / (24 Γ(3/4)⁴)` for the volume of the
whole surface:
* `V_{S⁺} = (1/16) V_S + (1/27) ₄F₃(1,1,1,3; 3/2,5/2,5/2; 1)`;
* the asker's reduction of the hypergeometric value (the second display of the question):
  `V_{S⁺} = 1/12 + (1/8) V_S + (3/24) 𝓘₁ − (2/24) 𝓘₂`, where
  `𝓘₁ = ∫₀¹ √(1−k²) arcsin(k) K(k) dk`, `𝓘₂ = ∫₀¹ arcsin(k) K(k) / √(1−k²) dk`, and `K` is the
  complete elliptic integral of the first kind in the modulus `k`.

Stated here: the identity the two displays give for the hypergeometric value. Subtracting the
first from the second removes `V_{S⁺}`:
  `(1/27) ₄F₃(1,1,1,3; 3/2,5/2,5/2; 1) = 1/12 + (1/16) V_S + (3/24) 𝓘₁ − (2/24) 𝓘₂`.

Not stated here: the question itself, whether the value has a closed form in terms of known
numerical constants (the asker's words). There is no exact formal notion of that, and the page has no answer.

Reading choices (for the reviewer):
* `₄F₃(a; b; 1)` is the series `∑ₙ (a₁)ₙ(a₂)ₙ(a₃)ₙ(a₄)ₙ / ((b₁)ₙ(b₂)ₙ(b₃)ₙ n!)`, written with
  Mathlib's rising factorial `ascPochhammer`. The excess `(3/2+5/2+5/2) − (1+1+1+3) = 1/2` is
  positive, so the series converges at `z = 1` (the terms are `O(n^{-3/2})`), and `tsum` is its sum.
* `K k = ∫₀^{π/2} dθ / √(1 − k² sin² θ)` (the modulus convention of the source). At the single
  point `k = 1` the integrand is not integrable, so Lean gives `K 1 = 0`; this changes neither
  integral below, because a single point has measure zero.
* `𝓘₂` is improper at `k = 1` (`1/√(1−k²)` times the logarithmic growth of `K`), but it is
  Lebesgue-integrable, so Mathlib's interval integral is the source's integral.
* `V_S` uses the source's formula with `Real.Gamma (3/4)`.

Numeric check (ExperimentEML, mpmath at 110 digits; evidence, not proof): the series, summed by
mpmath's `hyper` at `z = 1`, and the right-hand side, computed by tanh-sinh quadrature with
`K(sin t) = π / (2 agm(1, cos t))`, agree to 108 digits:
`₄F₃(1,1,1,3; 3/2,5/2,5/2; 1) = 2.3496825534750210179788076375950764561297377801174…`.
PSLQ at 100 digits finds no integer relation between this value and
`{1, π², π⁴, G, πG, π²G, π² log 2, π log 2, log 2, ζ(3), π⁴/Γ(3/4)⁴, Γ(3/4)⁴}` with small
coefficients: the relations it reports change with the precision, so they are noise.
-/

namespace OMA.S_mse_2577336

open Real

/-- Rising factorial `(a)ₙ = a (a+1) ⋯ (a+n−1)`. -/
noncomputable def poch (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a

/-- `₄F₃(1,1,1,3; 3/2,5/2,5/2; 1)` as the sum of its hypergeometric series. -/
noncomputable def F43 : ℝ :=
  ∑' n : ℕ, poch 1 n * poch 1 n * poch 1 n * poch 3 n /
    (poch (3 / 2) n * poch (5 / 2) n * poch (5 / 2) n * (n.factorial : ℝ))

/-- Complete elliptic integral of the first kind, in the modulus `k`. -/
noncomputable def K (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(π / 2), 1 / √(1 - k ^ 2 * sin θ ^ 2)

/-- `𝓘₁ = ∫₀¹ √(1−k²) arcsin(k) K(k) dk`. -/
noncomputable def I₁ : ℝ := ∫ k in (0 : ℝ)..1, √(1 - k ^ 2) * arcsin k * K k

/-- `𝓘₂ = ∫₀¹ arcsin(k) K(k) / √(1−k²) dk`. -/
noncomputable def I₂ : ℝ := ∫ k in (0 : ℝ)..1, arcsin k * K k / √(1 - k ^ 2)

/-- The source's hypervolume of `S`: `(π⁴ + 12 Γ(3/4)⁸) / (24 Γ(3/4)⁴)`. -/
noncomputable def V_S : ℝ := (π ^ 4 + 12 * Gamma (3 / 4) ^ 8) / (24 * Gamma (3 / 4) ^ 4)

theorem main :
    F43 / 27 = 1 / 12 + V_S / 16 + (3 / 24) * I₁ - (2 / 24) * I₂ := by
  sorry

end OMA.S_mse_2577336
