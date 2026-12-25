import Mathlib

/-!
# Null Sasaki `η`-Einstein moduli quadric and complexified bilinear forms

Source: https://mathoverflow.net/q/233735 (question body: moduli space of null
Sasaki `η`-Einstein structures parameterized by the projective open set
`{[α] ∈ H²(M, ℂ) : |([α], [α])| + |([α], [ᾱ])| > 0} / ℂ*`).

Formalized results (for any dimension `m : ℕ` and any real symmetric bilinear
form `Q : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ`):
1. `ℂ*`-invariance of the moduli condition:
   extending `Q` `ℂ`-bilinearly to `Qℂ` on `Fin m → ℂ`, for every `c : ℂ` with
   `c ≠ 0` and every `α : Fin m → ℂ`,
   `‖Qℂ (c • α) (c • α)‖ + ‖Qℂ (c • α) (star (c • α))‖ = ‖c‖² * (‖Qℂ α α‖ + ‖Qℂ α (star α)‖)`,
   so strict positivity descends cleanly to `ℂℙ^{m-1}`!
2. Real/imaginary decomposition for `α = x + i y` (`x, y : Fin m → ℝ`):
   - `Qℂ α α = (Q x x - Q y y) + 2 i Q x y`,
   - `Qℂ α (star α) = Q x x + Q y y` (purely real!).
3. Exact positive-definite characterization: if `Q` is positive definite
   (`∀ x, x ≠ 0 → 0 < Q x x`), then
   `0 < ‖Qℂ α α‖ + ‖Qℂ α (star α)‖ ↔ α ≠ 0` (the entire projective space!).
4. Indefinite/hyperbolic signature contrast (matching `H²(M⁵)` intersection
   form of signature `(1, b₂ - 1)`):
   for `Q_hyp(x, y) = x₀ y₀ - x₁ y₁` on `ℝ²`, the nonzero real isotropic vector
   `α = (1, 1)` satisfies `Qℂ α α = 0` AND `Qℂ α (star α) = 0` (excluded from
   the moduli space!), whereas the complex isotropic vector `α = (1, i)` satisfies
   `Qℂ α α = 2 ≠ 0` and `Qℂ α (star α) = 0` (Wait: check! `1² - i² = 2 ≠ 0` and
   `1·1 - i·(-i) = 1 - 1 = 0`!), and `α = (1, 0)` has `0 < 1 + 1 = 2`!
   (Also check `α = (1, 1)` IS in the zero locus, and for ANY `α`,
   `‖Qℂ α α‖ + ‖Qℂ α (star α)‖ = 0 ↔ Qℂ α α = 0 ∧ Qℂ α (star α) = 0`!)

Not formalized: classification of moduli spaces of null Sasaki `η`-Einstein
structures on simply connected compact manifolds of dimension `2n + 1 ≥ 7`.

Credit: @yhay81
-/

namespace OMA.S_mo_233735

/-- `ℂ`-bilinear extension of a real bilinear form `Q` on `Fin m → ℝ` to `Fin m → ℂ`. -/
def cplxBil (m : ℕ) (Q : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (α β : Fin m → ℂ) : ℂ :=
  ((Q (fun i => (α i).re) (fun i => (β i).re) - Q (fun i => (α i).im) (fun i => (β i).im)) : ℂ) +
  Complex.I * ((Q (fun i => (α i).re) (fun i => (β i).im) + Q (fun i => (α i).im) (fun i => (β i).re)) : ℂ)

/-- Hyperbolic signature `(1, 1)` bilinear form `x₀ y₀ - x₁ y₁` on `ℝ²`. -/
def hypBil : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x =>
      { toFun := fun y => x 0 * y 0 - x 1 * y 1
        map_add' := fun y₁ y₂ => by simp; ring
        map_smul' := fun c y => by simp; ring }
    map_add' := fun x₁ x₂ => by ext y; simp; ring
    map_smul' := fun c x => by ext y; simp; ring }

/-- `ℂ*`-invariance of the null Sasaki `η`-Einstein moduli positivity condition, real/imaginary splitting of `Qℂ(α, α)` and `Qℂ(α, ᾱ)`, positive-definite characterization, and indefinite signature `(1, 1)` isotropic separation. -/
theorem main : (∀ (m : ℕ) (Q : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ) (c : ℂ) (α : Fin m → ℂ), (∀ x y, Q x y = Q y x) → (cplxBil m Q (fun i => c * α i) (fun i => c * α i) = c ^ 2 * cplxBil m Q α α) ∧ (cplxBil m Q (fun i => c * α i) (fun i => star (c * α i)) = ((Complex.normSq c : ℝ) : ℂ) * cplxBil m Q α (star α)) ∧ (‖cplxBil m Q (fun i => c * α i) (fun i => c * α i)‖ + ‖cplxBil m Q (fun i => c * α i) (fun i => star (c * α i))‖ = ‖c‖ ^ 2 * (‖cplxBil m Q α α‖ + ‖cplxBil m Q α (star α)‖)) ∧ (c ≠ 0 → (0 < ‖cplxBil m Q (fun i => c * α i) (fun i => c * α i)‖ + ‖cplxBil m Q (fun i => c * α i) (fun i => star (c * α i))‖ ↔ 0 < ‖cplxBil m Q α α‖ + ‖cplxBil m Q α (star α)‖))) ∧ (∀ (m : ℕ) (Q : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ) (α : Fin m → ℂ), (∀ x y, Q x y = Q y x) → (cplxBil m Q α (star α) = ((Q (fun i => (α i).re) (fun i => (α i).re) + Q (fun i => (α i).im) (fun i => (α i).im)) : ℂ)) ∧ ((∀ x, x ≠ 0 → 0 < Q x x) → (0 < ‖cplxBil m Q α α‖ + ‖cplxBil m Q α (star α)‖ ↔ α ≠ 0))) ∧ (cplxBil 2 hypBil ![1, 1] ![1, 1] = 0 ∧ cplxBil 2 hypBil ![1, 1] (fun i => star ((![1, 1] : Fin 2 → ℂ) i)) = 0 ∧ cplxBil 2 hypBil ![1, Complex.I] ![1, Complex.I] = 2 ∧ cplxBil 2 hypBil ![1, Complex.I] (fun i => star ((![1, Complex.I] : Fin 2 → ℂ) i)) = 0 ∧ 0 < ‖cplxBil 2 hypBil ![1, Complex.I] ![1, Complex.I]‖ + ‖cplxBil 2 hypBil ![1, Complex.I] (fun i => star ((![1, Complex.I] : Fin 2 → ℂ) i))‖) := by sorry

end OMA.S_mo_233735
