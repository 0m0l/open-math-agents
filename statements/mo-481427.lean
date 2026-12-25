import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Carleson measures and vanishing-area sets on the bidisc (MathOverflow 481427)

Let `𝕋² = {(ζ₁, ζ₂) ∈ ℂ² : ‖ζ₁‖ = ‖ζ₂‖ = 1}` be the distinguished boundary of the open bidisc
`𝔻² = {(z₁, z₂) ∈ ℂ² : ‖z₁‖ < 1 ∧ ‖z₂‖ < 1}`. For a boundary arc `I ⊆ 𝕋` of angular length
`δ ∈ (0, 2π]`, write `S(I) = {z ∈ 𝔻 : 1 - δ < ‖z‖ < 1, z / ‖z‖ ∈ I}` (including `0` when `δ > 1`),
and for an open set `V ⊆ 𝕋²` define its Chang–Jafari Carleson region
`S(V) = ⋃_{I₁ × I₂ ⊆ V} S(I₁) × S(I₂)`.

MathOverflow 481427 asks about the claim in the proof of Theorem 2.3 of F. Jafari,
*Carleson measures in Hardy and weighted Bergman spaces of polydiscs*, Proc. Amer. Math. Soc.
112 (1991), 771–781: for a finite positive Borel Carleson measure `μ` on `𝔻²`, if there exist
`ε > 0` and a sequence of (connected) open sets `V_j ⊆ 𝕋²` with `|V_j| → 0` and
`μ(S(V_j)) > ε |V_j|` for all `j`, must there exist `ε' > 0` and a sequence of product arc
rectangles `R_j = I_{1,j} × I_{2,j} ⊆ 𝕋²` with `|R_j| → 0` and `μ(S(R_j)) > ε' |R_j|` for all `j`?

Reference: https://mathoverflow.net/questions/481427
-/

namespace OMA.S_mo_481427

/-- The distinguished boundary `𝕋² = {(ζ₁, ζ₂) ∈ ℂ² : ‖ζ₁‖ = 1 ∧ ‖ζ₂‖ = 1}` of the bidisc. -/
def unitTorus : Set (ℂ × ℂ) :=
  {ζ | ‖ζ.1‖ = 1 ∧ ‖ζ.2‖ = 1}

/-- `IsTorusArc I δ` means that `I` is an open arc of the unit circle `𝕋` of angular length
`δ ∈ (0, 2π]` (including the full unit circle with `δ = 2π`). -/
def IsTorusArc (I : Set ℂ) (δ : ℝ) : Prop :=
  (0 < δ ∧ δ ≤ 2 * Real.pi ∧
    ∃ θ₀ : ℝ, I = {w | ∃ θ : ℝ, |θ - θ₀| < δ / 2 ∧ w = Complex.exp (θ * Complex.I)}) ∨
  (δ = 2 * Real.pi ∧ I = {w | ‖w‖ = 1})

/-- A product arc rectangle `R = I₁ × I₂ ⊆ 𝕋²` formed by two open arcs of the unit circle. -/
def IsArcRectangle (R : Set (ℂ × ℂ)) : Prop :=
  ∃ (I₁ I₂ : Set ℂ) (δ₁ δ₂ : ℝ), IsTorusArc I₁ δ₁ ∧ IsTorusArc I₂ δ₂ ∧ R = I₁ ×ˢ I₂

/-- The one-variable Carleson box `S(I)` over a boundary arc `I` of angular length `δ`. -/
def arcCarlesonBox (I : Set ℂ) (δ : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ 1 - δ < ‖z‖ ∧ (z = 0 ∨ z / (‖z‖ : ℂ) ∈ I)}

/-- The Chang–Jafari Carleson region `S(V) = ⋃_{I₁ × I₂ ⊆ V} S(I₁) × S(I₂)` over `V ⊆ 𝕋²`. -/
def bidiscCarlesonRegion (V : Set (ℂ × ℂ)) : Set (ℂ × ℂ) :=
  {z | ∃ (I₁ I₂ : Set ℂ) (δ₁ δ₂ : ℝ),
    IsTorusArc I₁ δ₁ ∧ IsTorusArc I₂ δ₂ ∧ I₁ ×ˢ I₂ ⊆ V ∧
    z ∈ arcCarlesonBox I₁ δ₁ ×ˢ arcCarlesonBox I₂ δ₂}

/-- Two-dimensional Lebesgue area `|V|` of a subset `V ⊆ 𝕋²` via `[0, 2π)² → 𝕋²`. -/
noncomputable def torusArea (V : Set (ℂ × ℂ)) : ENNReal :=
  MeasureTheory.volume
    {θ : ℝ × ℝ | θ.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ θ.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      (Complex.exp (θ.1 * Complex.I), Complex.exp (θ.2 * Complex.I)) ∈ V}

/-- Chang's open-set Carleson measure condition on a positive Borel measure supported on `𝔻²`. -/
def IsBidiscCarlesonMeasure (μ : MeasureTheory.Measure (ℂ × ℂ)) : Prop :=
  μ {z | 1 ≤ ‖z.1‖ ∨ 1 ≤ ‖z.2‖} = 0 ∧
    ∃ C : ENNReal, C ≠ ⊤ ∧
      ∀ V : Set (ℂ × ℂ), V ⊆ unitTorus → IsOpen ((Subtype.val : unitTorus → ℂ × ℂ) ⁻¹' V) →
        μ (bidiscCarlesonRegion V) ≤ C * torusArea V

/-- Claim from the proof of Theorem 2.3 in Jafari (1991), questioned in MathOverflow 481427. -/
theorem main :
    ∀ μ : MeasureTheory.Measure (ℂ × ℂ),
      MeasureTheory.IsFiniteMeasure μ →
      IsBidiscCarlesonMeasure μ →
      ∀ (ε : ℝ) (V : ℕ → Set (ℂ × ℂ)),
        0 < ε →
        (∀ j, V j ⊆ unitTorus) →
        (∀ j, IsOpen ((Subtype.val : unitTorus → ℂ × ℂ) ⁻¹' V j)) →
        (∀ j, IsConnected (V j)) →
        Filter.Tendsto (fun j => torusArea (V j)) Filter.atTop (nhds 0) →
        (∀ j, ENNReal.ofReal ε * torusArea (V j) < μ (bidiscCarlesonRegion (V j))) →
        ∃ (ε' : ℝ) (R : ℕ → Set (ℂ × ℂ)),
          0 < ε' ∧
          (∀ j, IsArcRectangle (R j)) ∧
          Filter.Tendsto (fun j => torusArea (R j)) Filter.atTop (nhds 0) ∧
          (∀ j, ENNReal.ofReal ε' * torusArea (R j) < μ (bidiscCarlesonRegion (R j))) := by
  sorry

end OMA.S_mo_481427
