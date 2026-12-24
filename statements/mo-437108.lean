import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# MathOverflow 437108: Using a maximum principle to deduce regularity

Source: https://mathoverflow.net/questions/437108

Let `Ω ⊂ ℝ` be a bounded domain, let `T > 0`, and suppose `u ∈ C([0, T]; H²(Ω)) ∩ L²(0, T; H³(Ω))`
satisfies the one-dimensional PDE
`∂_t u = a₁(x, t) ∂_x² u + a₂(x, t) ∂_x u + a₃(x, t) u + a₄(x, t) u² + a₅(x, t)`
on `Ω × [0, T]`, where `a₁, a₂, a₃, a₄, a₅ ∈ C([0, T]; H¹(Ω))`. Does it follow that
`∂_t u ∈ C([0, T]; H¹(Ω))`?
-/

open scoped ContDiff
open MeasureTheory

namespace OMA.S_mo_437108

/-- A bounded domain `Ω ⊂ ℝ`: an open, connected, bounded subset of `ℝ` (hence nonempty). -/
def IsBoundedDomain (Ω : Set ℝ) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω

/-- Membership in `L²(Ω)` with respect to one-dimensional Lebesgue measure restricted to `Ω`. -/
def InL2 (Ω : Set ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict Ω)

/-- `df` is the weak spatial derivative of `f` on `Ω`, tested against every `φ ∈ C_c^∞(Ω)`. -/
def IsWeakDeriv (Ω : Set ℝ) (f df : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * deriv φ x = -∫ x in Ω, df x * φ x

/-- `f ∈ H¹(Ω)` with weak derivative `df ∈ L²(Ω)`. -/
def IsH1Pair (Ω : Set ℝ) (f df : ℝ → ℝ) : Prop :=
  InL2 Ω f ∧ InL2 Ω df ∧ IsWeakDeriv Ω f df

/-- `f ∈ H²(Ω)` with first and second weak derivatives `df, d2f ∈ L²(Ω)`. -/
def IsH2Triple (Ω : Set ℝ) (f df d2f : ℝ → ℝ) : Prop :=
  IsH1Pair Ω f df ∧ IsH1Pair Ω df d2f

/-- `f ∈ H³(Ω)` with first, second, and third weak derivatives `df, d2f, d3f ∈ L²(Ω)`. -/
def IsH3Quad (Ω : Set ℝ) (f df d2f d3f : ℝ → ℝ) : Prop :=
  IsH2Triple Ω f df d2f ∧ IsH1Pair Ω d2f d3f

/-- Membership in `C([0, T]; L²(Ω))`. -/
def ContTimeL2 (Ω : Set ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, InL2 Ω (fun x => v x t)) ∧
    ∀ t₀ ∈ Set.Icc 0 T,
      Filter.Tendsto (fun t => ∫ x in Ω, (v x t - v x t₀) ^ 2)
        (nhdsWithin t₀ (Set.Icc 0 T)) (nhds 0)

/-- Membership in `C([0, T]; H¹(Ω))`. -/
def ContTimeH1 (Ω : Set ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∃ dv : ℝ → ℝ → ℝ,
    (∀ t ∈ Set.Icc 0 T, IsH1Pair Ω (fun x => v x t) (fun x => dv x t)) ∧
    ContTimeL2 Ω T v ∧ ContTimeL2 Ω T dv

/-- Membership in `C([0, T]; H²(Ω))` with first and second weak spatial derivatives `ux, uxx`. -/
def ContTimeH2With (Ω : Set ℝ) (T : ℝ) (u ux uxx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, IsH2Triple Ω (fun x => u x t) (fun x => ux x t) (fun x => uxx x t)) ∧
    ContTimeL2 Ω T u ∧ ContTimeL2 Ω T ux ∧ ContTimeL2 Ω T uxx

/-- Weak `L²(Ω)`-measurability on `(0, T)` (equivalent to Bochner strong measurability by
separability of `L²(Ω)`). -/
def WeaklyMeasurableL2 (Ω : Set ℝ) (T : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, InL2 Ω ψ →
    AEStronglyMeasurable (fun t => ∫ x in Ω, w x t * ψ x) (volume.restrict (Set.Ioo 0 T))

/-- Membership in the Bochner space `L²(0, T; H³(Ω))`. -/
def InL2TimeH3 (Ω : Set ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ ux uxx uxxx : ℝ → ℝ → ℝ,
    (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      IsH3Quad Ω (fun x => u x t) (fun x => ux x t) (fun x => uxx x t) (fun x => uxxx x t)) ∧
    WeaklyMeasurableL2 Ω T u ∧ WeaklyMeasurableL2 Ω T ux ∧
    WeaklyMeasurableL2 Ω T uxx ∧ WeaklyMeasurableL2 Ω T uxxx ∧
    IntegrableOn
      (fun t => ∫ x in Ω, (u x t) ^ 2 + (ux x t) ^ 2 + (uxx x t) ^ 2 + (uxxx x t) ^ 2)
      (Set.Ioo 0 T) volume

/-- `ut` is the weak time derivative `∂_t u` of `u` on `Ω × (0, T)`. -/
def IsWeakTimeDeriv (Ω : Set ℝ) (T : ℝ) (u ut : ℝ → ℝ → ℝ) : Prop :=
  ∀ (φ ψ : ℝ → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo 0 T →
      ∫ t in Set.Ioo 0 T, (∫ x in Ω, u x t * φ x) * deriv ψ t =
        -∫ t in Set.Ioo 0 T, (∫ x in Ω, ut x t * φ x) * ψ t

/-- `u` satisfies `∂_t u = a₁ ∂_x² u + a₂ ∂_x u + a₃ u + a₄ u² + a₅` on `Ω × [0, T]` with weak
spatial derivatives `ux, uxx` and weak time derivative `ut`. -/
def SatisfiesPDE (Ω : Set ℝ) (T : ℝ)
    (u ux uxx ut a₁ a₂ a₃ a₄ a₅ : ℝ → ℝ → ℝ) : Prop :=
  IsWeakTimeDeriv Ω T u ut ∧
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω),
      ut x t = a₁ x t * uxx x t + a₂ x t * ux x t + a₃ x t * u x t +
        a₄ x t * (u x t) ^ 2 + a₅ x t

/-- For every bounded domain `Ω ⊂ ℝ`, every `T > 0`, every
`u ∈ C([0, T]; H²(Ω)) ∩ L²(0, T; H³(Ω))`, and all coefficients `a₁, …, a₅ ∈ C([0, T]; H¹(Ω))`,
if `∂_t u = a₁ ∂_x² u + a₂ ∂_x u + a₃ u + a₄ u² + a₅` on `Ω × [0, T]`, then `∂_t u` admits a
representative in `C([0, T]; H¹(Ω))`. -/
theorem main :
    ∀ (Ω : Set ℝ) (T : ℝ),
      IsBoundedDomain Ω → 0 < T →
      ∀ (u ux uxx ut a₁ a₂ a₃ a₄ a₅ : ℝ → ℝ → ℝ),
        ContTimeH2With Ω T u ux uxx →
        InL2TimeH3 Ω T u →
        ContTimeH1 Ω T a₁ → ContTimeH1 Ω T a₂ → ContTimeH1 Ω T a₃ →
        ContTimeH1 Ω T a₄ → ContTimeH1 Ω T a₅ →
        SatisfiesPDE Ω T u ux uxx ut a₁ a₂ a₃ a₄ a₅ →
        ∃ vt : ℝ → ℝ → ℝ, IsWeakTimeDeriv Ω T u vt ∧ ContTimeH1 Ω T vt := by
  sorry

end OMA.S_mo_437108
