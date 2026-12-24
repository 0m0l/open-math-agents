import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Existence and uniqueness of solutions for a nonlinear elliptic PDE

Source: https://mathoverflow.net/questions/203729

Given a smooth nonnegative function `E : ℝ × (ℝ / ℤ) → ℝ` decaying exponentially together with
all derivatives as `|s| → ∞`, and real constants `aMinus`, `aPlus` satisfying the compatibility
condition `exp aMinus - exp aPlus = ∫_{ℝ × (ℝ / ℤ)} E(s, t) ds dt`, does there always exist a
unique smooth solution `f : ℝ × (ℝ / ℤ) → ℝ` of the nonlinear elliptic PDE
`∂_s^2 f + ∂_t^2 f - exp f * ∂_s f = E(s, t)` satisfying `lim_{s → -∞} f(s, t) = aMinus` and
`lim_{s → +∞} f(s, t) = aPlus`?
-/

namespace OMA.S_mo_203729

/-- The canonical lift of a function on the cylinder `ℝ × (ℝ / ℤ)` to `ℝ × ℝ`. -/
def cylinderLift (g : ℝ → AddCircle (1 : ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  g p.1 (p.2 : AddCircle (1 : ℝ))

/-- A function `E` on `ℝ × (ℝ / ℤ)` is smooth and decays exponentially together with all
derivatives as `|s| → ∞`. -/
def IsSmoothExpDecaying (E : ℝ → AddCircle (1 : ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (cylinderLift E) ∧
    ∀ k : ℕ, ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ s t : ℝ,
      ‖iteratedFDeriv ℝ k (cylinderLift E) (s, t)‖ ≤ C * Real.exp (-α * |s|)

/-- A smooth function `f` on `ℝ × (ℝ / ℤ)` solves `Δf - e^f ∂_s f = E` (with `Δ = ∂_s^2 + ∂_t^2`)
and satisfies `lim_{s → -∞} f(s, t) = aMinus` and `lim_{s → +∞} f(s, t) = aPlus`. -/
def IsCylinderPDESolution (E : ℝ → AddCircle (1 : ℝ) → ℝ) (aMinus aPlus : ℝ)
    (f : ℝ → AddCircle (1 : ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (cylinderLift f) ∧
    (∀ s t : ℝ,
      iteratedDeriv 2 (fun x => cylinderLift f (x, t)) s +
        iteratedDeriv 2 (fun y => cylinderLift f (s, y)) t -
        Real.exp (cylinderLift f (s, t)) * deriv (fun x => cylinderLift f (x, t)) s =
        cylinderLift E (s, t)) ∧
    Filter.Tendsto (Function.uncurry f) (Filter.comap Prod.fst Filter.atBot) (nhds aMinus) ∧
    Filter.Tendsto (Function.uncurry f) (Filter.comap Prod.fst Filter.atTop) (nhds aPlus)

theorem main :
    ∀ (E : ℝ → AddCircle (1 : ℝ) → ℝ) (aMinus aPlus : ℝ),
      IsSmoothExpDecaying E →
      (∀ s : ℝ, ∀ t : AddCircle (1 : ℝ), 0 ≤ E s t) →
      Real.exp aMinus - Real.exp aPlus = ∫ p : ℝ × AddCircle (1 : ℝ), E p.1 p.2 →
      ∃! f : ℝ → AddCircle (1 : ℝ) → ℝ, IsCylinderPDESolution E aMinus aPlus f := by
  sorry

end OMA.S_mo_203729
