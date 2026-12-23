import OMAStatements.S_mo_403839

/-!
# Reduction of `mo-403839`

Splits the integrability side conditions and the two big-O asymptotic bounds into three independent hypotheses.
-/

namespace OMA.R_mo_403839_R1

open Filter MeasureTheory OMA.S_mo_403839
open scoped Asymptotics

/-- Eventual integrability on `(0, x)` and `(x, ∞)`. -/
def H1 : Prop :=
  ∀ᶠ x : ℝ in atTop,
    IntervalIntegrable (fun t => primeCountingError t / t) volume 0 x ∧
    IntegrableOn (fun t => primeCountingError t / t ^ 2) (Set.Ioi x)

/-- Asymptotic bound for the integral on `(0, x)`. -/
def H2 : Prop :=
  (fun x : ℝ => ∫ t in (0 : ℝ)..x, primeCountingError t / t)
    =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (Real.log (Real.log x)) / Real.log x)

/-- Asymptotic bound for the integral on `(x, ∞)`. -/
def H3 : Prop :=
  (fun x : ℝ => ∫ t in Set.Ioi x, primeCountingError t / t ^ 2)
    =O[atTop] (fun x : ℝ => Real.log (Real.log (Real.log x)) / (Real.sqrt x * Real.log x))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_403839.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_403839_R1
