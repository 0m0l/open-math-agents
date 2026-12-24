import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
Source: https://mathoverflow.net/questions/492293
Credit: @Kay0k1

At the centre of any complex norm ball the infinitesimal Kobayashi
pseudonorm equals the defining norm. We use the disk definition, with
the Poincare norm at zero normalized to one and scalar zero permitted
for the zero vector. Consequently the product of any two nontrivial
complex norm balls cannot have Riemannian Kobayashi metric: already at
zero no real bilinear form has the required diagonal. This covers
polydisks of dimension at least two and gives a bounded-domain
obstruction, not a classification of compact complex manifolds.
-/

namespace OMA.S_mo_492293

open Metric

noncomputable def kob {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) : ℝ :=
  sInf {r : ℝ | ∃ (c : ℂ) (f : ℂ → E), r = ‖c‖ ∧ f 0 = 0 ∧
    DifferentiableOn ℂ f (ball 0 1) ∧ Set.MapsTo f (ball 0 1) (ball 0 1) ∧
    c • deriv f 0 = v}

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E), kob v = ‖v‖) ∧
    (∀ (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
      [NormedSpace ℂ E] [NormedSpace ℂ F] [Nontrivial E] [Nontrivial F],
      ¬ ∃ B : E × F →ₗ[ℝ] E × F →ₗ[ℝ] ℝ, ∀ v, B v v = kob v ^ 2) := by
  sorry

end OMA.S_mo_492293
