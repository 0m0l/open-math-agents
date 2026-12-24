import Mathlib

/-!
Source: https://mathoverflow.net/questions/135747

For GL(2) over a local field, let πₙ be irreducible unitary representations and π
a unitary representation. The question asks whether these conditions are equivalent:
1. Every matrix coefficient of π is a locally uniform limit of matrix coefficients of πₙ.
2. The local L-functions and epsilon factors of πₙ converge to those of π at every
   complex parameter for some or each fixed additive character.
3. The character distributions converge pointwise on smooth compactly supported test functions.

We state the specialization to finite-dimensional representations over the local field ℝ.
We ask whether a truth value for (2) can make (1), (2), and (3) equivalent. A negative
answer in this specialization refutes the proposed equivalence for either quantifier on
the additive character, independently of how local factors are defined for reducible limits.
-/

namespace OMA.S_mo_135747

open scoped Matrix.Norms.Operator ContDiff
open Filter MeasureTheory

abbrev Ambient := Matrix (Fin 2) (Fin 2) ℝ
abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℝ

local instance : MeasurableSpace G := borel G

/-- A continuous unitary representation on the standard complex space of dimension d. -/
structure Rep (d : ℕ) where
  action : G →* Matrix.unitaryGroup (Fin d) ℂ
  continuous_action : Continuous action

def Irreducible {d : ℕ} (ρ : Rep d) : Prop :=
  0 < d ∧ ∀ W : Submodule ℂ (Fin d → ℂ),
    (∀ (g : G) (v : Fin d → ℂ), v ∈ W → (ρ.action g).val.mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤

def coefficient {d : ℕ} (ρ : Rep d) (v w : Fin d → ℂ) (g : G) : ℂ :=
  ∑ i, star (w i) * ((ρ.action g).val.mulVec v) i

def FellConverges {d : ℕ → ℕ} {e : ℕ} (ρ : (n : ℕ) → Rep (d n)) (π : Rep e) : Prop :=
  ∀ v w : Fin e → ℂ, ∃ (v' w' : (n : ℕ) → Fin (d n) → ℂ),
    TendstoLocallyUniformly (fun n => coefficient (ρ n) (v' n) (w' n))
      (coefficient π v w) atTop

/-- Smoothness is measured in the open subset of the real matrix space. -/
def IsTestFunction (f : G → ℂ) : Prop :=
  HasCompactSupport f ∧ ∃ extension : Ambient → ℂ,
    ContDiffOn ℝ ∞ extension (Set.range (Units.val : G → Ambient)) ∧
    ∀ g : G, extension g.val = f g

noncomputable def character {d : ℕ} (ρ : Rep d) (μ : Measure G) (f : G → ℂ) : ℂ :=
  ∫ g, f g * (ρ.action g).val.trace ∂μ

def CharactersConverge {d : ℕ → ℕ} {e : ℕ} (ρ : (n : ℕ) → Rep (d n))
    (π : Rep e) (μ : Measure G) : Prop :=
  ∀ f : G → ℂ, IsTestFunction f →
    Tendsto (fun n => character (ρ n) μ f) atTop (nhds (character π μ f))

theorem main :
    ∀ {d : ℕ → ℕ} {e : ℕ} (ρ : (n : ℕ) → Rep (d n)) (π : Rep e),
      (∀ n, Irreducible (ρ n)) → 0 < e →
      ∀ (μ : Measure G) [μ.IsHaarMeasure], ∃ factorConverges : Prop,
        (FellConverges ρ π ↔ factorConverges) ∧
        (factorConverges ↔ CharactersConverge ρ π μ) := by
  sorry

end OMA.S_mo_135747
