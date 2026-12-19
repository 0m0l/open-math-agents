import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The first spherical harmonic kernel of the fractional linearization

Source: https://mathoverflow.net/questions/495969
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

We state the degree-one case of Frank–Lenzmann–Silvestre, Lemma 7.2,
for the smooth centered representative of a positive ground state.
The scalar p in the question is α+1 in that paper. The kernel is
specified by the weak form of the linearized operator in Hˢ. Functions
in the degree-one sector have angular dependence spanned by the
coordinate functions xᵢ/|x|.
-/

namespace OMA.S_mo_495969

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def normalization (n : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s) * s * Real.Gamma ((n : ℝ) / 2 + s) /
    (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (1 - s))

def HasEnergy {n : ℕ} (s : ℝ) (u : Space n → ℝ) : Prop :=
  MemLp u 2 volume ∧
    Integrable (fun xy : Space n × Space n =>
      (u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
      (volume.prod volume)

def energy {n : ℕ} (s : ℝ) (u v : Space n → ℝ) : ℝ :=
  normalization n s / 2 *
    ∫ xy : Space n × Space n,
      ((u xy.1 - u xy.2) * (v xy.1 - v xy.2)) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
      ∂(volume.prod volume)

def linearized {n : ℕ} (s p : ℝ) (Q u v : Space n → ℝ) : ℝ :=
  energy s u v + ∫ x, (1 - p * Q x ^ (p - 1)) * u x * v x

def IsGroundState {n : ℕ} (s p : ℝ) (Q : Space n → ℝ) : Prop :=
  HasEnergy s Q ∧ ContDiff ℝ ∞ Q ∧ (∀ x, 0 < Q x) ∧
  (∃ q : ℝ → ℝ, ∀ x, Q x = q ‖x‖) ∧
  (∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    energy s Q φ + (∫ x, (Q x - Q x ^ p) * φ x) = 0) ∧
  (∃ u : Space n → ℝ, HasEnergy s u ∧ linearized s p Q u u < 0) ∧
  ¬ (∃ u v : Space n → ℝ, HasEnergy s u ∧ HasEnergy s v ∧
    ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      linearized s p Q (a • u + b • v) (a • u + b • v) < 0)

def IsDegreeOne {n : ℕ} (v : Space n → ℝ) : Prop :=
  ∃ a : Fin n → ℝ → ℝ,
    (∀ i, Measurable (a i)) ∧
    v =ᵐ[volume] fun x => ∑ i, a i ‖x‖ * (x i / ‖x‖)

theorem main :
    ∀ (n : ℕ) (s p : ℝ), 2 ≤ n → 0 < s → s < 1 → 2 * s < (n : ℝ) →
      1 < p → p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s) →
      ∀ Q : Space n → ℝ, IsGroundState s p Q →
        ∀ v : Space n → ℝ, HasEnergy s v → IsDegreeOne v →
          ((∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            linearized s p Q v φ = 0) ↔
            ∃ c : Fin n → ℝ, v =ᵐ[volume] fun x =>
              ∑ i, c i * fderiv ℝ Q x (EuclideanSpace.single i 1)) := by
  sorry

end

end OMA.S_mo_495969
