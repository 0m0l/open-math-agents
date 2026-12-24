import Mathlib

/-!
# Constrained optimization over a trace functional

Source: https://mathoverflow.net/questions/286696
Credit: @accorneroluca, with Codex (gpt-6). Question by Ludwig.

The source asks for a “closed-form solution”. Here this means obtaining the
optimal value from the entries of the input matrix by field arithmetic and
extraction of roots, allowing complex intermediate values. The theorem gives a
negative answer to that interpretation.
-/

namespace OMA.S_mo_286696

/-- Every complex root of the characteristic polynomial has negative real part. -/
def IsHurwitz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re < 0

/-- The possible real values of the trace objective under the Lyapunov constraint. -/
def feasibleScores {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {t | ∃ X P : Matrix (Fin n) (Fin n) ℝ,
    X.PosSemidef ∧ X.trace = 1 ∧ A * P + P * A.transpose = -X ∧ (P * X).trace = t}

/-- The field inside ℂ generated over ℚ by all entries of the real input matrix. -/
noncomputable def inputField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range fun ij : Fin n × Fin n => (A ij.1 ij.2 : ℂ))

theorem main :
    ¬ (∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ, IsHurwitz A →
      ∃ t : ℝ, IsGreatest (feasibleScores A) t ∧ (t : ℂ) ∈ solvableByRad (inputField A) ℂ) := by
  sorry

end OMA.S_mo_286696
