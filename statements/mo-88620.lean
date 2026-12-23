import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# MathOverflow 88620
Source: https://mathoverflow.net/questions/88620
Credit: @agi2029

The question: Runge-Kutta methods adapted to Lie groups (Munthe-Kaas) keep a
coupled ODE on SU(N), but how does one build *embedded* pairs (two methods
sharing stages, whose difference drives an adaptive step size) on the group?

Answer stated below, for any ODE Y' = A(t, Y) Y on SU(n) with A(t, Y) in the
Lie algebra su(n) (skew-Hermitian, trace 0) whenever Y is in SU(n), and A
twice continuously differentiable on time x matrices. One step of
size h from (t0, Y0) uses the stage k1 = A(t0, Y0) twice:
  low  = exp(h k1) Y0                                 (Lie-Euler, order 1)
  half = exp((h/2) k1) Y0
  high = exp(h A(t0 + h/2, half)) Y0                  (exponential midpoint,
                                                       RKMK order 2)
Then: (1) low, half and high lie in SU(n) for every h (exactly, no projection);
(2) for 0 <= h <= delta the local errors against the exact solution are at
most C h^2 (low) and C h^3 (high); (3) hence the computable estimate
|high - low| equals the true error of the low step up to C h^3, and halving
the step from any H makes both the estimate and the true error of the step
below any tolerance. Norm: the l-infinity operator norm on matrices (any norm
gives the same statements with other constants).
Higher-order pairs follow the same pattern (RKMK applied to a classical
embedded pair); they are not formalized here.
-/
namespace OMA.S_mo_88620
open NormedSpace

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The l-infinity operator norm on matrices (local to this file). -/
noncomputable local instance matNormedRing {n : ℕ} : NormedRing (Mat n) := Matrix.linftyOpNormedRing
noncomputable local instance matNormedAlgebra {n : ℕ} : NormedAlgebra ℝ (Mat n) := Matrix.linftyOpNormedAlgebra

/-- The Lie algebra su(n): skew-Hermitian matrices of trace zero. -/
def su (n : ℕ) : Set (Mat n) := {X | X.conjTranspose = -X ∧ X.trace = 0}

/-- The group SU(n). -/
def SU (n : ℕ) : Set (Mat n) := {Y | Y ∈ Matrix.specialUnitaryGroup (Fin n) ℂ}

noncomputable def low {n : ℕ} (A : ℝ → Mat n → Mat n) (t0 : ℝ) (Y0 : Mat n) (h : ℝ) : Mat n :=
  exp (h • A t0 Y0) * Y0

noncomputable def half {n : ℕ} (A : ℝ → Mat n → Mat n) (t0 : ℝ) (Y0 : Mat n) (h : ℝ) : Mat n :=
  exp ((h / 2) • A t0 Y0) * Y0

noncomputable def high {n : ℕ} (A : ℝ → Mat n → Mat n) (t0 : ℝ) (Y0 : Mat n) (h : ℝ) : Mat n :=
  exp (h • A (t0 + h / 2) (half A t0 Y0 h)) * Y0

theorem main : ∀ (n : ℕ) (A : ℝ → Mat n → Mat n) (Y : ℝ → Mat n) (t0 : ℝ),
    ContDiff ℝ 2 (fun p : ℝ × Mat n => A p.1 p.2) →
    (∀ t, ∀ X ∈ SU n, A t X ∈ su n) →
    (∀ t, HasDerivAt Y (A t (Y t) * Y t) t) →
    Y t0 ∈ SU n →
    (∀ h : ℝ, low A t0 (Y t0) h ∈ SU n ∧ half A t0 (Y t0) h ∈ SU n ∧
      high A t0 (Y t0) h ∈ SU n) ∧
    ∃ C δ : ℝ, 0 < δ ∧
      (∀ h, 0 ≤ h → h ≤ δ →
        ‖Y (t0 + h) - low A t0 (Y t0) h‖ ≤ C * h ^ 2 ∧
        ‖Y (t0 + h) - high A t0 (Y t0) h‖ ≤ C * h ^ 3 ∧
        |‖high A t0 (Y t0) h - low A t0 (Y t0) h‖ - ‖Y (t0 + h) - low A t0 (Y t0) h‖|
          ≤ C * h ^ 3) ∧
      ∀ tol H : ℝ, 0 < tol → 0 < H → ∃ j : ℕ,
        ‖high A t0 (Y t0) (H / 2 ^ j) - low A t0 (Y t0) (H / 2 ^ j)‖ ≤ tol ∧
        ‖Y (t0 + H / 2 ^ j) - low A t0 (Y t0) (H / 2 ^ j)‖ ≤ tol := by
  sorry
end OMA.S_mo_88620
