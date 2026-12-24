import Mathlib

/-!
Source: https://mathoverflow.net/questions/401674

On the exterior of the unit ball in three dimensions, the question prescribes
decaying classical solutions with the common Robin datum h. The forcing is
zero for u₀, the radial extension of the boundary trace of u₀ minus
C = sup |u₀| for u₁, and the radial extension of the previous boundary
trace for every subsequent term. The question asks about bounded boundary
L² norms, a uniform lower bound in the exterior, or convergence in a
weighted Sobolev or Hölder space.

The prescribed construction is possible only for zero boundary data:
any sequence satisfying it is identically zero on the exterior. Thus for
nonzero data there is no sequence to which the three questions apply.
For a sequence satisfying the prescription, all terms are zero and all
three properties hold. The claimed uniqueness of the initial homogeneous
Robin problem is used only as an assumption of the prescription.
-/

namespace OMA.S_mo_401674

open Set
open scoped ContDiff

abbrev Point := EuclideanSpace ℝ (Fin 3)

def exterior : Set Point := {x | 1 ≤ ‖x‖}

def interior : Set Point := {x | 1 < ‖x‖}

def boundary : Set Point := {x | ‖x‖ = 1}

noncomputable def direction (x : Point) : Point := ‖x‖⁻¹ • x

/-- The Laplacian as the sum of the three coordinate second derivatives. -/
noncomputable def lap (u : Point → ℝ) (x : Point) : ℝ :=
  ∑ i : Fin 3, deriv (deriv (fun t : ℝ => u (x + t • EuclideanSpace.basisFun (Fin 3) ℝ i))) 0

def Decays (u : Point → ℝ) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ x : Point, R ≤ ‖x‖ → |u x| < ε

noncomputable def robin (u : Point → ℝ) (p : Point) : ℝ :=
  5 * u p + derivWithin (fun r : ℝ => u (r • p)) (Ici 1) 1

/-- The forcing g is stored by its values on the unit sphere. -/
def Solves (h g u : Point → ℝ) : Prop :=
  ContDiffOn ℝ 2 u interior ∧
    ContinuousOn u exterior ∧
    Decays u ∧
    (∀ x ∈ interior, -lap u x + u x / ‖x‖ ^ 2 = g (direction x)) ∧
    (∀ p ∈ boundary, DifferentiableWithinAt ℝ (fun r : ℝ => u (r • p)) (Ici 1) 1 ∧
      robin u p = h p)

def forcing (u : ℕ → Point → ℝ) (C : ℝ) : ℕ → Point → ℝ
  | 0 => 0
  | 1 => fun p => u 0 p - C
  | n + 2 => u (n + 1)

theorem main :
    ∀ (h : Point → ℝ), ContDiffOn ℝ ∞ h boundary →
    ∀ (u : ℕ → Point → ℝ) (C : ℝ),
    IsLUB ((fun x => |u 0 x|) '' exterior) C →
    (∀ n, Solves h (forcing u C n) (u n)) →
    (∀ v, Solves h 0 v → EqOn v (u 0) exterior) →
    EqOn h 0 boundary ∧ ∀ n, EqOn (u n) 0 exterior := by
  sorry

end OMA.S_mo_401674
