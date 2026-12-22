import Mathlib

/-!
# MathOverflow 50914: Hausdorff codimension and removable singularities

Source: https://mathoverflow.net/questions/50914
Does real Hausdorff codimension at least three suffice for extending a
plurisubharmonic function across a relatively closed pluripolar set?
We use Hausdorff dimension for the supremum metric on complex coordinate space.
The plurisubharmonic predicate uses upper semicontinuity, excludes positive infinity,
and uses harmonic comparison at the centers of closed disks in complex lines.
The identically negative infinite function is allowed on a line. A pluripolar set
is locally contained in the negative infinite locus of a plurisubharmonic function
that is not identically negative infinite on the chosen ball. The difference
of the open domain and the set is open, which expresses relative closedness.
A nonempty set of real codimension at least three requires ambient dimension
at least two. There was no posted MathOverflow answer. The extension also follows
from Bernard Shiffman's 1972 theorem on extending plurisubharmonic functions across
sets of zero Hausdorff measure in dimension two less than the ambient real dimension.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_50914

open Set Metric InnerProductSpace
open scoped ENNReal

def PlurisubharmonicOn {n : ℕ} (f : (Fin n → ℂ) → EReal)
    (U : Set (Fin n → ℂ)) : Prop :=
  UpperSemicontinuousOn f U ∧
  (∀ x ∈ U, f x < ⊤) ∧
  ∀ (x v : Fin n → ℂ) (r : ℝ) (h : ℂ → ℝ), v ≠ 0 → 0 < r →
    MapsTo (fun z : ℂ => x + z • v) (closedBall 0 r) U →
    HarmonicContOnCl h (ball 0 r) →
    (∀ z ∈ sphere (0 : ℂ) r, f (x + z • v) ≤ (h z : EReal)) →
    f x ≤ (h 0 : EReal)

def PluripolarIn {n : ℕ} (A U : Set (Fin n → ℂ)) : Prop :=
  ∀ x ∈ A, ∃ r > (0 : ℝ), ball x r ⊆ U ∧ ∃ g : (Fin n → ℂ) → EReal,
    PlurisubharmonicOn g (ball x r) ∧ (∃ y ∈ ball x r, ⊥ < g y) ∧
    ∀ y ∈ A ∩ ball x r, g y = ⊥

theorem main : ∀ (n : ℕ) (U A : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → EReal),
    IsOpen U → A ⊆ U → IsOpen (U \ A) → PluripolarIn A U →
    (A = ∅ ∨ 2 ≤ n ∧ dimH A ≤ ((2 * n - 3 : ℕ) : ℝ≥0∞)) →
    PlurisubharmonicOn f (U \ A) →
    ∃ g : (Fin n → ℂ) → EReal, PlurisubharmonicOn g U ∧ EqOn g f (U \ A) := by
  sorry

end OMA.S_mo_50914
