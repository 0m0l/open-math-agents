import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Cardinality

/-!
# A finite list of shape quantities forcing agreement of the two optima
Source: https://mathoverflow.net/questions/409981
Nandakumar R, Question 2. Credit: @PianothShaveck

The question places no continuity or finite-precision restriction on the
quantities. We give one bounded monotone real-valued geometric invariant.
It is a weighted packing statistic. Given a dense sequence in the plane,
enumerate its finite indexed point patterns. Choose pattern n with probability
(2/3)(1/3)^n. The quantity is the probability that a rigid copy fits in the
body. This uses all scales and need not be continuous. The geometric weights
make the individual answers recoverable from the exact real number.

Bodies are compact convex planar regions with nonempty interior. Fix the
first body and vary the relative position of the second, allowing translations,
rotations and reflections, as in the referenced MO 357124. Prove existence
and the assertion for every maximizing position. No prescribed area or
perimeter is needed for this question.
-/

namespace OMA.S_mo_409981

open MeasureTheory Set
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Motion := (Plane ≃ₗᵢ[ℝ] Plane) × Plane

noncomputable def move (m : Motion) (x : Plane) := m.1 x + m.2

def Body (K : Set Plane) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

def Fits (q : ℕ → Plane) (S : Finset ℕ) (K : Set Plane) : Prop :=
  ∃ m : Motion, ∀ i ∈ S, move m (q i) ∈ K

noncomputable def score (q : ℕ → Plane) (tests : ℕ → Finset ℕ) (K : Set Plane) : ℝ := by
  classical
  exact (2/3) * Cardinal.cantorFunction (1/3) (fun n => decide (Fits q (tests n) K))

noncomputable def overlap (K L : Set Plane) (m : Motion) :=
  volume (K ∩ move m '' L)

noncomputable def hullArea (K L : Set Plane) (m : Motion) :=
  volume (convexHull ℝ (K ∪ move m '' L))

theorem main : ∃ F : Set Plane → ℝ,
    (∀ K L, K ⊆ L → F K ≤ F L) ∧ (∀ K m, F (move m '' K) = F K) ∧
    (∃ q tests, DenseRange q ∧ Function.Surjective tests ∧ F = score q tests) ∧
    ∀ K L, Body K → Body L → F K = F L →
      (∃ m, ∀ n, overlap K L n ≤ overlap K L m) ∧
      ∀ m, (∀ n, overlap K L n ≤ overlap K L m) →
        move m '' L = K ∧ ∀ n, hullArea K L m ≤ hullArea K L n := by
  sorry

end OMA.S_mo_409981
