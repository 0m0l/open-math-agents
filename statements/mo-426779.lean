import Mathlib

/-!
# Perelman's inequality for DER

Source: https://mathoverflow.net/questions/426779
The diameter bound is the one in Burago–Gromov–Perelman's convention for
complete spaces of curvature at least one (Definition 2.3 and Theorem 3.6
of *A. D. Alexandrov spaces with curvature bounded below*).
For these spaces the Euclidean cone has curvature bounded below by zero,
so its finite point arrays have Euclidean comparison arrays.
This is the cone theorem and the (1+n)-point comparison theorem in
Alexander–Kapovitch–Petrunin, *Alexandrov geometry: foundations*,
https://arxiv.org/abs/1903.08539, Theorems 11.6(a) and 10.8.
The curvature hypothesis below expresses that comparison on the cone,
with cone points represented by a radius and a direction.
DER elements retain their finite weighted presentations, as in Definition 2.1
of Perelman's *Elements of Morse theory on Aleksandrov spaces*.
-/

open scoped BigOperators NNReal

namespace OMA.S_mo_426779

/-- Squared Euclidean distance in the comparison space of dimension `n`. -/
def euclideanSq {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ k, (u k - v k) ^ 2

/-- Squared distance on the Euclidean cone over an angular metric space. -/
noncomputable def coneSq {X : Type*} [MetricSpace X] (u v : ℝ≥0 × X) : ℝ :=
  (u.1 : ℝ) ^ 2 + (v.1 : ℝ) ^ 2 -
    2 * (u.1 : ℝ) * (v.1 : ℝ) * Real.cos (dist u.2 v.2)

/-- Euclidean (1+n)-point comparison on the cone, centered at any cone point. -/
def ConeComparison (X : Type*) [MetricSpace X] : Prop :=
  ∀ (n : ℕ) (p : ℝ≥0 × X) (x : Fin n → ℝ≥0 × X),
    ∃ y : Fin n → Fin n → ℝ,
      (∀ i, euclideanSq (y i) 0 = coneSq (x i) p) ∧
      (∀ i j, coneSq (x i) (x j) ≤ euclideanSq (y i) (y j))

structure DER (X : Type*) [MetricSpace X] where
  n : ℕ
  support : Fin n → Set X
  compact : ∀ i, IsCompact (support i)
  nonempty : ∀ i, (support i).Nonempty
  weight : Fin n → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  sum_le_one : ∑ i, weight i ≤ 1

def distances {X : Type*} [MetricSpace X] (A B : Set X) : Set ℝ :=
  {r | ∃ x ∈ A, ∃ y ∈ B, r = dist x y}

noncomputable def pairing {X : Type*} [MetricSpace X] (f g : DER X) : ℝ :=
  ∑ i, ∑ j, f.weight i * g.weight j *
    Real.cos (sInf (distances (f.support i) (g.support j)))

theorem main : ∀ (X : Type) [MetricSpace X],
    (∀ x y : X, dist x y ≤ Real.pi) →
    ConeComparison X →
    ∀ f : DER X, (sInf (Set.range (pairing f))) ^ 2 ≤ pairing f f := by
  sorry

end OMA.S_mo_426779
