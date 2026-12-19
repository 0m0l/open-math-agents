import Mathlib

/-!
https://mathoverflow.net/questions/359650

The question asks whether Maggi's formula for the Gauss–Green measure of the
intersection of a finite-perimeter set with a half-space (Exercise 15.3) still
holds for sets of finite perimeter in an arbitrary open set, and why the
density-one set from the general intersection formula does not appear in it.
The theorem proves the formula inside the open set for almost every level, and,
for the second point, that almost every horizontal section of the set agrees
almost everywhere with the section of its density-one points. Choose orthonormal coordinates
along the specified unit normal and its orthogonal complement. The first
coordinate is height, and Lebesgue measure on the remaining coordinates is
surface measure on a horizontal hyperplane. The product norm defines the
same density-one points as Euclidean balls, by comparison of concentric balls.
The normal is represented by its components and the positive measure by
perimeter. Their Gauss–Green identity against compactly supported scalar tests
is the weak definition, using one coordinate direction at a time. The resulting
measure identity is local to the open set. The exceptional levels are common
to all tests. There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_359650

open Set MeasureTheory Filter Metric
open scoped Topology

abbrev Plane (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Space (n : ℕ) := ℝ × Plane n

noncomputable def direction {n : ℕ} : Option (Fin n) → Space n
 | none => (1,0)
 | some i => (0,EuclideanSpace.single i 1)

def Test {n : ℕ} (U : Set (Space n)) (f : Space n → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ tsupport f ⊆ U

def half {n : ℕ} (t : ℝ) : Set (Space n) := {x | x.1<t}
def sectionAt {n : ℕ} (E : Set (Space n)) (t : ℝ) : Set (Plane n) :=
  (fun w => (t,w)) ⁻¹' E

noncomputable def densityOne {n : ℕ} (E : Set (Space n)) : Set (Space n) :=
  {x | Tendsto (fun r : ℝ => ⨍ y in closedBall x r, E.indicator (fun _ => (1:ℝ)) y)
    (𝓝[>] 0) (𝓝 1)}

theorem main : ∀ (n : ℕ) (U E : Set (Space n)), IsOpen U → NullMeasurableSet E volume →
    ∀ (P : Measure (Space n)) [IsFiniteMeasure P] (normal : Option (Fin n) → Space n → ℝ),
    (∀ i, AEStronglyMeasurable (normal i) P ∧ ∀ᵐ x ∂P, |normal i x| ≤ 1) →
    (∀ i f, Test U f → (∫ x in E, fderiv ℝ f x (direction i)) = ∫ x, f x * normal i x ∂P) →
    ∀ᵐ t : ℝ, P {x | x.1=t} = 0 ∧
      sectionAt E t =ᵐ[volume] sectionAt (densityOne E) t ∧
      ∀ i f, Test U f →
        (∫ x in E ∩ half t, fderiv ℝ f x (direction i)) =
        (∫ x in half t, f x * normal i x ∂P) +
        (direction i).1 * ∫ w in sectionAt E t, f (t,w) := by sorry

end OMA.S_mo_359650

