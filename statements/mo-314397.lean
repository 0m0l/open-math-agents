import Mathlib

/-!
# Counting lattice points in adelic spaces

Source: https://mathoverflow.net/questions/314397

Use the model of the rational adeles with one real factor and the restricted product
of the nonarchimedean completions. Normalize the product measure by giving the finite
integral tube mass one on the finite side. A sufficient shape condition on subsets
of the tube is that the total volume of unit cells meeting both the truncated set
and its complement is little-o of the volume of the truncated set. This condition
uses only adelic volumes and permits sets that are neither products nor connected.
-/

open Filter MeasureTheory Set
open scoped Asymptotics

namespace OMA.S_mo_314397

noncomputable section

abbrev FiniteAdeles := IsDedekindDomain.FiniteAdeleRing ℤ ℚ

instance : MeasurableSpace FiniteAdeles := borel FiniteAdeles
instance : BorelSpace FiniteAdeles := ⟨rfl⟩

abbrev Point (m : ℕ) := (Fin m → ℝ) × (Fin m → FiniteAdeles)

abbrev Lattice (m : ℕ) := Fin m → ℤ

/-- Finite adeles integral at every finite place, in every coordinate. -/
def finiteTube (m : ℕ) : Set (Fin m → FiniteAdeles) :=
  {a | ∀ (i : Fin m) (v : IsDedekindDomain.HeightOneSpectrum ℤ),
    a i v ∈ v.adicCompletionIntegers ℚ}

/-- The diagonal embedding of the integer lattice into the adelic power. -/
def latticePoint {m : ℕ} (z : Lattice m) : Point m :=
  (fun i ↦ (z i : ℝ), fun i ↦ algebraMap ℤ FiniteAdeles (z i))

/-- The half-open archimedean unit cube at an integer vector, times the finite tube. -/
def cell {m : ℕ} (z : Lattice m) : Set (Point m) :=
  (Set.pi Set.univ fun i ↦ Ico (z i : ℝ) ((z i : ℝ) + 1)) ×ˢ finiteTube m

def cellUnion {m : ℕ} (A : Set (Lattice m)) : Set (Point m) :=
  ⋃ z ∈ A, cell z

/-- The archimedean sup-norm truncation used in the question. -/
def window {m : ℕ} (E : Set (Point m)) (B : ℝ) : Set (Point m) :=
  {x ∈ E | ∀ i, |x.1 i| ≤ B}

def hits {m : ℕ} (S : Set (Point m)) : Set (Lattice m) :=
  {z | (cell z ∩ S).Nonempty}

/-- The full cells cut by the set, including cells cut by the truncation itself. -/
def boundary {m : ℕ} (S : Set (Point m)) : Set (Point m) :=
  cellUnion {z ∈ hits S | ¬ cell z ⊆ S}

def adelicMeasure {m : ℕ} (ν : Measure (Fin m → FiniteAdeles)) : Measure (Point m) :=
  volume.prod ν

theorem main :
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (ν : Measure (Fin m → FiniteAdeles)) [SFinite ν],
    ν (finiteTube m) = 1 →
    ∀ (E : Set (Point m)), MeasurableSet E →
    E ⊆ (Set.univ ×ˢ finiteTube m) →
    (fun B ↦ (adelicMeasure ν).real (boundary (window E B))) =o[atTop]
      (fun B ↦ (adelicMeasure ν).real (window E B)) →
    (fun B ↦ ((latticePoint ⁻¹' window E B).ncard : ℝ) -
      (adelicMeasure ν).real (window E B)) =o[atTop]
      (fun B ↦ (adelicMeasure ν).real (window E B)) := by
  sorry

end

end OMA.S_mo_314397
