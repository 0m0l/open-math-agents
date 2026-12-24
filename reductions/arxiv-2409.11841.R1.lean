import OMAStatements.S_arxiv_2409_11841
import Mathlib

namespace OMA.R_arxiv_2409_11841_R1

open MeasureTheory OMA.S_arxiv_2409_11841

private def smallRemainder (X : Type) [MetricSpace X] : Prop :=
  ∀ r ε : ℝ, 0 < r → 0 < ε → ∃ (n : ℕ) (c : Fin n → X) (b : Fin n → ℝ),
    (∀ i, 0 ≤ b i) ∧ (∑ i, b i) < ε ∧
    ∀ x : X, (∃ i, dist x (c i) ≤ b i) ∨
      ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U, dist y z < r

private def crossing (X : Type) [MetricSpace X] (r ε : ℝ) : Prop :=
  ∃ (f : ℕ → X) (n : ℕ), r ≤ dist (f 0) (f n) ∧ ∀ i < n, dist (f i) (f (i+1)) < ε

/-- After removing clopen pieces on the observation scale, only the total radii
of balls covering the remaining points matter. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X], smallRemainder X → TotallyDisconnectedSpace X

/-- A compact space with macroscopic crossings at every mesh has a nontrivial component. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X], ∀ r : ℝ, 0 < r →
    (∀ ε : ℝ, 0 < ε → crossing X r ε) → ¬TotallyDisconnectedSpace X

/-- In dimension three, cover the exceptional points left by small isolated pieces. -/
def H3 : Prop :=
  ∀ (rate : ℝ) (P : Measure (FiniteMeasure (Vec 3))) [IsProbabilityMeasure P],
    0 < rate → FixedTimeLaw rate P → ∀ᵐ m ∂P, smallRemainder m.toMeasure.support

/-- In the plane, find a positive scale on survival at which chains persist as
the mesh tends to zero. -/
def H4 : Prop :=
  ∀ (rate : ℝ) (P : Measure (FiniteMeasure (Vec 2))) [IsProbabilityMeasure P],
    0 < rate → FixedTimeLaw rate P → ∀ᵐ m ∂P, m.toMeasure ≠ 0 →
      IsCompact m.toMeasure.support ∧ ∃ r : ℝ, 0 < r ∧
        ∀ ε : ℝ, 0 < ε → crossing m.toMeasure.support r ε

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2409_11841.main := by
  intro radii chain three two
  constructor
  · intro rate P hP hr law
    filter_upwards [three rate P hr law] with m hm
    exact totallyDisconnectedSpace_subtype_iff.mp (radii _ hm)
  · intro rate P hP hr law
    filter_upwards [two rate P hr law] with m hm
    intro hn ht
    obtain ⟨hc,r,hpos,hcross⟩ := hm hn
    let inst : CompactSpace m.toMeasure.support := isCompact_iff_compactSpace.mp hc
    exact chain _ r hpos hcross (totallyDisconnectedSpace_subtype_iff.mpr ht)

end OMA.R_arxiv_2409_11841_R1
