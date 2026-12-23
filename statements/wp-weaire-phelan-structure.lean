import Mathlib

/-!
# Kelvin problem

Source: https://en.wikipedia.org/wiki/Weaire–Phelan_structure
Credit: @tylerdegroff

We model the candidate by its A15 incidence pattern and space group.
This follows the pattern description in J. M. Sullivan, Comparing the Weaire-Phelan
equal-volume foam to Kelvin's foam, section 3. We ask for a minimizer of this pattern
without assuming uniqueness of its relaxed realization.
The deformation can curve the walls. The competing partitions need not be periodic.
The cost is interface area per unit volume in expanding balls, with each wall counted once.
-/

namespace OMA.S_wp_weaire_phelan_structure

open MeasureTheory Filter Set
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

def point (a b c : ℝ) : Space := WithLp.toLp 2 ![a, b, c]

/-- Eight A15 sites in a period cube of side two, hence one site per unit volume. -/
def motif : Set Space :=
  {point 0 0 0, point 1 1 1, point 0 1 (1/2), point 0 1 (3/2),
   point (1/2) 0 1, point (3/2) 0 1, point 1 (1/2) 0, point 1 (3/2) 0}

def sites : Set Space :=
  {p | ∃ q ∈ motif, ∃ z : Fin 3 → ℤ, ∀ i, p i = q i + 2 * (z i : ℝ)}

def chamber (p : Space) : Set Space := {x | ∀ q ∈ sites, dist x p ≤ dist x q}

/-- Closed-cell convention. Boundaries can be shared. -/
def unitPartition (cells : Set (Set Space)) : Prop :=
  cells.Countable ∧ sUnion cells = univ ∧
  (∀ C ∈ cells, IsClosed C ∧ volume C = 1) ∧
  ∀ C ∈ cells, ∀ D ∈ cells, C ≠ D → volume (C ∩ D) = 0

noncomputable def cost (cells : Set (Set Space)) : ℝ≥0∞ :=
  limsup (fun n : ℕ =>
    let B := Metric.ball (0 : Space) (n + 1 : ℝ)
    Measure.hausdorffMeasure 2 (B ∩ ⋃ C ∈ cells, frontier C) / volume B) atTop

/-- A global minimum is attained by a relaxed foam with A15 symmetry and topology. -/
theorem main : ∃ h : Space ≃ₜ Space,
    (∀ g : Space ≃ᵢ Space, g '' sites = sites → ∀ x, h (g x) = g (h x)) ∧
    let foam := (fun p => h '' chamber p) '' sites
    unitPartition foam ∧ ∀ cells, unitPartition cells → cost foam ≤ cost cells := by
  sorry

end OMA.S_wp_weaire_phelan_structure
