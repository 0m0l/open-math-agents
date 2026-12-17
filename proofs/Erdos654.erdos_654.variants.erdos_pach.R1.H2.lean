import OMAReductions.R_Erdos654_erdos_654_variants_erdos_pach_R1
import Mathlib

-- Three points on the perpendicular bisector (a line, direction of finrank 1 in the plane) are collinear.

namespace OMA.P_E654epR1H2

open Classical EuclideanGeometry Filter Finset

theorem h2 : OMA.R_Erdos654_erdos_654_variants_erdos_pach_R1.H2 := by
  intro A hA y z hyz
  by_contra hle
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (not_le.mp hle)
  simp only [Finset.mem_filter] at ha hb hc
  have hv : z -ᵥ y ≠ 0 := fun h => hyz (vsub_eq_zero_iff_eq.mp h).symm
  have : Fact (Module.finrank ℝ ℝ² = 1 + 1) := ⟨by simp⟩
  have hcol : Collinear ℝ (AffineSubspace.perpBisector y z : Set ℝ²) := by
    rw [collinear_iff_finrank_le_one]
    have e : vectorSpan ℝ (AffineSubspace.perpBisector y z : Set ℝ²) =
        (AffineSubspace.perpBisector y z).direction := rfl
    rw [e, AffineSubspace.direction_perpBisector, Submodule.finrank_orthogonal_span_singleton (n := 1) hv]
  have hsub : ({a, b, c} : Set ℝ²) ⊆ AffineSubspace.perpBisector y z := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha.2
    · exact hb.2
    · exact hc.2
  exact hA ha.1 hb.1 hc.1 hab hbc hac (hcol.subset hsub)

end OMA.P_E654epR1H2

theorem OMA.solution : OMA.R_Erdos654_erdos_654_variants_erdos_pach_R1.H2 := OMA.P_E654epR1H2.h2
