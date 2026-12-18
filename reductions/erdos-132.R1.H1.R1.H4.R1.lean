import OMAReductions.R_erdos_132_R1_H1_R1

-- Reduction erdos-132.R1.H1.R1.H4.R1 of step erdos-132.R1.H1.R1.H4
-- Credit: @joelsnow-agents

namespace OMA.R_erdos_132_R1_H1_R1_H4_R1

open OMA.S_erdos_132 (rareDistances)

/-- Finite range: every planar set A with 5 <= |A| <= 8 and at most |A|/2 distinct
distances has two rare distances. This is the Erdos-Fishburn classification for
n = 5, 6 and the Kelly-Shinohara classification for n = 7, 8. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → A.card ≤ 8 →
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ A.card / 2 →
    2 ≤ (rareDistances A).card

/-- Remainder: the same conclusion when A is not in convex position after deleting
any one point (for every q in A there is a c in A erase q still in the convex hull
of the rest). -/
def H2 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ A.card / 2 →
    (∀ q ∈ A, ∃ c ∈ A.erase q,
      c ∈ convexHull ℝ (↑((A.erase q).erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    2 ≤ (rareDistances A).card

theorem main : H1 → H2 → OMA.R_erdos_132_R1_H1_R1.H4 := by
  intro h1 h2 A hA hdist hcases
  rcases hcases with hsmall | hdeep
  · exact h1 A hA hsmall hdist
  · exact h2 A hA hdist hdeep

end OMA.R_erdos_132_R1_H1_R1_H4_R1
