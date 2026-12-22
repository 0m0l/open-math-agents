import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1

/-!
# Eight points, and the rest

The step `erdos-132.R1.H1.R2.H3.R1.H2` asks for two rare distances once a set has at least eight
points, between three and half its size in distinct distances, and is not covered by few lines.
This splits off the eight-point case (H1) and leaves nine or more points as they are (H2).

H1 drops the line-covering hypothesis: eight points with at most four distances are never covered
by one line (collinear points have at least seven distances), and the eight-point case is true for
every planar set (Marchetto, "On distances of low multiplicity: the cases 7 ≤ n ≤ 13", §5; the
counting forces the profile (1, 9, 9, 9), deleting an end of the unique diameter leaves a
seven-point three-distance set, which by Erdős–Fishburn is the regular heptagon or the hexagon with
its centre, and neither extends).
-/

-- Reduction erdos-132.R1.H1.R2.H3.R1.H2.R1 of step erdos-132.R1.H1.R2.H3.R1.H2
-- Credit: @MisterElmo

open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances)

namespace OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1

/-- Eight points with three or four distinct distances have two rare distances. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 8 →
    3 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 4 →
    2 ≤ (rareDistances A).card

/-- The remaining configurations with at least nine points. -/
def H2 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 9 ≤ A.card →
    3 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ A.card / 2 →
    (∀ C : Finset (Finset (EuclideanSpace ℝ (Fin 2))), C.Nonempty → A ⊆ C.biUnion id →
      (∀ L ∈ C, Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) → A.card < 4*C.card^2) →
    2 ≤ (rareDistances A).card

theorem main : H1 → H2 → OMA.R_erdos_132_R1_H1_R2_H3_R1.H2 := by
  intro h1 h2 A hcard hlo hhi hcover
  rcases Nat.lt_or_ge A.card 9 with h | h
  · have h8 : A.card = 8 := by omega
    exact h1 A h8 hlo (by rw [h8] at hhi; omega)
  · exact h2 A h hlo hhi hcover

end OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1
