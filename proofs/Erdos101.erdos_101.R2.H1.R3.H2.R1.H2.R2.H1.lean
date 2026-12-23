import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2
import Mathlib

open EuclideanGeometry

theorem four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    [DecidablePred fun p : ℝ² => p ∈ L]
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  rw [← Set.ncard_coe_finset, show ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
    (L : Set ℝ²) ∩ S by ext p; simp [and_comm]]
  exact hL.2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2.H1 := by
  intro S A hA
  classical
  have line_thru {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
      {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
    obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
    have hcol : Collinear ℝ ({p, q, a, b} : Set ℝ²) :=
      collinear_insert_insert_of_mem_affineSpan_pair hp hq
    rw [hcol.affineSpan_eq_of_ne (by simp) (by simp) hne,
      hcol.affineSpan_eq_of_ne (by simp) (by simp) hab]
  let T : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun q => q ∈ L)).offDiag
  have hcard := Finset.card_le_card (s := A.biUnion T) (t := S.offDiag) fun x hx => by
    obtain ⟨L, _, hx⟩ := Finset.mem_biUnion.1 hx
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2.1.1, hx.2.2⟩
  rw [Finset.card_biUnion fun L hL L' hL' hne => by
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [T, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
      exact hne ((line_thru (hA L hL) h1.1.2 h1.2.1.2 h1.2.2).symm.trans
        (line_thru (hA L' hL') h2.1.2 h2.2.1.2 h2.2.2)),
    Finset.sum_congr rfl fun L hL => by simp only [T]; rw [Finset.offDiag_card, four_pts (hA L hL)],
    Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at hcard
  rw [Nat.mul_comm]
  exact hcard
