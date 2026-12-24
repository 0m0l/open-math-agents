import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1
import Mathlib
/-!
# Excess four, from the edge budget to exact degree profiles

The unsupported edge count is used only once. At least two positive
edges force at least three positive vertices. Partitioning four units
over this support leaves either 8,7,7 or four sevens.

Adapted by Codex (gpt-6) from drdedge's Claude Code-assisted Erdős–Oler
formalization based on Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The underlying plane geometry is credited to open-math-agents PR #269695.
-/
open Finset
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1.H1 := by
  intro n w total edges
  let S := univ.filter (fun v => 6 < w v)
  have deg : ∀ v ∈ S, 6 < w v := fun v hv => (mem_filter.mp hv).2
  have sum : ∑ v ∈ S, (w v - 6) = 4 := by
    rw [← total]
    refine sum_subset (subset_univ _) ?_
    intro v _ hv
    have : ¬ 6 < w v := fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  have hi : #S ≤ 4 := by
    calc
      #S = ∑ _v ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, (w v - 6) := sum_le_sum fun v hv => by have := deg v hv; omega
      _ = 4 := sum
  change 4 ≤ #S.offDiag at edges
  rw [offDiag_card] at edges
  have possibilities : #S = 3 ∨ #S = 4 := by
    generalize #S = m at hi edges ⊢
    interval_cases m <;> norm_num at *
  rcases possibilities with three | four
  · left
    obtain ⟨a,b,c,ab,ac,bc,h⟩ := card_eq_three.mp three
    have da := deg a (by simp [h])
    have db := deg b (by simp [h])
    have dc := deg c (by simp [h])
    simp [h,ab,ac,bc] at sum
    by_cases d : w a = 8
    · exact ⟨a,b,c,d,by omega,by omega,bc⟩
    by_cases e : w b = 8
    · exact ⟨b,a,c,e,by omega,by omega,ac⟩
    exact ⟨c,a,b,by omega,by omega,by omega,ab⟩
  · right
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,h⟩ := card_eq_four.mp four
    have da := deg a (by simp [h])
    have db := deg b (by simp [h])
    have dc := deg c (by simp [h])
    have dd := deg d (by simp [h])
    simp [h,ab,ac,ad,bc,bd,cd] at sum
    exact ⟨a,b,c,d,by simp [ab,ac,ad,bc,bd,cd],by omega,by omega,by omega,by omega⟩
