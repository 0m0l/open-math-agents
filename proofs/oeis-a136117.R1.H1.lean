import OMAReductions.R_oeis_a136117_R1
-- Step oeis-a136117.R1.H1: hypothesis H1 of reduction oeis-a136117.R1
-- Credit: @muhuuh

/-!
A finite check: each `33066 < N ≤ 33366` is a sum of three pentagonal numbers. The first
index is read from a packed table, the second is searched, and the third is recovered by
`Nat.sqrt`; one kernel decide checks all cases.
-/

def P := OMA.S_oeis_a136117.pentagonal

theorem OMA.solution : OMA.R_oeis_a136117_R1.H1 := by
  have h : ∀ i < 300, ∃ b < 150, ∃ a ∈ [[0,1,0,1,8,2,0,0,1,5,4,0,1,5,3,0,1,8,3,3,2,5,4,3,4,5,16,3,4,4,6,5,0,1,12,0,0,1,22,6,2,2,5,8,3,0,1,3,3,7,0,1,13,6,4,0,1,3,0,1,2,11,3,2,14,10,6,3,9,9,3,0,1,12,14,9,2,4,8,9,4,0,1,3,14,5,2,6,8,15,5,0,1,3,8,0,1,9,8,8,0,1,7,3,13,0,0,0,1,0,0,1,0,1,2,0,0,1,3,3,2,2,3,0,1,0,1,3,2,4,2,4,4,10,4,0,0,1,4,0,0,1,5,20,0,1,0,1,3,2,0,1,3,9,11,2,3,4,3,13,0,0,1,6,11,0,1,6,4,0,1,5,0,1,2,0,1,2,11,5,2,3,0,1,3,5,6,2,9,12,6,4,0,1,3,0,1,2,0,1,2,6,8,0,1,7,7,3,2,7,0,0,1,18,4,2,2,4,0,0,0,1,3,2,2,0,1,0,1,9,0,1,2,4,11,2,8,0,1,3,4,4,2,6,0,1,5,0,1,0,1,10,0,1,2,0,1,2,13,0,0,0,1,9,2,2,0,1,7,4,6,2,3,3,0,0,1,0,1,0,1,4,2,4,2,10,3,0,1,3,5,3,2,0,1,5,4,4,2,3][i]!], P a + P b +
      P ((Nat.sqrt (24 * (33067 + i - P a - P b) + 1) + 1) / 6) = 33067 + i := by
    decide +kernel
  intro N hN hN2
  obtain ⟨b, -, a, -, h⟩ := h (N - 33067) (by omega)
  rw [show 33067 + (N - 33067) = N by omega] at h
  exact ⟨a, b, _, h.symm⟩
