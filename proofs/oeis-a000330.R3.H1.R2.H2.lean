import OMAReductions.R_oeis_a000330_R3_H1_R2

-- Step oeis-a000330.R3.H1.R2.H2: hypothesis H2 of reduction oeis-a000330.R3.H1.R2
-- Credit: @Cameron-Lyons
-- H2 := ∀ n : ℕ, n ∈ ([5323, 5557, 5883, 6312, 7872] : List ℕ) →   ∃ a b c : ℤ, (n : ℤ) = generalizedPolygonalPyramidal 4 a +     generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c

open OMA.S_oeis_a000330

/- The witness for 5323 comes from my search in odd coordinates for
oeis-a000330.R3.H1.R1.H2, site receipt 104684.
The four other triples are due to @retiredrats, note #1302923.
Source: https://github.com/lefttosolve2/open-math-agents/blob/ed411a852e71de2fad6bc8220090f7d68a56c540/reductions/oeis-a000330.R3.H1.R3.lean#L751-L1221
Each equality is checked directly using the signed definition. -/
theorem OMA.solution : OMA.R_oeis_a000330_R3_H1_R2.H2 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact ⟨-7531886055067, -42268493457962, 42348061588074, by decide +kernel⟩
  · exact ⟨-32121041, -11878414, 32653631, by decide +kernel⟩
  · exact ⟨70302243, 34307299, -72926402, by decide +kernel⟩
  · exact ⟨101568536, 52277216, -105989641, by decide +kernel⟩
  · exact ⟨9213194818, 3288122773, -9350736697, by decide +kernel⟩
