import OMAReductions.R_oeis_a000330_R3_H1_R1

-- Step oeis-a000330.R3.H1.R1.H2: hypothesis H2 of reduction oeis-a000330.R3.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ z : ℤ, z ∈ ([5323, 7872] : List ℤ) → ∃ a b c : ℤ,   z = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b +     generalizedPolygonalPyramidal 4 c

open OMA.S_oeis_a000330

/- For F(n) = n(n+1)(2n+1)/6 and f(x) = x³ - x we have 24F(n) = f(2n+1).
The search used three odd coordinates -w, a-b, a+b, so the equation is
6ab² = f(w) - 2f(a) + 24·5323. The hit had a = 79568130113,
w = 15063772110133 and b = 84616555046036.
Check the resulting integer indices against the original definition. -/
lemma square_pyramidal_5323 :
    (5323 : ℤ) = generalizedPolygonalPyramidal 4 (-7531886055067) +
      generalizedPolygonalPyramidal 4 (-42268493457962) +
      generalizedPolygonalPyramidal 4 42348061588074 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000330_R3_H1_R1.H2 := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨-7531886055067, -42268493457962, 42348061588074, square_pyramidal_5323⟩
  -- Witness for 7872 by @retiredrats, witness_7872 in the merged reduction.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed411a852e71de2fad6bc8220090f7d68a56c540/reductions/oeis-a000330.R3.H1.R3.lean#L3190-L3193
  · exact ⟨9213194818, 3288122773, -9350736697, by decide +kernel⟩
