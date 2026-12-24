import OMAStatements.S_oeis_a319303

-- Shortened from the upstream argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e365addd0889b331ab5b42500d85b3d84f65a8cb/proofs/oeis-a319303.lean

open OMA.S_oeis_a319303 in
-- Induct on the Collatz stopping time: every node reachable from v is reachable from the root,
-- since v is a child of collatz v in the tree (one encoding step from collatz v lands on v).
theorem OMA.solution : type_of% @OMA.S_oeis_a319303.main := by
  intro h m p
  obtain ⟨t,e⟩ := h m p
  suffices ∀ T v, collatz^[T] v = 1 → ∀ r, ∃ n, a n = walk r v by simpa [walk] using this t m e 0
  refine fun T => T.rec (by rintro v rfl r; exact ⟨r,rfl⟩) fun T ih v h r => ?_
  obtain rfl|h1 := eq_or_ne v 1
  · exact ⟨r,rfl⟩
  obtain ⟨u,rfl|rfl⟩ := Nat.even_or_odd' v
  · by_cases b : 4 < u ∧ (u+2)%6 = 0
    · simpa [walk,collatz,b] using ih _ h (2*r+1)
    · simpa [walk,collatz,b] using ih _ h (r+1)
  · have e := ih _ h (2*r+2)
    simp [walk,collatz,Nat.mul_add_div] at e
    grind
