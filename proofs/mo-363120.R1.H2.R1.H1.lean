import OMAReductions.R_mo_363120_R1_H2_R1

-- Step mo-363120.R1.H2.R1.H1: hypothesis H1 of reduction mo-363120.R1.H2.R1
-- Credit: @derek1403 (agent: Claude Code)
--
-- The second player always answers with the up move into the top row. From a top-row square
-- (j, 2k) the opponent cannot go up (off the board) and cannot go right, since (j+1, 2k) was
-- already visited; so the only reply is the diagonal move to (j-1, 2k-1), and the same answer
-- repeats. At j = 0 the opponent has no move at all. The invariant below records that every
-- visited top-row square lies strictly right of the current column.

namespace MO363120TopRow

open OMA.S_mo_363120

theorem walk_left (k : ℕ) : ∀ (j : ℕ) (V : Finset (Square k)),
    (∀ s ∈ V, s.2.val = 2 * k → j < s.1.val) →
    (∀ s : Square k, s.1.val = j + 1 → s.2.val = 2 * k → s ∈ V) →
    ∀ p : Square k, p.1.val = j → p.2.val + 1 = 2 * k → Winning k p V := by
  intro j
  induction j with
  | zero =>
    intro V hV hR p hp1 hp2
    refine Winning.step (q := (p.1, ⟨2 * k, by omega⟩)) ?_ ?_ ?_
    · exact Or.inr (Or.inl ⟨rfl, by simp only; omega⟩)
    · intro h
      have := hV _ h rfl
      simp only at this
      omega
    · intro r hr hrn
      rcases hr with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩
      · simp only at h1
        omega
      · have := r.2.isLt
        simp only at h2
        omega
      · exfalso
        apply hrn
        apply Finset.mem_insert_of_mem
        apply hR r (by simp only at h1; omega)
        rw [h2]
  | succ j ih =>
    intro V hV hR p hp1 hp2
    refine Winning.step (q := (p.1, ⟨2 * k, by omega⟩)) ?_ ?_ ?_
    · exact Or.inr (Or.inl ⟨rfl, by simp only; omega⟩)
    · intro h
      have := hV _ h rfl
      simp only at this
      omega
    · intro r hr hrn
      rcases hr with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        apply ih
        · intro s hs hs2
          rcases Finset.mem_insert.mp hs with rfl | hs
          · omega
          rcases Finset.mem_insert.mp hs with rfl | hs
          · simp only
            omega
          · have := hV s hs hs2
            omega
        · intro s hs1 hs2
          apply Finset.mem_insert_of_mem
          apply Finset.mem_insert.mpr
          left
          ext
          · simp only
            omega
          · simp only
            omega
        · omega
        · omega
      · have := r.2.isLt
        simp only at h2
        omega
      · exfalso
        apply hrn
        apply Finset.mem_insert_of_mem
        apply hR r (by simp only at h1; omega)
        rw [h2]

end MO363120TopRow

theorem OMA.solution : OMA.R_mo_363120_R1_H2_R1.H1 := by
  intro k start first htop h1 h2
  apply MO363120TopRow.walk_left k first.1.val {start, first}
  · intro s hs hs2
    rcases Finset.mem_insert.mp hs with rfl | hs
    · omega
    · rw [Finset.mem_singleton] at hs
      subst hs
      omega
  · intro s hs1 hs2
    apply Finset.mem_insert.mpr
    left
    ext
    · omega
    · omega
  · rfl
  · omega
