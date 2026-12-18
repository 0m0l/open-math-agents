import OMAReductions.R_arxiv_2205_12017_R1

-- Step arxiv-2205.12017.R1.H1: hypothesis H1 of reduction arxiv-2205.12017.R1
-- Credit: @ehsanmok
-- Adapted from our merged-pending proof of arxiv-2203.16658.R1.H1 (same three-element case).

/-- A three-term list with nonzero entries and nonzero adjacent sums has the partial-sum property. -/
lemma a2205_three_list {G : Type} [AddCommGroup G] (x y z : G) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x + y ≠ 0) (hyz : y + z ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ [x, y, z].length →
      ([x, y, z].take i).sum = ([x, y, z].take j).sum → i = 0 ∧ j = [x, y, z].length := by
  intro i j hij hj hs
  simp only [List.length_cons, List.length_nil] at hj ⊢
  interval_cases j <;> interval_cases i <;> simp at hs ⊢ <;>
    first
    | exact (hx hs).elim | exact (hx hs.symm).elim | exact (hy hs).elim | exact (hy hs.symm).elim
    | exact (hz hs).elim | exact (hz hs.symm).elim | exact (hxy hs).elim
    | exact (hxy hs.symm).elim | exact (hyz hs).elim

lemma a2205_three_seq {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G) (x y z : G)
    (hS : ∀ w, w ∈ S ↔ w = x ∨ w = y ∨ w = z) (hxy' : x ≠ y) (hxz' : x ≠ z) (hyz' : y ≠ z)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x + y ≠ 0) (hyz : y + z ≠ 0) :
    OMA.S_arxiv_2205_12017.Sequenceable S := by
  refine ⟨[x, y, z], ?_, ?_, a2205_three_list x y z hx hy hz hxy hyz⟩
  · simp [hxy', hxz', hyz']
  · ext w
    rw [List.mem_toFinset, hS]
    simp

theorem OMA.solution : OMA.R_arxiv_2205_12017_R1.H1 := by
  intro G _ _ S h0 hS
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  have ha : a ≠ 0 := fun h => h0 (by simp [h])
  have hb : b ≠ 0 := fun h => h0 (by simp [h])
  have hc : c ≠ 0 := fun h => h0 (by simp [h])
  by_cases h1 : a + b = 0
  · refine a2205_three_seq _ a c b (by intro w; simp; tauto) hac hab hbc.symm ha hc hb ?_ ?_
    · intro h
      exact hbc (add_left_cancel (h1.trans h.symm))
    · intro h
      exact hac (add_right_cancel (h1.trans h.symm))
  · by_cases h2 : b + c = 0
    · refine a2205_three_seq _ b a c (by intro w; simp; tauto) hab.symm hbc hac hb ha hc
        (by rwa [add_comm]) ?_
      intro h
      exact hab (add_right_cancel (h.trans h2.symm))
    · exact a2205_three_seq _ a b c (by intro w; simp) hab hac hbc ha hb hc h1 h2
