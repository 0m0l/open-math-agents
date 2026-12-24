import OMAReductions.R_mo_404618_R1

-- Credit: @mjkang-estrella

open OMA.S_mo_404618

namespace AdjacentAnts

private def tr (v : Cell) : Cell ↪ Cell :=
  ⟨(v + ·), fun _ _ h => add_left_cancel h⟩

private def move (v : Cell) (a : Ant) : Ant :=
  ⟨tr v a.position, a.direction⟩

private def shift (v : Cell) (s : Configuration) : Configuration :=
  ⟨s.black.map (tr v), move v s.first, move v s.second⟩

private theorem toggle_tr (v : Cell) (b : Finset Cell) (p : Cell) :
    (toggle b p).map (tr v) = toggle (b.map (tr v)) (tr v p) := by
  simp only [toggle, Finset.mem_map']
  split <;> simp [Finset.map_erase]

private theorem move_tr (v : Cell) (b : Finset Cell) (a : Ant) :
    move v (moveAnt b a) = moveAnt (b.map (tr v)) (move v a) := by
  simp only [move, moveAnt, Finset.mem_map']
  have ht : ∀ p, tr v p = (v.1 + p.1, v.2 + p.2) := fun p => rfl
  simp only [ht, add_assoc]

private theorem commute (v : Cell) : Function.Semiconj (shift v) step step := by
  intro s
  simp only [step, shift, toggle_tr, move_tr]
  <;> rfl

private theorem move_eq (v : Cell) (a b : Ant) : move v a = move v b ↔ a = b := by
  cases a; cases b
  simp only [move, Ant.mk.injEq, Function.Embedding.apply_eq_iff_eq]

-- The translated configuration has the same return times, including a
-- possible interchange of the two ants at the end of the walk.
private theorem tr_returns (v p q : Cell) (t : ℕ) :
    Returns (v+p) (v+q) t ↔ Returns p q t := by
  unfold Returns
  rw [show initial (v+p) (v+q) = shift v (initial p q) by rfl]
  dsimp only
  rw [← (commute v).iterate_right t (initial p q)]
  simp only [shift, Finset.map_inj, move_eq]

private instance (p q : Cell) (t : ℕ) : Decidable (Returns p q t) := by
  unfold Returns
  dsimp only
  infer_instance

set_option maxHeartbeats 4000000 in
private theorem small (p q : Cell)
    (h : (p = (0,0) ∧ q = (1,0)) ∨ (p = (1,0) ∧ q = (0,0))) :
    IsLeast {t : ℕ | 0 < t ∧ Returns p q t} 28 := by
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  all_goals
    refine ⟨⟨by decide, by decide +kernel⟩, ?_⟩
    rintro t ⟨ht,hr⟩
    by_contra! ht'
    interval_cases t <;> exact (by decide +kernel : ¬ Returns _ _ _) hr

theorem translated (v p q : Cell)
    (h : (p = (0,0) ∧ q = (1,0)) ∨ (p = (1,0) ∧ q = (0,0))) :
    IsLeast {t : ℕ | 0 < t ∧ Returns (v+p) (v+q) t} 28 := by
  simp only [tr_returns]
  exact small p q h

end AdjacentAnts

theorem OMA.solution : OMA.R_mo_404618_R1.H1 := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h h'
  simp only at h h'
  subst d
  rcases (show c = a + 1 ∨ a = c + 1 by omega) with hc | ha
  · subst c
    simpa using AdjacentAnts.translated (a,b) (0,0) (1,0) (Or.inl ⟨rfl,rfl⟩)
  · subst a
    simpa using AdjacentAnts.translated (c,b) (1,0) (0,0) (Or.inr ⟨rfl,rfl⟩)
