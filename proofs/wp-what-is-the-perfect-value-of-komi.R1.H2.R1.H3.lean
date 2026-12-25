import OMAReductions.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.

open OMA.S_wp_what_is_the_perfect_value_of_komi

theorem OMA.solution : OMA.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1.H3 := by
  intro e place_map score_map
  let f (b : Board) : Board := b ∘ e.symm
  let F (s : Position) : Position := ⟨f s.board, s.toMove, s.seen.map f, s.passes⟩
  have inj : Function.Injective f := by
    intro b c h
    funext p
    simpa [f] using congrFun h (e p)
  have hplace (s : Position) (p : Point) :
      place (F s).board (F s).toMove (e p) = f (place s.board s.toMove p) :=
    place_map _ _ _
  have emptyAt (s : Position) (p : Point) : (F s).board (e p) = s.board p := by
    simp [F,f]
  have seen (s : Position) (b : Board) : f b ∈ (F s).seen ↔ b ∈ s.seen := by
    change f b ∈ s.seen.map f ↔ _
    simp only [List.mem_map,inj.eq_iff,exists_eq_right]
  have forward {s t : Position} (h : Step s t) : Step (F s) (F t) := by
    cases h with
    | pass live => exact .pass _ live
    | stone p live vacant fresh =>
      have h := Step.stone (F s) (e p) live ((emptyAt s p).trans vacant)
        (by rw [hplace,seen]; exact fresh)
      rw [hplace] at h
      exact h
  have back {s t : Position} (h : Step (F s) t) : ∃ u, Step s u ∧ F u = t := by
    cases h with
    | pass live => exact ⟨_,.pass _ live,rfl⟩
    | stone p live vacant fresh =>
      obtain ⟨x,rfl⟩ := e.surjective p
      rw [emptyAt] at vacant
      rw [hplace,seen] at fresh
      refine ⟨_,.stone _ x live vacant fresh,?_⟩
      rw [hplace]
      rfl
  intro s h
  change Forces _ _ (F s)
  induction h with
  | @terminal s done result =>
    refine .terminal done ?_
    change margin (s.board ∘ e.symm) ≤ 7
    rw [score_map]
    exact result
  | own turn legal cont ih => exact .own turn (forward legal) ih
  | opponent turn live replies ih =>
    refine .opponent turn live ?_
    intro t legal
    obtain ⟨u,hu,rfl⟩ := back legal
    exact ih u hu
