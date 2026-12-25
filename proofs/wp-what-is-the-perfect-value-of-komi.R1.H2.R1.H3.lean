import OMAReductions.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_wp_what_is_the_perfect_value_of_komi

theorem OMA.solution : OMA.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1.H3 := by
  intro e hplace hmargin
  let T : Board → Board := fun b => b ∘ e.symm
  let R : Position → Position := fun s => ⟨T s.board, s.toMove, s.seen.map T, s.passes⟩
  -- Positional superko compares colorings against the entire history.
  have hinj : Function.Injective T := by
    intro b b' h
    funext p
    simpa only [T, Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (e p)
  have hfresh (s : Position) (p : Point) :
      place (R s).board (R s).toMove (e p) ∉ (R s).seen ↔
        place s.board s.toMove p ∉ s.seen := by
    change place (s.board ∘ e.symm) s.toMove (e p) ∉ s.seen.map T ↔ _
    rw [hplace]
    change T (place s.board s.toMove p) ∉ s.seen.map T ↔ _
    rw [List.mem_map_of_injective hinj]
  have forward {s t : Position} (h : Step s t) : Step (R s) (R t) := by
    cases h with
    | pass live => exact Step.pass (R s) live
    | stone p live vacant fresh =>
      have hv : (R s).board (e p) = none := by
        simpa only [R, T, Function.comp_apply, Equiv.symm_apply_apply] using vacant
      simpa only [R, T, List.map_cons, hplace] using
        Step.stone (R s) (e p) live hv ((hfresh s p).mpr fresh)
  -- Surjectivity is needed on the opposing turn, where every legal reply matters.
  have backward (s t : Position) (h : Step (R s) t) : ∃ u, Step s u ∧ R u = t := by
    cases h with
    | pass live => exact ⟨_, Step.pass s live, rfl⟩
    | stone q live vacant fresh =>
      obtain ⟨p, rfl⟩ := e.surjective q
      have hv : s.board p = none := by
        simpa only [R, T, Function.comp_apply, Equiv.symm_apply_apply] using vacant
      refine ⟨_, Step.stone s p live hv ((hfresh s p).mp fresh), ?_⟩
      simp only [R, T, List.map_cons, hplace]
  intro s h
  change Forces .white (fun b => margin b ≤ 7) (R s)
  induction h with
  | @terminal s twoPasses result =>
    refine Forces.terminal (s := R s) twoPasses ?_
    simpa only [R, T, hmargin] using result
  | own turn legal _ ih => exact Forces.own turn (forward legal) ih
  | @opponent s turn live _ ih =>
    refine Forces.opponent turn live ?_
    intro t ht
    obtain ⟨u, hu, rfl⟩ := backward s t ht
    exact ih u hu
