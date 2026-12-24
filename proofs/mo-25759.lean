import OMAStatements.S_mo_25759
import Mathlib
-- Credit: @pankajarm

open Classical in
theorem OMA.mo25759_edge_eq {a b : ℝ}
    (h : 1 / (1 + Real.exp a) = 1 / (1 + Real.exp b)) : a = b := by
  rw [one_div, one_div, inv_inj, add_right_inj] at h
  exact Real.exp_injective h

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_25759.main := by
  intro V G x y
  constructor
  · rintro ⟨p⟩ s t hst
    induction p with
    | nil => simp
    | @cons a b c hab q ih =>
      have := OMA.mo25759_edge_eq (hst hab)
      linarith
  · intro h
    by_contra hr
    have key := h (fun v => if G.Reachable x v then 1 else 0) (fun _ => 0) (by
      intro u v huv
      have : G.Reachable x u ↔ G.Reachable x v :=
        ⟨fun hu => hu.trans huv.reachable, fun hv => hv.trans huv.symm.reachable⟩
      by_cases hu : G.Reachable x u
      · simp [hu, this.mp hu]
      · simp [hu, mt this.mpr hu])
    simp [hr] at key
