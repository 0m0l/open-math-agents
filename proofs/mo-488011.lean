import OMAStatements.S_mo_488011
import Mathlib

-- Problem: mo-488011
-- Upstream: https://mathoverflow.net/questions/488011
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_488011

theorem OMA.solution : type_of% @OMA.S_mo_488011.main := by
  suffices general : (∀ (S : StableCat) (T : ThomSystem S) (r : Int) (F : MadsenTillmannFamily T r) (d : Nat),
      S.DistTri (S.shift (-r) (MT F d)) (MT F (d + 1)) (T.suspInf (F.B (d + 1))) ∧
      S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (1 - r) (MT F d)) ∧
      S.DistTri (S.shift (r - 1) (T.suspInf (F.B (d + 1)))) (MT F d) (S.shift r (MT F (d + 1)))) by
    refine ⟨general, ?_, ?_, ?_⟩
    · intro S T F d
      simpa only [sub_self, S.shift_zero] using (general S T 1 F d).2
    · intro S T F d
      exact (general S T 2 F d).2
    · intro S T F d
      exact (general S T 4 F d).2
  intro S T r F d
  have h := F.sphere_thom_tri d (T.negB (F.gamma (d + 1)))
  rw [F.pull_neg_gamma, T.Th_triv, T.add_neg_zero, T.Th_zero] at h
  refine ⟨h, ?_, ?_⟩
  · rw [sub_eq_add_neg, ← S.shift_add]
    exact S.rot_right h
  · have l := S.shift_tri r (S.rot_left h)
    rw [S.shift_add, S.shift_add, add_neg_cancel, S.shift_zero] at l
    rw [sub_eq_add_neg]
    exact l
