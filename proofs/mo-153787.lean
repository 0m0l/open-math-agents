import OMAStatements.S_mo_153787
import Mathlib

-- Problem: mo-153787
-- Upstream: https://mathoverflow.net/questions/153787
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153787.main) := by
  intro h
  have e : (43 : ZMod 7) = 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hs : legendreSym 7 43 = 1 := by
    simp [legendreSym, e]
  obtain ⟨H, _, _, _, _, _, _, _, _, h7, _⟩ :=
    h 7 43 (by simp) (by decide)
  obtain ⟨r, s, a, b, he, hr, _⟩ := (h7 rfl).2 hs (by decide)
  have br : r ≤ 6 := by nlinarith
  have bs : s ≤ 2 := by nlinarith
  interval_cases r <;> interval_cases s <;> (solve | norm_num at he | norm_num at hr)
