import OMAStatements.S_mo_151069
import Mathlib

-- Problem: mo-151069
-- Upstream: https://mathoverflow.net/questions/151069
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_151069.main := by
  intro G _ _ _ m hm s _ _ hc hs
  have hconst (g : G) : s g = 1 :=
    (PreconnectedSpace.constant inferInstance hc (x := g) (y := 1)).trans hs
  let i : Fin m := ⟨0, hm⟩
  let D := Matrix.diagonal (fun j : Fin m => if j = i then (-1 : ℝ) else 1)
  have hd : D.det = -1 := by
    simp [D, Matrix.det_diagonal]
  let A := Matrix.GeneralLinearGroup.mkOfDetNeZero D (by rw [hd]; norm_num)
  have ha : Matrix.det (A : Matrix (Fin m) (Fin m) ℝ) = -1 := hd
  refine ⟨hconst, ⟨A, ha⟩, ?_⟩
  rintro ⟨ι, hι⟩
  have h := hι A (by rw [ha]; norm_num)
  rw [hconst] at h
  have he := congrArg (fun u : ℤˣ => (u : ℤ)) h
  norm_num at he
