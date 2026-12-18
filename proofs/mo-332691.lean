import OMAStatements.S_mo_332691
import Mathlib

-- Problem: mo-332691
-- Upstream: https://mathoverflow.net/questions/332691
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_332691.main := by
  classical
  intro k X _ _ x _ h
  obtain ⟨mX, mI, e, h1, h2, h3⟩ := h
  obtain ⟨c, hc⟩ := exists_ne (Path.Homotopic.Quotient.mk (Path.refl x))
  induction c using Quotient.inductionOn with
  | h p =>
  let f : OMA.S_mo_332691.H0 k x x :=
    fun q => if q = Path.Homotopic.Quotient.mk (Path.refl x) then 1 else 0
  have h0 : OMA.S_mo_332691.pull p p.source.symm p.target.symm f = 0 := by
    funext q
    haveI : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    let i : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
    have hq : q = Path.Homotopic.Quotient.mk i := Subsingleton.elim _ _
    subst hq
    exact if_neg hc
  have h4 := h3 p f e
  rw [h1, h0, h2] at h4
  have h5 := congrFun h4 (Path.Homotopic.Quotient.mk (Path.refl 0))
  have h6 : OMA.S_mo_332691.pull p p.source.symm p.source.symm f
      (Path.Homotopic.Quotient.mk (Path.refl 0)) = 1 := by
    refine if_pos ?_
    refine congrArg Path.Homotopic.Quotient.mk ?_
    ext t
    exact p.source
  rw [h6] at h5
  exact one_ne_zero h5
