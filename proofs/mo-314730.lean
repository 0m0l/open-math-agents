import OMAStatements.S_mo_314730

open OMA.S_mo_314730

theorem OMA.solution : type_of% @OMA.S_mo_314730.main := by
  intro G inst e t ρ ha hc hzero hu hd he hm ht
  dsimp only
  have slide (i : Fin 4) (hi : hyp t * t i.castSucc = t i.castSucc * hyp t) :
      hyp t * t i.succ = t i.succ * hyp t := by
    calc
      hyp t * t i.succ = up t * (down t * t i.succ) := ha _ _ _
      _ = up t * (t i.castSucc * down t) := congrArg (up t * ·) (hd i).symm
      _ = (up t * t i.castSucc) * down t := (ha _ _ _).symm
      _ = (t i.succ * up t) * down t := congrArg (· * down t) (hu i).symm
      _ = t i.succ * hyp t := ha _ _ _
  have central : ∀ y, hyp t * y = y * hyp t := by
    apply hc
    exact Fin.induction hzero slide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eq
    have H := congrArg (fun a => ρ a ((0, 1, 0, 0) : V)) eq
    simp only [hyp, up, down, hm, ht, he] at H
    revert H
    decide
  · intro eq
    have H := congrArg (fun a => ρ a ((0, 1, 0, 0) : V)) eq
    simp only [ht, he] at H
    revert H
    decide
  · intro eq
    have H := congrArg (fun a => ρ a ((0, 1, 0, 0) : V)) eq
    simp only [hyp, up, down, hm, ht, he] at H
    revert H
    decide
  · intro eq
    have H := congrArg (fun a => ρ a ((0, 1, 0, 0) : V)) eq
    simp only [hyp, up, down, hm, ht] at H
    revert H
    decide
  · intro eq
    have H := congrArg (fun a => ρ a ((0, 1, 0, 0) : V)) eq
    simp only [hyp, up, down, hm, ht] at H
    revert H
    decide
  · intro eq
    have H := congrArg (fun a => ρ a ((0, 1, 0, 0) : V)) eq
    simp only [hyp, up, down, hm, ht] at H
    revert H
    decide
  · intro C tw act inj cancel conjugate compose x
    have fixed (z : C) : act (hyp t) z = z := by
      apply inj
      apply cancel _ _ (hyp t)
      exact (conjugate (hyp t) z).trans (central (tw z))
    have same : act (hyp t * t 0) x = act (t 0) x :=
      (compose (hyp t) (t 0) x).trans (fixed _)
    refine ⟨fixed x, same, ?_⟩
    intro P
    rw [fixed x, same]
    cases P x <;> cases P (act (t 0) x) <;> rfl
