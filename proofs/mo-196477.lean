import OMAStatements.S_mo_196477

open CategoryTheory CategoryTheory.Limits OMA.S_mo_196477

namespace OMA.P_mo_196477

private noncomputable def line : Hilb where
  carrier := ℂ

private noncomputable def copies : ℕ → Hilb := fun _ => line

private noncomputable def zeroCofan : Cofan copies :=
  Cofan.mk line (fun _ => (0 : ℂ →L[ℂ] ℂ))

/-- Any proposed coproduct has a family of legs whose mediator would have unbounded norm. -/
private theorem noCoproduct : ¬ HasColimit (Discrete.functor copies) := by
  intro h
  let c := colimit.cocone (Discrete.functor copies)
  let hc := colimit.isColimit (Discrete.functor copies)
  let leg (n : ℕ) : ℂ →L[ℂ] c.pt.carrier := c.ι.app (Discrete.mk n)
  let a (n : ℕ) : ℝ := (n : ℝ) * ‖leg n 1‖ + 1
  let s : Cofan copies := Cofan.mk line fun n =>
    (ContinuousLinearMap.id ℂ ℂ).smulRight (a n : ℂ)
  let f : c.pt.carrier →L[ℂ] ℂ := hc.desc s
  obtain ⟨n, hn⟩ := exists_nat_gt ‖f‖
  have hcomp : f.comp (leg n) = (ContinuousLinearMap.id ℂ ℂ).smulRight (a n : ℂ) :=
    hc.fac s (Discrete.mk n)
  have hvalue : f (leg n 1) = (a n : ℂ) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul] using
        congrArg (fun g : ℂ →L[ℂ] ℂ => g 1) hcomp
  have ha : 0 ≤ a n := by
    dsimp only [a]
    positivity
  have hbound := f.le_opNorm (leg n 1)
  rw [hvalue, Complex.norm_of_nonneg ha] at hbound
  have hmul := mul_le_mul_of_nonneg_right hn.le (norm_nonneg (leg n 1))
  dsimp only [a] at hbound
  linarith

theorem noScottCompleteEquivalent (X : SCC) (e : X.cat ≌ Hilb) : False := by
  let D := Discrete.functor copies
  let : HasColimit (D ⋙ e.inverse) :=
    X.consistent (Cat.of (Discrete ℕ)) (D ⋙ e.inverse) ⟨e.inverse.mapCocone zeroCofan⟩
  exact noCoproduct (hasColimit_of_created D e.inverse)

end OMA.P_mo_196477

theorem OMA.solution : type_of% @OMA.S_mo_196477.main := by
  rintro J D c _ ⟨e⟩
  exact OMA.P_mo_196477.noScottCompleteEquivalent c.pt e
