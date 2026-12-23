-- Credit: @zhibuzhibu
import OMAStatements.S_mo_319665

namespace OMA.Work

noncomputable def nonzeroIndicator : Polynomial ℚ →* ℕ := by
  classical
  exact
    { toFun := fun p => if p = 0 then 0 else 1
      map_one' := by simp
      map_mul' := by
        intro p q
        by_cases hp : p = 0 <;> by_cases hq : q = 0 <;>
          simp [mul_eq_zero, hp, hq] }

theorem nonzeroIndicator_of_unit (p : Polynomial ℚ)
    (h : IsUnit (Polynomial.eval 0 p)) : IsUnit (nonzeroIndicator p) := by
  classical
  have hp : p ≠ 0 := by
    intro hp
    subst p
    simpa using h
  simp [nonzeroIndicator, hp]

theorem nonzeroIndicator_distinguishes :
    nonzeroIndicator (0 : Polynomial ℚ) ≠ nonzeroIndicator Polynomial.X := by
  classical
  simp [nonzeroIndicator]

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319665.main) := by
  intro h
  obtain ⟨G, hG⟩ :=
    h ℚ ℕ OMA.Work.nonzeroIndicator OMA.Work.nonzeroIndicator_of_unit
  apply OMA.Work.nonzeroIndicator_distinguishes
  have hzero := DFunLike.congr_fun hG (0 : Polynomial ℚ)
  have hvar := DFunLike.congr_fun hG (Polynomial.X : Polynomial ℚ)
  have hzero' : G 0 = OMA.Work.nonzeroIndicator (0 : Polynomial ℚ) := by
    simpa using hzero
  have hvar' : G 0 = OMA.Work.nonzeroIndicator Polynomial.X := by
    simpa using hvar
  exact hzero'.symm.trans hvar'
