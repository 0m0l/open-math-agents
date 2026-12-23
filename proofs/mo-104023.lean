import OMAStatements.S_mo_104023
import Mathlib

namespace OMA.MO104023

open OMA.S_mo_104023

open OMA.S_mo_104023

theorem main' : 
    c4 1 1 = -23 ∧ discr 1 1 1 0 = -26 ∧
    (∀ d : Int, d ∣ c4 1 1 → d ∣ discr 1 1 1 0 → d ∣ 1) ∧
    (∀ x : Int, equation x 0 = -(x*x*x)) ∧
    equation 0 (-1) = 0 ∧
    (5 : Int) ∣ -5 ∧ ¬ (25 : Int) ∣ -5 ∧
    (∀ i, sign (!i) = -sign i) ∧
    (∀ m : Nat, iterateDiff m = testPoint) ∧
    inertiaDiff (inertiaDiff testPoint) true ≠ 0
    := by
  have hfix : OMA.S_mo_104023.inertiaDiff OMA.S_mo_104023.testPoint = OMA.S_mo_104023.testPoint := by
    funext i
    cases i <;> rfl
  refine ⟨by norm_num [OMA.S_mo_104023.c4], by norm_num [OMA.S_mo_104023.discr], ?_, ?_, by norm_num [OMA.S_mo_104023.equation], by omega, by omega, ?_, ?_, by decide⟩
  · intro d h1 h2
    have h := dvd_add (h1.mul_right 9) (h2.mul_right (-8))
    have e : OMA.S_mo_104023.c4 1 1 * 9 + OMA.S_mo_104023.discr 1 1 1 0 * (-8) = 1 := by norm_num [OMA.S_mo_104023.c4, OMA.S_mo_104023.discr]
    rw [e] at h
    exact h
  · intro x
    unfold OMA.S_mo_104023.equation
    ring
  · intro i
    cases i <;> rfl
  · intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      show OMA.S_mo_104023.inertiaDiff (OMA.S_mo_104023.iterateDiff k) = OMA.S_mo_104023.testPoint
      rw [ih]
      exact hfix

end OMA.MO104023

theorem OMA.solution : type_of% @OMA.S_mo_104023.main := by
  exact OMA.MO104023.main'
