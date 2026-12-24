import OMAStatements.S_mo_195245
import Mathlib

-- Problem: mo-195245
-- Upstream: https://mathoverflow.net/questions/195245
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_195245

inductive Class4 where
  | unit | pos | neg | sink
  deriving DecidableEq

open Class4

def sum4 : Class4 → Class4 → Class4
  | unit, x => x
  | x, unit => x
  | _, _ => sink

def flip4 : Class4 → Class4
  | pos => neg
  | neg => pos
  | x => x

def model : OMA.S_mo_195245.OrientedManifoldMonoid Class4 where
  csum := sum4
  sphere := unit
  rev := flip4
  csum_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  csum_comm := by intro x y; cases x <;> cases y <;> rfl
  sphere_csum := by intro x; rfl
  rev_rev := by intro x; cases x <;> rfl
  rev_sphere := rfl
  rev_csum := by intro x y; cases x <;> cases y <;> rfl

end OMA.Aux_mo_195245

theorem OMA.solution : type_of% @OMA.S_mo_195245.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S O M N
    exact ⟨Or.inr (O.rev_csum M N).symm, Or.inr (by rw [O.rev_csum, O.rev_rev])⟩
  · intro S O sig add rev
    constructor
    · intro M h e
      have t := rev M
      rw [e] at t
      omega
    · intro M N hm hn e
      rcases e with e | e
      · have t := congrArg sig e
        rw [add, add, rev] at t
        omega
      · have t := congrArg sig e
        rw [add, rev, add, rev] at t
        omega
  · intro S O cancel M N hm hn e
    rcases e with e | e
    · exact hn (cancel M _ _ e.symm)
    · rw [O.rev_csum, O.rev_rev, O.csum_comm M N, O.csum_comm (O.rev M) N] at e
      exact hm (cancel N _ _ e.symm)
  · open OMA.Aux_mo_195245 in
      refine ⟨Class4, model, Class4.pos, Class4.pos, ?_, ?_, Or.inl rfl⟩
    all_goals intro h; cases h
  · intro p q hp hg
    unfold OMA.S_mo_195245.LensOrientedEquiv
    rw [show q - -q = 2 * q by ring, show q * -q - 1 = -(q * q + 1) by ring,
      ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, dvd_neg,
      ← Int.dvd_iff_emod_eq_zero]
    refine or_iff_right ?_
    intro h
    have d := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_mul, Int.natAbs_natCast] at d
    have c : Nat.Coprime p q.natAbs := hg
    have b : p ≤ 2 := Nat.le_of_dvd (by decide) (c.dvd_of_dvd_mul_right d)
    omega
  · unfold OMA.S_mo_195245.LensOrientedEquiv
    decide
