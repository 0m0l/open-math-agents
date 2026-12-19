import OMAStatements.S_mo_99632
import Mathlib

-- Problem: mo-99632
-- Upstream: https://mathoverflow.net/questions/99632
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_99632
open OMA.S_mo_99632

lemma sums {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

end OMA.Aux_mo_99632

open OMA.S_mo_99632 OMA.Aux_mo_99632

theorem OMA.solution : type_of% @OMA.S_mo_99632.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n m M
    have deg (D : Fin n → Int) : divDeg (pushDiv M.toFun D) = divDeg D := by
      simp only [divDeg, pushDiv, sums]
      rw [Finset.sum_comm]
      simp
    have pp (D : Fin m → Int) (Q : Fin m) :
        pushDiv M.toFun (pullDiv M.toFun M.ram D) Q = (M.deg : Int) * D Q := by
      rw [← M.fiber_deg Q]
      simp only [pushDiv, pullDiv, sums, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : M.toFun i = Q <;> simp [h]
    refine ⟨deg, ?_, ?_, pp, ?_, ?_⟩
    · intro P R Q
      have scale (p : Prop) [Decidable p] (x : Int) :
          (if p then x else 0) = (if p then 1 else 0 : Int) * x := by
        split <;> simp
      unfold pushDiv
      rw [sums]
      simp_rw [fun i => scale (M.toFun i = Q) (deltaDiv P i - deltaDiv R i), mul_sub, Finset.sum_sub_distrib]
      simp [deltaDiv, mul_ite]
      simp [eq_comm]
    · intro D
      rw [← deg (pullDiv M.toFun M.ram D)]
      simp only [divDeg, sums, pp, Finset.mul_sum]
    · intro D f
      simp only [divPair, pushDiv, sums, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [ite_mul]
    · intro D g
      simp only [divPair, pullDiv, traceFun, sums, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := Fin m))]
      simp [mul_ite, mul_left_comm, mul_comm]
  · intro n σ τ h k D i
    have e (j : Fin n) : τ j = i ↔ j = σ i := by
      constructor
      · intro a
        rw [← a, k]
      · rintro rfl
        exact h i
    simp [pullDiv, pushDiv, sums, e]
  · refine ⟨deltaDiv 1 - deltaDiv 0, by decide, ?_⟩
    rintro ⟨_, q, h⟩
    change (3 : Int) - 2 = 5 * q at h
    omega
  · intro v
    unfold phiShear phiDual
    ext <;> dsimp <;> ring
  · intro v
    unfold phiShear phiDual
    ext <;> dsimp <;> ring
  · exact ⟨(1, 0), by decide⟩
