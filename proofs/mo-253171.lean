import OMAStatements.S_mo_253171
import Mathlib.Tactic

open OMA.S_mo_253171

namespace OMA.S_mo_253171_sol

private theorem sq_zero_iff (p q : Int) :
    (q * (2 * p + q) = 0 ∧ p * (p + 2 * q) = 0) ↔ p = 0 ∧ q = 0 := by
  constructor
  · rintro ⟨hq, hp⟩
    rcases mul_eq_zero.mp hq with hq | hq <;>
      rcases mul_eq_zero.mp hp with hp | hp <;> omega
  · rintro ⟨rfl, rfl⟩
    simp

private theorem square_pairings (u : H2Flag) :
    cup3 u u classA = u.q * (2 * u.p + u.q) ∧
    cup3 u u classB = u.p * (u.p + 2 * u.q) := by
  constructor <;> simp [cup3, classA, classB] <;> ring

end OMA.S_mo_253171_sol

theorem OMA.solution : type_of% @OMA.S_mo_253171.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro s t y1 y2
    simp [onFlag, triv1]
  · intro s t ⟨y0, y1, y2⟩
    simp [onFlag, triv1]
    constructor <;> intro h <;> omega
  · intro u v x1 x2
    simp [onFlag, triv2]
    ring
  · intro u v ⟨x0, x1, x2⟩
    simp [onFlag, triv2]
    rw [mul_comm x1 u, mul_comm x2 v]
    constructor <;> intro h <;> omega
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro p q hA hB
    simp [cup3, classA, classB] at hA hB
    exact ⟨hB, hA⟩
  · exact OMA.S_mo_253171_sol.square_pairings
  · intro u
    obtain ⟨hA, hB⟩ := OMA.S_mo_253171_sol.square_pairings u
    rw [hA, hB]
    exact OMA.S_mo_253171_sol.sq_zero_iff u.p u.q
