import OMAStatements.S_mo_84004
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Proof for https://mathoverflow.net/questions/84004 (discrete white noise on the Heisenberg group).
Credit: @bigdegenenergy

Induction on the number of steps, generalising over the starting point: one step of the
averaged walk adds `2 h^2` to the horizontal second moment and `h^2 * radial p` to the squared
central coordinate (cross terms cancel by symmetry of the signs).
-/

namespace OMA.P_mo_84004

open OMA.S_mo_84004

theorem moments (h : ℝ) : ∀ (n : ℕ) (p : H),
    avg h n radial p = radial p + 2*n*h^2 ∧
      avg h n areaSq p = areaSq p + n*h^2*radial p + n*((n:ℝ)-1)*h^4 := by
  intro n
  induction n with
  | zero =>
    intro p
    simp [avg]
  | succ n ih =>
    intro p
    obtain ⟨r1, a1⟩ := ih (prod p (h,h,0))
    obtain ⟨r2, a2⟩ := ih (prod p (h,-h,0))
    obtain ⟨r3, a3⟩ := ih (prod p (-h,h,0))
    obtain ⟨r4, a4⟩ := ih (prod p (-h,-h,0))
    refine ⟨?_, ?_⟩
    · rw [avg, r1, r2, r3, r4]
      simp only [radial, prod]
      push_cast
      ring
    · rw [avg, a1, a2, a3, a4]
      simp only [radial, areaSq, prod]
      push_cast
      ring

end OMA.P_mo_84004

theorem OMA.solution : type_of% @OMA.S_mo_84004.main := by
  intro h n
  refine ⟨fun p => OMA.P_mo_84004.moments h n p, ?_⟩
  intro hn
  rw [(OMA.P_mo_84004.moments h n (0,0,0)).2]
  have hn0 : (n:ℝ) ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  have h2 : h^2 = 1/(n:ℝ) := by
    field_simp
    rw [mul_comm]
    exact hn
  simp only [OMA.S_mo_84004.areaSq, OMA.S_mo_84004.radial]
  rw [show h^4 = (h^2)^2 by ring, h2]
  field_simp
  ring
