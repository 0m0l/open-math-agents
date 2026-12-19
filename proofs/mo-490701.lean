import OMAStatements.S_mo_490701
import Mathlib
open OMA.S_mo_490701
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490701.main) := by
  intro h
  have := h √2
  have e := (AddCircle.denseRange_zsmul_coe_iff.2 (by simpa using irrational_sqrt_two)).equalizer (g := fun y : Circle1 => (⟦(0, y)⟧ : Quotient (leaves √2))) (h := fun _ => ⟦0⟧) (continuous_quotient_mk'.comp (by fun_prop)) continuous_const (funext fun n => Quotient.sound ⟨-n, ?_, ?_⟩)
  · obtain ⟨t, ht, hs⟩ := Quotient.exact (congrFun e ((1/2 : ℝ) : Circle1))
    obtain ⟨n, rfl⟩ := (AddCircle.coe_eq_zero_iff _).1 (by simpa using ht.symm)
    rw [← AddCircle.coe_add] at hs
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).1 hs.symm
    have : ((2 * m - 1) ^ 2 : ℝ) = 8 * n ^ 2 := by simp at hm; rw [hm]; ring_nf; simp; ring
    have : (2 * m - 1) ^ 2 = 8 * n ^ 2 := by exact_mod_cast this
    ring_nf at this; omega
  · simp
  · dsimp; rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add]; ring_nf; simp
