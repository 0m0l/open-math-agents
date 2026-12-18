import OMAStatements.S_mo_250313
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250313.main) := by
  intro h
  have h2 : Units.mk0 (2 : ℂ) two_ne_zero ≠ 1 := by
    intro e; have := congrArg (fun u : ℂˣ => (u : ℂ)) e; norm_num at this
  have := h 2 le_rfl 2 {(2, 1)} {(2, Units.mk0 (2 : ℂ) two_ne_zero)} ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ ?_
  · simp only [Multiset.singleton_inj, Prod.mk.injEq, true_and] at this
    exact h2 this.symm
  · funext i
    have hi : i.val = 0 := by have := i.isLt; omega
    simp only [OMA.S_mo_250313.drinfeld, hi, zero_add]
    rw [Multiset.filter_singleton, Multiset.filter_singleton]
    simp
