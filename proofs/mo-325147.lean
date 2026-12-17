import OMAStatements.S_mo_325147
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_325147.main := by
  refine ⟨?_, ?_⟩
  · intro n c v h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have hv : c v = 0 := by omega
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), c i ≤ (if i = v then 0 else 1) := by
      intro i _
      split_ifs with hi
      · subst hi; omega
      · have := h2 i hi; omega
    have hs := Finset.sum_le_sum hle
    simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one] at hs
    have : (Finset.univ.filter (fun i : Fin n => ¬ i = v)).card = n - 1 := by
      rw [Finset.filter_ne' Finset.univ v, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hn : 1 ≤ n := by have := v.isLt; omega
    omega
  · intro n v
    refine ⟨fun u => if u = v then 0 else 1, ?_, by simp, ?_⟩
    · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_ne' Finset.univ v, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    · intro u; simp only []; split_ifs <;> omega
