import OMAStatements.S_mo_154721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_154721.main := by
  intro p hp r hr f hdeg hf
  by_contra hne
  have h0 : ∑ x : ZMod p, f.eval x = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_comm (γ := ZMod p), ← Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => by
      rw [FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) i (by simp at hi; rw [ZMod.card]; omega), mul_zero]
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  simp_rw [hf] at h0
  have hg := geom_sum_mul r (n+1)
  rw [← Fin.sum_univ_eq_sum_range (r ^ ·), ZMod.pow_card] at hg
  erw [h0, zero_mul] at hg
  exact hr (sub_eq_zero.1 hg.symm)
