import OMAStatements.S_mo_228694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228694.main := by
  intro n hn
  set F : (Fin n → Fin n → Bool) → ℤ := fun M => ∏ i : Fin n, ∏ j : Fin n,
        ((∑ k : Fin n, if M i k then (1 : ℤ) else 0) -
          ∑ k : Fin n, if M k j then (1 : ℤ) else 0) with hF
  have hT : ∀ M, F (Equiv.piComm (fun _ _ => Bool) M) = -F M := by
    intro M
    simp only [hF, Equiv.piComm_apply, Function.swap]
    rw [Finset.prod_comm]
    have e : ∀ i j : Fin n, ((∑ k : Fin n, if M k i then (1 : ℤ) else 0) -
          ∑ k : Fin n, if M j k then (1 : ℤ) else 0) =
        -((∑ k : Fin n, if M j k then (1 : ℤ) else 0) -
          ∑ k : Fin n, if M k i then (1 : ℤ) else 0) := fun i j => by ring
    simp only [e, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
      Finset.prod_const, hn.neg_one_pow]
    ring
  have hS : ∑ M, F M = -∑ M, F M := by
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.piComm (fun _ _ => Bool)) F]
    simp only [hT]
  linarith
