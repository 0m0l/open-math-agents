import OMAStatements.S_oeis_a376868

-- Problem: A376868: a(n) = n! * 4^binomial(n, 2).
-- Upstream: formal-conjectures statements/oeis-a376868.lean:0 (declaration OMA.S_oeis_a376868.main)
-- Credit: @marcelopierry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset Matrix OMA.S_oeis_a376868

theorem OMA.solution : type_of% @OMA.S_oeis_a376868.main := fun n => by
  have h (c : Fin n) : ∑ r : Fin n → Fin 2, (r c : ℕ) = 2 ^ (n - 1) := by
    simp [← (Equiv.funSplitAt c _).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [← permanent_transpose (map _ _), permanent]
  rw [sum_comm, a, n.choose_two_right, show 4 = 2 ^ 2 by rfl, ← pow_mul,
    Nat.two_mul_div_two_of_even n.even_mul_pred_self]
  exact (sum_congr rfl fun σ _ => (Fintype.prod_sum fun i (r : Fin n → Fin 2) => (r (σ i) : ℕ)).symm).trans (by
    simp [h, Fintype.card_perm, pow_mul'])
