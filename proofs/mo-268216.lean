import OMAStatements.S_mo_268216

-- Problem: Lovász theta of complete multipartite graphs
-- Upstream: formal-conjectures statements/mo-268216.lean:0 (declaration OMA.S_mo_268216.main)
-- Credit: @archittyagi06 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- G is the comap of the complete graph along Prod.fst, label is finProdFinEquiv after swapping;
-- upper bound by sq_sum_le_card_mul_sum_sq on each block, lower bound by testing a block indicator.
theorem OMA.solution : type_of% @OMA.S_mo_268216.main := fun r s hr hs => by
  refine ⟨.comap Prod.fst ⊤, (Equiv.prodComm _ _).trans finProdFinEquiv, fun u v => by simp [Nat.mod_eq_of_lt, Fin.val_inj], ⟨fun u v => if u.1 = v.1 then 1 else 0, fun u v => by simp [eq_comm], fun u v h => by simp_all, fun x => ?_⟩, fun t ⟨M, _, h, q⟩ => ?_⟩
  · simp only [Fintype.sum_prod_type, ite_mul]
    simp
    rw [Finset.mul_sum]
    gcongr
    rw [← Finset.sum_mul, ← sq]
    exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
  · have := q fun u => if u.1 = ⟨0, hs⟩ then 1 else 0
    simp only [Fintype.sum_prod_type] at this
    simp [h] at this
    exact le_of_mul_le_mul_right this (Nat.cast_pos.2 hr)
