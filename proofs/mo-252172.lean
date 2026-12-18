import OMAStatements.S_mo_252172

-- One simp call turns occupation = 1/2 into E n k = mu (exp x + 1 = 1 + 1 iff x = 0);
-- the level sets are closed as preimages of a closed singleton.
theorem OMA.solution : type_of% @OMA.S_mo_252172.main := fun E μ θ hθ hc =>
  ⟨by ext; simp [OMA.S_mo_252172.occupation, hθ.ne', sub_eq_zero, ← one_add_one_eq_two],
    fun n => isClosed_singleton.preimage (hc n)⟩
