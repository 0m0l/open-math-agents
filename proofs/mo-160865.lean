import OMAStatements.S_mo_160865

theorem OMA.solution : type_of% @OMA.S_mo_160865.main := by
  intro R _ _ _ a
  constructor
  · intro h
    have ht : Module.IsTorsionBySet R a (IsLocalRing.maximalIdeal R : Set R) := by
      intro x r
      apply Subtype.ext
      have hm : (r : R) * (x : R) ∈ IsLocalRing.maximalIdeal R * a :=
        Ideal.mul_mem_mul r.2 x.2
      rw [h] at hm
      simpa using hm
    refine ⟨ht.module, fun r x => ?_⟩
    exact Module.IsTorsionBySet.mk_smul ht r x
  · rintro ⟨inst, hc⟩
    rw [eq_bot_iff, Ideal.mul_le]
    intro r hr x hx
    have h0 : IsLocalRing.residue R r = 0 := (IsLocalRing.residue_eq_zero_iff r).2 hr
    have key := hc r ⟨x, hx⟩
    rw [h0, zero_smul] at key
    have := congrArg Subtype.val key
    simpa using this.symm
