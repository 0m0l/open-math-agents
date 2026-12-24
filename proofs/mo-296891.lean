import OMAStatements.S_mo_296891

open OMA.S_mo_296891

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296891.main) := by
  rintro ⟨k, hk, U, hc, hinv⟩
  have h : ((0, 1) : k × k) ∈ weightSubspace k ⊔ U := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨w, hw, v, hv, heq⟩ := Submodule.mem_sup.mp h
  change w.2 = 0 at hw
  have hv₂ : v.2 = 1 := by
    have hs : w.2 + v.2 = 1 := congrArg Prod.snd heq
    rwa [hw, zero_add] at hs
  have hd : unipotentAct k 1 v - v ∈ weightSubspace k := by
    change v.2 - v.2 = 0
    exact sub_self _
  have hz := Submodule.disjoint_def.mp hc.disjoint _ hd (U.sub_mem (hinv 1 v hv) hv)
  have hf : v.1 + ((1 : ℤ) : k) * v.2 = v.1 := congrArg Prod.fst (sub_eq_zero.mp hz)
  simp [hv₂] at hf
