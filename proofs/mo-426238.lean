import OMAStatements.S_mo_426238

open OMA.S_mo_426238

theorem OMA.solution : type_of% @OMA.S_mo_426238.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L inst B h u v w
    constructor
    · unfold mukaiPair
      rw [h u.2.1 v.2.1]
      ring
    · simp only [mukaiPair, Prod.fst_add, Prod.snd_add, map_add, AddMonoidHom.add_apply]
      ring
  · intro L inst B M h
    simp [mukaiPair, h] <;> norm_num
  · intro L inst B M k h
    simp only [mukaiPair, h]
    constructor <;> intro hk <;> linarith
  · intro h0 h1 h2 hz0 hz2 he
    omega
  · norm_num
  · intro e0 e1 e2 ho0 ho2 he
    omega
  · intro L inst B H M h
    simp [slopeOf, h]
