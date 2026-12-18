import OMAStatements.S_arxiv_2312_02100

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_02100.main := by
  intro R _ p hp _ t D B htD htB hDB hD
  have h1 : Commute (t * D) B := htB.mul_left hDB
  have hpow : (t * D + B) ^ p = t ^ p * D + B ^ p := by
    rw [add_pow_char_of_commute p h1, htD.mul_pow, hD]
  refine ⟨hpow, ?_⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have htp : t ^ (p - 1) * t = t ^ p := by
    rw [← pow_succ, hp1]
  rw [hpow, mul_add, ← mul_assoc, htp]
  noncomm_ring
