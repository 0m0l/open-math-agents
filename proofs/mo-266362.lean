import OMAStatements.S_mo_266362

open OMA.S_mo_266362

theorem OMA.solution : type_of% @OMA.S_mo_266362.main := by
  have count (E : ℝ) (hE : 0 ≤ E) : (N E : ℝ) = 2 * ⌊E⌋ + 1 := by
    have h0 := Int.floor_nonneg.mpr hE
    have hs : {n : ℤ | |(n : ℝ)| ≤ E} = (↑(Finset.Icc (-⌊E⌋) ⌊E⌋) : Set ℤ) := by
      ext n
      rw [Finset.coe_Icc, Set.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]
      rfl
    have hN : (N E : ℤ) = 2 * ⌊E⌋ + 1 := by
      unfold N
      rw [hs, Set.ncard_coe_finset, Int.card_Icc]
      omega
    exact_mod_cast hN
  have formula (E : ℝ) (hE : 0 ≤ E) : osc E = 2 * ⌊E⌋ + 1 - 2 * E := by
    rw [osc, count E hE]
  refine ⟨count, ?_, ?_, ?_⟩
  · intro E hE
    rw [formula E hE]
    constructor <;> linarith [Int.floor_le E, Int.lt_floor_add_one E]
  · intro E hE
    rw [formula E hE, formula (E + 1) (by linarith), Int.floor_add_one]
    push_cast
    ring
  · intro E hE
    rw [formula E hE]
    constructor
    · intro h
      exact ⟨⌊E⌋, by linarith⟩
    · rintro ⟨n, rfl⟩
      rw [Int.floor_intCast]
      ring
