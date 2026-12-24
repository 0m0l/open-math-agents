import OMAStatements.S_mo_266362

/-
Source: https://mathoverflow.net/questions/266362
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)
-/

open OMA.S_mo_266362

private theorem Ncard (E : ℝ) (hE : 0 ≤ E) : (N E : ℝ) = 2 * ⌊E⌋ + 1 := by
  have hs : {n : ℤ | |(n : ℝ)| ≤ E} = ↑(Finset.Icc (-⌊E⌋) ⌊E⌋) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.coe_Icc, Set.mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, Int.le_floor.mpr h2⟩
      have : -n ≤ ⌊E⌋ := Int.le_floor.mpr (by push_cast; linarith)
      omega
    · rintro ⟨h1, h2⟩
      have a : ((-n : ℤ) : ℝ) ≤ E := Int.le_floor.mp (by omega)
      have b : (n : ℝ) ≤ E := Int.le_floor.mp h2
      push_cast at a
      constructor <;> linarith
  have h0 : 0 ≤ ⌊E⌋ := Int.floor_nonneg.mpr hE
  unfold N
  rw [hs, Set.ncard_coe_finset, Int.card_Icc]
  have : ((⌊E⌋ + 1 - -⌊E⌋).toNat : ℤ) = 2 * ⌊E⌋ + 1 := by omega
  exact_mod_cast this

theorem OMA.solution : type_of% @OMA.S_mo_266362.main := by
  refine ⟨Ncard, ?_, ?_, ?_⟩
  · intro E hE
    have h1 := Int.floor_le E
    have h2 := Int.lt_floor_add_one E
    unfold osc
    rw [Ncard E hE]
    constructor <;> linarith
  · intro E hE
    unfold osc
    rw [Ncard E hE, Ncard (E + 1) (by linarith), Int.floor_add_one]
    push_cast
    ring
  · intro E hE
    have h1 := Int.floor_le E
    unfold osc
    rw [Ncard E hE]
    constructor
    · intro h
      exact ⟨⌊E⌋, by linarith⟩
    · rintro ⟨n, rfl⟩
      rw [Int.floor_intCast]
      ring
