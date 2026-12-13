import OMAStatements.S_mse_3506375

open OMA.S_mse_3506375

theorem OMA.solution : type_of% @OMA.S_mse_3506375.main := by
  have grow (x : ℤ) (hx : 6 ≤ x.natAbs) : x.natAbs < (step x).natAbs := by
    unfold step
    split <;> omega
  have bound (n : ℕ) : 6 + n ≤ ((step^[n]) 6).natAbs := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := grow ((step^[n]) 6) (by omega)
      omega
  refine ⟨by decide, by norm_num, by norm_num, ?_⟩
  intro C
  exact ⟨C, by have h := bound C; omega⟩
