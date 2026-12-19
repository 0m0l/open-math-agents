import OMAStatements.S_mo_419082
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419082.main := by
  have hE : ¬ IsUnit (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp [Matrix.det_fin_two]
  let k : OMA.S_mo_419082.KeyExchange (ZMod 3) 2 :=
    { M₀ := !![1, 0; 0, 0], N_A := 1, N_B := 1, X_A := 1, X_B := 1,
      singular_M₀ := hE, invertible_X_A := isUnit_one, invertible_X_B := isUnit_one,
      noninvertible_M_A := by simpa using hE, noninvertible_M_B := by simpa using hE,
      commutes_M_A_M_B := rfl }
  refine ⟨3, by norm_num, le_rfl, 2, le_rfl, k, !![1, 0; 0, 0], !![1, 0; 0, 0], !![1, 1; 0, 0], !![1, 0; 0, 0], ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [k, OMA.S_mo_419082.KeyExchange.PA, OMA.S_mo_419082.KeyExchange.PB, OMA.S_mo_419082.KeyExchange.SA,
        OMA.S_mo_419082.KeyExchange.SB, OMA.S_mo_419082.KeyExchange.MA, OMA.S_mo_419082.KeyExchange.MB] <;> decide
  · simp only [OMA.S_mo_419082.KeyExchange.IsGoodKey, OMA.S_mo_419082.KeyExchange.secret,
      OMA.S_mo_419082.KeyExchange.MA, OMA.S_mo_419082.KeyExchange.MB, k, pow_one]
    decide
