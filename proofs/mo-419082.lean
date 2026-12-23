-- Credit: @zhibuzhibu
import OMAStatements.S_mo_419082

open OMA.S_mo_419082

theorem OMA.solution : type_of% @OMA.S_mo_419082.main := by
  let k : KeyExchange (ZMod 3) 2 :=
    { M₀ := 0
      N_A := 1
      N_B := 1
      X_A := 1
      X_B := 1
      singular_M₀ := by simp
      invertible_X_A := by simp
      invertible_X_B := by simp
      noninvertible_M_A := by simp
      noninvertible_M_B := by simp
      commutes_M_A_M_B := by simp }
  refine ⟨3, by norm_num, by norm_num,
    2, by norm_num, k, 1, 0, 1, 0, ?_⟩
  constructor
  · simp [KeyExchange.IsPseudoKey,
      KeyExchange.PA, KeyExchange.PB,
      KeyExchange.SA, KeyExchange.SB,
      KeyExchange.MA, KeyExchange.MB, k]
  · simp [KeyExchange.IsGoodKey, KeyExchange.secret,
      KeyExchange.MA, KeyExchange.MB, k]
