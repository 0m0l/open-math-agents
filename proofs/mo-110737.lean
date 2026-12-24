import OMAStatements.S_mo_110737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_110737.main := by
  have key : ∀ (c : ℤ) (m : ℤ), m ∣ c → c.natAbs < m.natAbs → c = 0 := by
    intro c m h hl
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hl
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro a b p hp h
    have h1 := h ((a-b).natAbs + 1) (by omega)
    have : a - b = 0 := by
      apply key _ _ h1
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by omega))
    omega
  · intro a b h
    obtain ⟨q, hq, hd⟩ := h (a-b).natAbs
    have : a - b = 0 := key _ _ hd (by simpa using hq)
    omega
  · intro a b p M ha hb hM hd
    have : a - b = 0 := by
      apply key _ _ hd
      rw [Int.natAbs_natCast]
      have h1 : (a-b)^2 < (M:ℤ)^2 := by
        have : (16:ℤ) * p < (M:ℤ)^2 := by exact_mod_cast hM
        nlinarith [sq_nonneg (a+b)]
      have h2 := abs_lt_of_sq_lt_sq h1 (by positivity)
      rw [Int.abs_eq_natAbs] at h2
      exact_mod_cast h2
    omega
  · rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two, ZMod.card]
