import OMAStatements.S_mo_459083
import Mathlib

-- Problem: mo-459083
-- Upstream: https://mathoverflow.net/questions/459083
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux459083

theorem pow_mod3 (n : ℕ) : (2 : ZMod 3) ^ n = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have : (n + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (n + 1) % 2 = 0 := by omega
      simp [h, this]; decide

end OMA.Aux459083

open OMA.S_mo_459083 in
theorem OMA.solution : type_of% @OMA.S_mo_459083.main := by
  intro n hn
  rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | h5
  · show Function.Bijective (fun i : Fin 5 => ((([4, 6, 8, 12, 20] : List ℕ).getD i 0 : ℕ) : ZMod 5)) ↔ _
    rw [Fintype.bijective_iff_injective_and_card]; decide
  · show Function.Bijective (fun i : Fin 6 => ((([5, 8, 16, 24, 120, 600] : List ℕ).getD i 0 : ℕ) : ZMod 6)) ↔ _
    rw [Fintype.bijective_iff_injective_and_card]; decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    show Function.Bijective (fun i : Fin 3 =>
      ((([m + 5 + 1, 2 * (m + 5), 2 ^ (m + 5)] : List ℕ).getD i 0 : ℕ) : ZMod 3)) ↔ _
    generalize m + 5 = n
    rw [Fintype.bijective_iff_injective_and_card]
    simp only [ZMod.card, Fintype.card_fin, and_true]
    have hfun : (fun i : Fin 3 => ((([n + 1, 2 * n, 2 ^ n] : List ℕ).getD i 0 : ℕ) : ZMod 3)) =
        ![((n : ZMod 3) + 1), 2 * (n : ZMod 3), (2 : ZMod 3) ^ n] := by
      funext i; fin_cases i <;> simp
    rw [hfun]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = 6 * q + r := ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 6).symm⟩
    have h6 : (6 : ZMod 3) = 0 := rfl
    have h64 : (2 : ZMod 3) ^ 6 = 1 := rfl
    have hmod : (6 * q + r) % 6 = r := by omega
    rw [hmod]
    push_cast
    rw [h6, zero_mul, zero_add, pow_add, pow_mul, h64, one_pow, one_mul]
    interval_cases r <;> decide
