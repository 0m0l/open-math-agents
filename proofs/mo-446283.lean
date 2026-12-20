import OMAStatements.S_mo_446283
import Mathlib
open OMA.S_mo_446283

private theorem bounds (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) : a + b ≤ 2 ^ (cost a b + 1) := by
  unfold cost
  split_ifs with h h'
  · obtain rfl : a = b := by omega
    simp [(Nat.coprime_self _).1 hc]
  · have := bounds (a - b) b (by omega) hb (by simpa [Nat.Coprime, Nat.gcd_sub_self_left h'.le] using hc)
    rw [pow_succ]; omega
  · have := bounds a (b - a) ha (by omega) (by simpa [Nat.Coprime, Nat.gcd_sub_self_right (by omega : a ≤ b)] using hc)
    rw [pow_succ]; omega
termination_by a + b
decreasing_by all_goals omega

theorem OMA.solution : type_of% @OMA.S_mo_446283.main := by
  intro n hn k hk
  rw [mean, le_div_iff₀ (by exact_mod_cast Finset.card_pos.2 ⟨1, by simp [choices]; omega⟩)]
  calc (k : ℚ) * (choices n).card = ∑ a ∈ choices n, (k : ℚ) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun a h => by
      simp [choices] at h
      have := bounds a (n - a) (by omega) (by omega) h.2
      rw [Nat.add_sub_cancel' (by omega)] at this
      exact_mod_cast Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 (hk.trans_le this))
