import OMAStatements.S_oeis_a393172
import Mathlib

/-!
Strong induction modulo 4: for m ≥ 2, a(m) ≡ 2 if m is a power of 2 and a(m) ≡ 0 otherwise.
In the recurrence for a(n + 2) with n ≥ 1, the convolution is 2·a(1)·a(n + 1) plus products of
two even terms, hence 0 mod 4. In the binomial sum, the k = 0 term vanishes, the terms with
k + 1 not a power of 2 vanish, and a term with k + 1 = 2^j is 2·C(2^j, n + 1 - k) mod 4, where the
binomial is odd only for n + 1 - k = 2^j (Lucas), that is n + 2 = 2^(j+1). So the sum is 2 exactly
when n + 2 is a power of 2.
-/

open OMA.S_oeis_a393172 Classical in
theorem key : ∀ m, 2 ≤ m → (a m : ZMod 4) = if ∃ k : ℕ, m = 2 ^ k then 2 else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [if_pos ⟨1, rfl⟩, a.eq_3]
    simp [a.eq_2]
  have hv : ∀ i, 2 ≤ i → i < n + 2 → 2 * (a i : ZMod 4) = 0 := by
    intro i hi hl
    rw [ih i hl hi]
    split_ifs <;> decide
  have hs : ∀ i j, 2 ≤ i → i < n + 2 → 2 ≤ j → j < n + 2 → (a i : ZMod 4) * a j = 0 := by
    intro i j hi hl hj hk
    rw [ih i hl hi, ih j hk hj]
    split_ifs <;> decide
  have hc : ∑ j : Fin (n + 1), (a (j + 1) : ZMod 4) * a (n + 1 - j) = 0 := by
    rw [Fintype.sum_eq_add 0 (Fin.last n)]
    · simp [a.eq_2, ← two_mul]
      exact hv _ (by omega) (by omega)
    · simp [Fin.ext_iff]
      omega
    · rintro c ⟨h0, hl⟩
      have := c.2
      have : c.1 ≠ 0 := fun h => h0 (Fin.ext (by simp [h]))
      have : c.1 ≠ n := fun h => hl (Fin.ext (by simp [h]))
      exact hs _ _ (by omega) (by omega) (by omega) (by omega)
  have tz : ∀ k : Fin (n + 1), ¬ (2 * (k + 1 : ℕ) = n + 2 ∧ ∃ j, (k + 1 : ℕ) = 2 ^ j) →
      (-1 : ZMod 4) ^ (n + 1 - k) * ((k + 1 : ℕ).choose (n + 1 - k) : ZMod 4) * a (k + 1) = 0 := by
    intro k hk
    have := k.2
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < n + 1 - 0)]
      simp
    rw [ih (k + 1) (by omega) (by omega)]
    split_ifs with hp
    · obtain ⟨j, hj⟩ := hp
      obtain ⟨c, hc⟩ := Nat.prime_two.dvd_choose_pow (by omega : n + 1 - k ≠ 0) fun (h : _ = 2 ^ j) => hk ⟨by omega, j, hj⟩
      rw [hj, hc]
      push_cast
      linear_combination (-1 : ZMod 4) ^ (n + 1 - k : ℕ) * c * (by decide : (4 : ZMod 4) = 0)
    · simp
  rw [a.eq_3]
  push_cast [hc, zero_sub]
  split_ifs with hP
  · obtain ⟨e, he⟩ := hP
    rcases e with _ | _ | i
    · norm_num at he <;> omega
    · norm_num at he <;> omega
    have := Nat.one_le_two_pow (n := i)
    rw [pow_succ, pow_succ] at he
    rw [Finset.sum_eq_single (⟨2 * 2 ^ i - 1, by omega⟩ : Fin (n + 1))]
    · dsimp only
      rw [show 2 * 2 ^ i - 1 + 1 = 2 ^ (i + 1) by rw [pow_succ]; omega,
        show n + 1 - (2 * 2 ^ i - 1) = 2 ^ (i + 1) by rw [pow_succ]; omega,
        Nat.choose_self, ih _ (by omega) (by omega), if_pos ⟨_, rfl⟩]
      rcases neg_one_pow_eq_or (ZMod 4) (2 ^ (i + 1)) with h | h <;> rw [h] <;> decide
    · intro b _ hb
      exact tz b fun ⟨h, _⟩ => hb (Fin.ext (by dsimp only; omega))
    · simp
  · rw [Finset.sum_eq_zero fun k _ => tz k fun ⟨_, j, hj⟩ => hP ⟨j + 1, by rw [pow_succ]; omega⟩, neg_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a393172.main := by
  intro n hn
  have hk := key n hn
  constructor <;> intro hp <;> exact (ZMod.intCast_eq_intCast_iff _ _ 4).1 (by simp [hk, hp])
