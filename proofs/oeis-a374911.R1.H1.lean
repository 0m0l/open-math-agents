import OMAReductions.R_oeis_a374911_R1

-- Step oeis-a374911.R1.H1: hypothesis H1 of reduction oeis-a374911.R1
-- Credit: @nunukim
-- H1 := ∀ bound : ℕ, ∃ n : ℕ, bound ≤ a n ∧ Even (a n)
--
-- Idea. Write e(j) = (3^j - 1) % j and say C k j when j, e j, ..., e^[k-1] j are all nonzero.
--   * a(3^j) = a(3^j - 1) + 1 and a(3^j - 1) = a(2^N % N) + a(3^(e j)) with N = 3^j - 1,
--     so C k j gives k ≤ a(3^j).
--   * e(3^j - 1) = 3^(e j) - 1, so C k j gives C k (3^j - 1).
--   * If m > 1 is coprime to 3 and p > 3^m is a prime with p ≡ 1 mod φ(m), then
--     3^(mp) % (mp) = 3^m, so e(mp) = 3^m - 1 and C k m gives C (k+1) (mp).
--   * a(3^m) and a(3^m - 1) differ by one: one of them is even.

section

open OMA.S_oeis_a374911

namespace OMA.A374911Step

theorem a0 : a 0 = 1 := by rw [a.eq_def]; simp

theorem au {n : ℕ} (hn : n ≠ 0) : a n = a (2 ^ n % n) + a (3 ^ n % n) :=
  (a.eq_def n).trans (dif_neg hn)

theorem pm {x n r : ℕ} (h : x % n = r) (hr : 0 < r) (hn : 0 < n) : (x - 1) % n = r - 1 := by
  have := h ▸ Nat.mod_lt x hn
  rw [← Nat.div_add_mod x n, h, Nat.add_sub_assoc hr, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem a3 {j : ℕ} (hj : j ≠ 0) : a (3 ^ j) = a (3 ^ j - 1) + 1 := by
  have ht := Nat.le_self_pow hj 3
  have H : (3 : ℤ) ^ (j + 1) ∣ 2 ^ 3 ^ j + 1 := by
    simpa [(Odd.pow (by decide : Odd 3)).neg_one_pow] using
      dvd_sub_pow_of_dvd_sub (p := 3) (a := (2 : ℤ)) (b := -1) (by norm_num) j
  have h : 2 ^ 3 ^ j + 1 ≡ 3 ^ j - 1 + 1 [MOD 3 ^ j] := by
    rw [Nat.sub_add_cancel (by omega), Nat.ModEq, Nat.mod_self]
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast (pow_dvd_pow 3 j.le_succ).trans H)
  rw [au (by omega), Nat.mod_eq_zero_of_dvd (pow_dvd_pow 3 (Nat.lt_pow_self (by norm_num)).le), a0,
    Nat.mod_eq_of_modEq (Nat.ModEq.add_right_cancel' 1 h) (by omega)]

theorem ls {r j : ℕ} (h : r < j) : 3 ^ r < 3 ^ j - 1 := by
  have := Nat.pow_le_pow_right (by norm_num : 0 < 3) h
  have := pow_succ 3 r
  have := pow_pos (by norm_num : 0 < 3) r
  omega

theorem tp {j : ℕ} (hj : j ≠ 0) : 3 ^ (3 ^ j - 1) % (3 ^ j - 1) = 3 ^ ((3 ^ j - 1) % j) := by
  have k := ((Nat.modEq_sub (Nat.one_le_pow j 3 (by norm_num))).pow
    ((3 ^ j - 1) / j)).mul_right (3 ^ ((3 ^ j - 1) % j))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at k
  exact Nat.mod_eq_of_modEq k (ls (Nat.mod_lt _ (by omega)))

def C : ℕ → ℕ → Prop
  | 0, _ => True
  | k + 1, j => j ≠ 0 ∧ C k ((3 ^ j - 1) % j)

theorem A : ∀ k j, C k j → k ≤ a (3 ^ j)
  | 0, _, _ => Nat.zero_le _
  | k + 1, j, ⟨hj, h⟩ => by
    have := A k _ h
    have := Nat.le_self_pow hj 3
    rw [a3 hj, au (by omega), tp hj]
    omega

theorem B : ∀ k j, C k j → C k (3 ^ j - 1)
  | 0, _, _ => trivial
  | k + 1, j, ⟨hj, h⟩ => by
    have := Nat.le_self_pow hj 3
    refine ⟨by omega, ?_⟩
    rw [pm (tp hj) (pow_pos (by norm_num) _) (by omega)]
    exact B k _ h

theorem pq {m p : ℕ} (hm : 1 < m) (hc : Nat.Coprime 3 m) (hp : p.Prime) (hl : 3 ^ m < p)
    (h1 : p ≡ 1 [MOD m.totient]) : 3 ^ (m * p) % (m * p) = 3 ^ m := by
  have hA : 3 ^ (m * p) % m = 3 ^ m % m := by
    rw [Nat.pow_totient_mod hm hc, (h1.mul_left m :), mul_one, ← Nat.pow_totient_mod hm hc]
  have hB : 3 ^ (m * p) ≡ 3 ^ m [MOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_mul, ← ZMod.natCast_eq_natCast_iff]
    simp [ZMod.pow_card]
  exact Nat.mod_eq_of_modEq ((Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_of_lt_prime
    (by omega) ((Nat.lt_pow_self (by norm_num)).trans hl) hp).symm).1 ⟨hA, hB⟩)
    (hl.trans_le (Nat.le_mul_of_pos_left p (by omega)))

theorem ex (k : ℕ) : ∃ m, 1 < m ∧ Nat.Coprime 3 m ∧ C k m := by
  induction k with
  | zero => exact ⟨2, one_lt_two, by norm_num, trivial⟩
  | succ k ih =>
    obtain ⟨m, hm, hc, h⟩ := ih
    obtain ⟨p, hp, hl, h1⟩ :=
      Nat.exists_prime_gt_modEq_one (3 ^ m) (Nat.totient_pos.2 (by omega : 0 < m)).ne'
    have := Nat.le_self_pow (by omega : m ≠ 0) 3
    have hq := Nat.mul_pos (by omega : 0 < m) hp.pos
    refine ⟨m * p, hm.trans_le (Nat.le_mul_of_pos_right m hp.pos),
      hc.mul_right ((Nat.coprime_primes Nat.prime_three hp).2 (by omega)), hq.ne', ?_⟩
    rw [pm (pq hm hc hp hl h1) (by omega) hq]
    exact B k m h

end OMA.A374911Step

open OMA.A374911Step in
theorem OMA.solution : OMA.R_oeis_a374911_R1.H1 := fun b => by
  obtain ⟨m, -, -, h⟩ := ex (b + 1)
  have := A _ _ h
  have e := a3 h.1
  by_cases he : Even (a (3 ^ m - 1))
  · exact ⟨_, by omega, he⟩
  · exact ⟨_, by omega, e ▸ Nat.even_add_one.2 he⟩

end
