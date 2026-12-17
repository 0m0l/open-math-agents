import OMAReductions.R_oeis_a374911_R1

-- Step oeis-a374911.R1.H1: hypothesis H1 of reduction oeis-a374911.R1
-- Credit: @nunukim
-- H1 := ∀ bound : ℕ, ∃ n : ℕ, bound ≤ a n ∧ Even (a n)
--
-- Idea. Write e(j) = (3^j - 1) % j and say C k j when j, e j, ..., e^[k-1] j are all nonzero.
--   * a(3^j) = a(3^j - 1) + 1 and a(3^j - 1) = a(2^N % N) + a(3^(e j)) with N = 3^j - 1,
--     so C k j gives k ≤ a(3^j).
--   * e(3^j - 1) = 3^(e j) - 1, so C k j gives C k (3^j - 1).
--   * If m is coprime to 3 and p > 3^m is a prime with p ≡ 1 mod φ(m), then
--     3^(mp) % (mp) = 3^m, so e(mp) = 3^m - 1 and C k m gives C (k+1) (mp).
--   * a(3^m) and a(3^m - 1) differ by one: one of them is even.

open OMA.S_oeis_a374911

namespace OMA.A374911Step

theorem a0 : a 0 = 1 := by rw [a.eq_def]; simp

theorem au {n : ℕ} (hn : n ≠ 0) : a n = a (2 ^ n % n) + a (3 ^ n % n) :=
  (a.eq_def n).trans (dif_neg hn)

theorem pm {x n r : ℕ} (h : x % n = r) (hr : 0 < r) (hn : r < n) : (x - 1) % n = r - 1 := by
  rw [← Nat.div_add_mod x n, h, Nat.add_sub_assoc hr, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem ti (j : ℕ) : (3 : ℤ) ^ (j + 1) ∣ 2 ^ 3 ^ j + 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (3 ^ j * 3 ^ (j + 1) * c ^ 2 - 3 ^ (j + 1) * c + 1), ?_⟩
    rw [pow_succ 3 j, pow_mul, eq_sub_of_add_eq hc]
    ring

theorem a3 {j : ℕ} (hj : j ≠ 0) : a (3 ^ j) = a (3 ^ j - 1) + 1 := by
  have ht := Nat.le_self_pow hj 3
  have h : 2 ^ 3 ^ j + 1 ≡ 3 ^ j - 1 + 1 [MOD 3 ^ j] := by
    rw [Nat.sub_add_cancel (by omega)]
    exact (Nat.modEq_zero_iff_dvd.2 ((pow_dvd_pow 3 j.le_succ).trans
      (Int.natCast_dvd_natCast.1 (by exact_mod_cast ti j)))).trans
      (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
  rw [au (by omega), Nat.mod_eq_zero_of_dvd (pow_dvd_pow 3 (Nat.lt_pow_self (by norm_num)).le), a0,
    Eq.trans (Nat.ModEq.add_right_cancel' 1 h) (Nat.mod_eq_of_lt (by omega))]

theorem ls {r j : ℕ} (h : r < j) : 3 ^ r < 3 ^ j - 1 := by
  have := Nat.pow_le_pow_right (by norm_num : 0 < 3) h
  have := pow_succ 3 r
  have := pow_pos (by norm_num : 0 < 3) r
  omega

theorem tp {j : ℕ} (hj : j ≠ 0) : 3 ^ (3 ^ j - 1) % (3 ^ j - 1) = 3 ^ ((3 ^ j - 1) % j) := by
  have k := ((((Nat.modEq_iff_dvd' (Nat.one_le_pow j 3 (by norm_num))).2 dvd_rfl).symm).pow
    ((3 ^ j - 1) / j)).mul_right (3 ^ ((3 ^ j - 1) % j))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at k
  exact Eq.trans k (Nat.mod_eq_of_lt (ls (Nat.mod_lt _ (Nat.pos_of_ne_zero hj))))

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
    rw [pm (tp hj) (pow_pos (by norm_num) _) (ls (Nat.mod_lt _ (Nat.pos_of_ne_zero hj)))]
    exact B k _ h

theorem pq {m p : ℕ} (hm : 0 < m) (hc : Nat.Coprime 3 m) (hp : p.Prime) (hl : 3 ^ m < p)
    (h1 : p ≡ 1 [MOD m.totient]) : 3 ^ (m * p) % (m * p) = 3 ^ m := by
  have hA : 3 ^ (m * p) ≡ 3 ^ m [MOD m] := by
    obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hp.one_le).1 h1.symm
    have := ((Nat.ModEq.pow_totient hc).pow d).mul_left 3
    rw [one_pow, mul_one, ← pow_mul, ← pow_succ', ← hd, Nat.sub_add_cancel hp.one_le] at this
    rw [mul_comm, pow_mul]
    exact this.pow m
  have hB : 3 ^ (m * p) ≡ 3 ^ m [MOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    rw [pow_mul, ← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact ZMod.pow_card _
  exact Eq.trans ((Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hm
      ((Nat.lt_pow_self (by norm_num)).trans hl))))).1 ⟨hA, hB⟩)
    (Nat.mod_eq_of_lt (hl.trans_le (Nat.le_mul_of_pos_left p hm)))

theorem ex (k : ℕ) : ∃ m, 0 < m ∧ Nat.Coprime 3 m ∧ C k m := by
  induction k with
  | zero => exact ⟨1, one_pos, by norm_num, trivial⟩
  | succ k ih =>
    obtain ⟨m, hm, hc, h⟩ := ih
    obtain ⟨p, hp, hl, h1⟩ := Nat.exists_prime_gt_modEq_one (3 ^ m) (Nat.totient_pos.2 hm).ne'
    have := Nat.le_self_pow hm.ne' 3
    have hq := Nat.mul_pos hm hp.pos
    refine ⟨m * p, hq, hc.mul_right ((Nat.coprime_primes Nat.prime_three hp).2 (by omega)),
      hq.ne', ?_⟩
    rw [pm (pq hm hc hp hl h1) (by omega) (hl.trans_le (Nat.le_mul_of_pos_left p hm))]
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
