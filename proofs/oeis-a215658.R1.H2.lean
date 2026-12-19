import OMAReductions.R_oeis_a215658_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-- A product congruent to three modulo four has a prime divisor in that class. -/
private theorem prime_factor_three (n : ℕ) (hn : n % 4 = 3) :
    ∃ q, q.Prime ∧ q % 4 = 3 ∧ q ∣ n := by
  induction n using Nat.recOnMul with
  | zero => norm_num at hn
  | one => norm_num at hn
  | prime p hp => exact ⟨p, hp, hn, dvd_rfl⟩
  | mul a b ha hb =>
    have table : ∀ i j : Fin 4, (i.val * j.val) % 4 = 3 → i.val = 3 ∨ j.val = 3 := by decide
    rw [Nat.mul_mod] at hn
    rcases table ⟨a % 4, Nat.mod_lt _ (by decide)⟩ ⟨b % 4, Nat.mod_lt _ (by decide)⟩ hn with h | h
    · obtain ⟨q, hq, h3, hd⟩ := ha h
      exact ⟨q, hq, h3, dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨q, hq, h3, hd⟩ := hb h
      exact ⟨q, hq, h3, dvd_mul_of_dvd_right hd _⟩

/-- For p congruent to three modulo four, an odd square adjusts p so that
division by four or eight gives a smaller number congruent to three modulo four. -/
private theorem small_factor_of_sum (p : ℕ) (hp : 17 < p) (h3 : p % 4 = 3) :
    ∃ x m : ℕ, m % 4 = 3 ∧ m < p ∧ m ∣ p + x ^ 2 := by
  have table : ∀ r : Fin 32, r.val % 4 = 3 → ∃ x : Fin 8,
      (r.val + x.val ^ 2) % 16 = 12 ∨ (r.val + x.val ^ 2) % 32 = 24 := by decide
  obtain ⟨x, hx⟩ := table ⟨p % 32, Nat.mod_lt _ (by decide)⟩ (by simpa using h3)
  have hbound : x.val ^ 2 ≤ 49 :=
    Nat.pow_le_pow_left (by omega : x.val ≤ 7) 2
  change (p % 32 + x.val ^ 2) % 16 = 12 ∨ (p % 32 + x.val ^ 2) % 32 = 24 at hx
  rcases hx with h | h
  · exact ⟨x.val, (p + x.val ^ 2) / 4, by omega, by omega, 4, by omega⟩
  · exact ⟨x.val, (p + x.val ^ 2) / 8, by omega, by omega, 8, by omega⟩

theorem OMA.solution : OMA.R_oeis_a215658_R1.H2 := by
  intro p hp hlarge
  let _ : Fact p.Prime := ⟨hp⟩
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) with h1 | h3
  · -- The first even square above p differs from p by less than p.
    let x := 2 * (p.sqrt / 2 + 1)
    have hlow : p < x ^ 2 :=
      (Nat.lt_succ_sqrt' p).trans_le (Nat.pow_le_pow_left (by dsimp [x]; omega) 2)
    have hupp : x ^ 2 < 2 * p := by
      by_cases hs : 5 ≤ p.sqrt
      · have hx : x ≤ p.sqrt + 2 := by dsimp [x]; omega
        have hsq := Nat.pow_le_pow_left hx 2
        nlinarith [Nat.sqrt_le' p, Nat.mul_le_mul_right p.sqrt hs]
      · have hx : x ≤ 6 := by dsimp [x]; omega
        have hsq := Nat.pow_le_pow_left hx 2
        omega
    have hmod : x ^ 2 % 4 = 0 := by simp [x, mul_pow]
    obtain ⟨q, hq, hq3, hd⟩ := prime_factor_three (x ^ 2 - p) (by omega)
    have hqp : q < p := (Nat.le_of_dvd (by omega) hd).trans_lt (by omega)
    let _ : Fact q.Prime := ⟨hq⟩
    refine ⟨q, hq, hq3, hqp, (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h1 (by omega)).2 ?_⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_sub hlow.le, Nat.cast_pow, sub_eq_zero] at hz
    exact ⟨(x : ZMod q), by simpa only [pow_two] using hz.symm⟩
  · obtain ⟨x, m, hm, hmp, hd⟩ := small_factor_of_sum p hlarge h3
    obtain ⟨q, hq, hq3, hqm⟩ := prime_factor_three m hm
    have hqp : q < p := (Nat.le_of_dvd (by omega) hqm).trans_lt hmp
    let _ : Fact q.Prime := ⟨hq⟩
    refine ⟨q, hq, hq3, hqp,
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h3 hq3 hqp.ne').2 ?_⟩
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact ZMod.prime_ne_zero q p hqp.ne (by simpa using hy)
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 (hqm.trans hd)
    push_cast at hz
    rw [hy] at hz
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy0
      (show (x : ZMod q) ^ 2 = -y ^ 2 by linear_combination hz) hq3
