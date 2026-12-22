import OMAStatements.S_oeis_a352991

/-!
# Reduction of OEIS A352991 (Kashihara's problem): residue classes settled

Notation: N is the concatenation of the rotation by r of 1, 2, ..., m (m at least 2, r below m),
and x is its last block (x = m when r = 0, else x = r).

Proved here, unconditionally, for every exponent at least 2:
* the digit sum of N is m(m+1)/2 modulo 9, so for m mod 9 in 2, 3, 5, 6 the number N is
  divisible by 3 but not by 9, hence not a perfect power;
* N agrees with x modulo 10^d (d the number of digits of x), and for a one-digit x at least 2
  the last two digits of N are those of the pair x-1, x; so N is not a perfect power when it is
  divisible by 2 or 5 exactly once (x at least 10 with x mod 4 = 2, or 5 dividing x but not 25;
  a one-digit x in 4, 5, 8).

What is left is split by the exponent (every exponent at least 2 has a prime factor):
* H1, squares: here also x mod 4 must be 0 or 1 and x mod 25 a square residue when x is at
  least 10, and a one-digit x must be 1, 6 or 9 (the other ones give a last-two-digit pair that
  is not a square modulo 100);
* H2, odd prime exponents p: here also, when x is at least 100, the powers of 2 and 5 dividing x
  are not exactly 2, 4, 5 or 25 (the last three digits would make N divisible by 2 or 5 once or
  twice, below the exponent p).
-/

namespace OMA.R_oeis_a352991_R1

/-- Squares. -/
def H1 : Prop :=
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ∈ [0, 1] ∧ x % 25 ∈ [0, 1, 4, 6, 9, 11, 14, 16, 19, 21, 24]) →
    (x < 10 → x ∈ [1, 6, 9]) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 2

/-- Odd prime exponents. -/
def H2 : Prop :=
  ∀ m r x b p : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) → p.Prime → p ≠ 2 →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ p

lemma concat_snoc (l : List ℕ) (x : ℕ) :
    OMA.S_oeis_a352991.concat (l ++ [x]) =
      x + 10 ^ (Nat.digits 10 x).length * OMA.S_oeis_a352991.concat l := by
  simp [OMA.S_oeis_a352991.concat, List.reverse_append, Nat.ofDigits_append, Nat.ofDigits_digits]

lemma flat_sum_mod (l : List ℕ) : (l.flatMap (Nat.digits 10)).sum % 9 = l.sum % 9 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons]
    rw [Nat.add_mod, ih, ← (Nat.modEq_nine_digits_sum a), ← Nat.add_mod]

lemma concat_mod9 (l : List ℕ) : OMA.S_oeis_a352991.concat l % 9 = l.sum % 9 := by
  unfold OMA.S_oeis_a352991.concat
  rw [Nat.ofDigits_modEq' 10 1 9 (by decide), Nat.ofDigits_one, flat_sum_mod, List.sum_reverse]

lemma two_sum (m : ℕ) : 2 * (List.range' 1 m).sum = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.sum_append, mul_add, ih]
    simp
    ring

lemma range'_snoc (n : ℕ) : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
  rw [List.range'_concat]
  simp [Nat.add_comm]

lemma rot_shape (m r : ℕ) (hr : r < m) :
    ∃ l, (List.range' 1 m).rotate r = l ++ List.range' 1 (if r = 0 then m else r) := by
  by_cases h0 : r = 0
  · subst h0
    exact ⟨[], by simp⟩
  · refine ⟨(List.range' 1 m).drop r, ?_⟩
    rw [if_neg h0, List.rotate_eq_drop_append_take (by simp; omega),
      List.take_range'_of_length_ge (by omega)]

lemma tail_mod (l : List ℕ) (x k : ℕ) (hk : 10 ^ k ≤ 10 * x) :
    OMA.S_oeis_a352991.concat (l ++ [x]) % 10 ^ k = x % 10 ^ k := by
  rw [concat_snoc]
  have h1 : x < 10 ^ (Nat.digits 10 x).length := Nat.lt_base_pow_length_digits (by norm_num)
  have h2 : k ≤ (Nat.digits 10 x).length := by
    by_contra h
    rw [not_le] at h
    have : 10 ^ ((Nat.digits 10 x).length + 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this
    omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2
  rw [he, pow_add, mul_assoc, Nat.add_mul_mod_self_left]

lemma tail2 (l : List ℕ) (a x : ℕ) (ha : 0 < a) (ha' : a < 10) (hx : 0 < x) (hx' : x < 10) :
    OMA.S_oeis_a352991.concat (l ++ [a, x]) % 100 = (10 * a + x) % 100 := by
  have e : l ++ [a, x] = (l ++ [a]) ++ [x] := by simp
  rw [e, concat_snoc, concat_snoc, Nat.digits_of_lt 10 x (by omega) hx',
    Nat.digits_of_lt 10 a (by omega) ha']
  simp only [List.length_singleton, pow_one]
  omega

lemma no_pow {q k e c N Q : ℕ} (hq : q.Prime) (hQ : Q = q ^ k) (h1 : N % q = 0)
    (h2 : N % Q ≠ 0) (hk : k ≤ e) (hN : N = c ^ e) : False := by
  subst hQ hN
  have hb : q ∣ c := hq.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h1)
  exact h2 (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow q hk).trans (pow_dvd_pow_of_dvd hb e)))

lemma sq_mod4 (c : ℕ) : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt c (show 0 < 4 by norm_num)
  generalize c % 4 = t at h ⊢
  interval_cases t <;> simp

lemma sq_mod25 (c : ℕ) : c ^ 2 % 25 ∈ [0, 1, 4, 6, 9, 11, 14, 16, 19, 21, 24] := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt c (show 0 < 25 by norm_num)
  generalize c % 25 = t at h ⊢
  interval_cases t <;> simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352991.main := by
  intro h1 h2 m hm r hr hpow
  obtain ⟨b, j, hj, hN⟩ := hpow
  obtain ⟨l, hl⟩ := rot_shape m r hr
  generalize hxdef : (if r = 0 then m else r) = x at hl
  have hx1 : 1 ≤ x := by rw [← hxdef]; split_ifs <;> omega
  generalize hNdef : OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) = N at hN
  -- the last block decides N modulo 100 and 1000
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  have hshape : (List.range' 1 m).rotate r = (l ++ List.range' 1 n) ++ [n + 1] := by
    rw [hl, range'_snoc, List.append_assoc]
  have F100 : 10 ≤ n + 1 → N % 100 = (n + 1) % 100 := fun h => by
    rw [← hNdef, hshape]; exact tail_mod _ _ 2 (by norm_num; omega)
  have F1000 : 100 ≤ n + 1 → N % 1000 = (n + 1) % 1000 := fun h => by
    rw [← hNdef, hshape]; exact tail_mod _ _ 3 (by norm_num; omega)
  have F2 : 1 ≤ n → n + 1 < 10 → N % 100 = 11 * (n + 1) - 10 := fun h h' => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e : (List.range' 1 m).rotate r = (l ++ List.range' 1 k) ++ [k + 1, k + 2] := by
      rw [hl, range'_snoc, range'_snoc, List.append_assoc, List.append_assoc]; simp
    rw [← hNdef, e, tail2 _ _ _ (by omega) (by omega) (by omega) (by omega)]
    omega
  -- the digit sum decides N modulo 9
  have F9 : (m % 9 = 2 ∨ m % 9 = 3 ∨ m % 9 = 5 ∨ m % 9 = 6) → N % 3 = 0 ∧ N % 9 ≠ 0 := by
    intro hm9
    have hS := two_sum m
    have hN9 : N % 9 = (List.range' 1 m).sum % 9 := by
      rw [← hNdef, concat_mod9, (List.rotate_perm _ _).sum_eq]
    have h0 := Nat.mod_modEq m 9
    have hM : (m % 9 * (m % 9 + 1)) % 9 = (m * (m + 1)) % 9 := h0.mul (h0.add_right 1)
    generalize (List.range' 1 m).sum = S at hS hN9
    generalize m * (m + 1) = M at hS hM
    have ht := Nat.mod_lt m (show 0 < 9 by norm_num)
    generalize m % 9 = t at hm9 hM ht
    interval_cases t <;> simp at hm9 hM <;> omega
  obtain ⟨p, hp, hpj⟩ := Nat.exists_prime_and_dvd (show j ≠ 1 by omega)
  have hc : N = (b ^ (j / p)) ^ p := by rw [hN, ← pow_mul, Nat.div_mul_cancel hpj]
  have h2p := hp.two_le
  have hm9 : m % 9 ∈ [0, 1, 4, 7, 8] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    by_contra h
    obtain ⟨h3, h9⟩ := F9 (by omega)
    exact no_pow Nat.prime_three (Q := 9) (by norm_num) h3 h9 hj hN
  -- divisible by 2 or 5 exactly once: excluded for every exponent
  have v2 : 10 ≤ n + 1 → (n + 1) % 4 ≠ 2 := fun h h' =>
    no_pow Nat.prime_two (k := 2) (Q := 4) (by norm_num) (by omega) (by have := F100 h; omega) hj hN
  have v5 : 10 ≤ n + 1 → (n + 1) % 25 = 0 ∨ (n + 1) % 5 ≠ 0 := fun h => by
    by_contra h'
    exact no_pow Nat.prime_five (k := 2) (Q := 25) (by norm_num) (by have := F100 h; omega)
      (by have := F100 h; omega) hj hN
  have small : n + 1 < 10 → n + 1 ∈ [1, 2, 3, 6, 7, 9] := fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    by_contra h'
    have h100 := F2 (by omega) h
    rcases (show n + 1 = 4 ∨ n + 1 = 5 ∨ n + 1 = 8 by omega) with e | e | e
    · exact no_pow Nat.prime_two (k := 2) (Q := 4) (by norm_num) (by omega) (by omega) hj hN
    · exact no_pow Nat.prime_five (k := 2) (Q := 25) (by norm_num) (by omega) (by omega) hj hN
    · exact no_pow Nat.prime_two (k := 2) (Q := 4) (by norm_num) (by omega) (by omega) hj hN
  by_cases hp2 : p = 2
  · subst hp2
    refine h1 m r (n + 1) (b ^ (j / 2)) hm hr hxdef.symm hm9 ?_ ?_ (hNdef.trans hc)
    · intro h
      have h100 := F100 h
      have s4 := sq_mod4 (b ^ (j / 2))
      have s25 := sq_mod25 (b ^ (j / 2))
      rw [← hc] at s4 s25
      simp only [List.mem_cons, List.not_mem_nil, or_false] at s25 ⊢
      omega
    · intro h
      have s4 := sq_mod4 (b ^ (j / 2))
      have s25 := sq_mod25 (b ^ (j / 2))
      rw [← hc] at s4 s25
      simp only [List.mem_cons, List.not_mem_nil, or_false] at s25 ⊢
      by_contra h'
      have h100 := F2 (by omega) h
      omega
  · have h3p : 3 ≤ p := by
      rcases hp.eq_two_or_odd with e | e
      · exact absurd e hp2
      · omega
    refine h2 m r (n + 1) (b ^ (j / p)) p hm hr hxdef.symm hp hp2 hm9
      (fun h => ⟨v2 h, v5 h⟩) ?_ small (hNdef.trans hc)
    intro h
    have h1000 := F1000 h
    constructor
    · by_contra h'
      exact no_pow Nat.prime_two (k := 3) (Q := 8) (by norm_num) (by omega) (by omega) h3p hc
    · by_contra h'
      exact no_pow Nat.prime_five (k := 3) (Q := 125) (by norm_num) (by omega) (by omega) h3p hc

end OMA.R_oeis_a352991_R1
