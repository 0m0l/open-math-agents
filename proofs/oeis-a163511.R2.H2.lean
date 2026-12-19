import OMAReductions.R_oeis_a163511_R2

-- Step oeis-a163511.R2.H2: hypothesis H2 of reduction oeis-a163511.R2
-- Credit: @sonyafarmer54-art
-- H2 := ∀ p u j y : ℕ, p.Prime → Odd u → 0 < u → (p = 2 ∨ p = 3 ∨ u = 1 ∨ (∃ s w : ℕ, 2 ≤ s ∧ u+1 = 2^s*(2^(p-1)*w+1)) ∨ (∃ s : ℕ, 2 ≤ s ∧ u = 2^s+1) ∨ (∃ s v : ℕ, 1 ≤ s ∧ Odd v ∧ u = 2^s*v+1 ∧ ¬p ∣ s-1)) → a ((2^j*u)^p) ≠ y^p

/-- State of the binary walk after the digits of `n` below its leading one. -/
def OMA.a163511_W (s : ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  ((Nat.digits 2 n).dropLast).foldl OMA.S_oeis_a163511.step s

/-- Value produced by the walk started in state `s` (current prime, running product). -/
def OMA.a163511_V (s : ℕ × ℕ) (n : ℕ) : ℕ :=
  (OMA.a163511_W s n).2 * (OMA.a163511_W s n).1

theorem OMA.a163511_a_eq (n : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a163511.a n = OMA.a163511_V (2, 1) n := by
  unfold OMA.S_oeis_a163511.a OMA.a163511_V OMA.a163511_W
  rw [if_neg hn]

/-- `nextP q` is a prime above `q` (Bertrand). -/
theorem OMA.a163511_nextP (q : ℕ) (hq : q ≠ 0) :
    (OMA.S_oeis_a163511.nextP q).Prime ∧ q < OMA.S_oeis_a163511.nextP q := by
  obtain ⟨r, hr, hqr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul q hq
  unfold OMA.S_oeis_a163511.nextP
  cases h : (List.range (2 * q + 2)).find? (fun x => decide (q < x ∧ Nat.Prime x)) with
  | none =>
    rw [List.find?_eq_none] at h
    have := h r (List.mem_range.2 (by omega))
    simp [hqr, hr] at this
  | some x =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    simpa using ⟨this.2, this.1⟩

theorem OMA.a163511_V_one (q t : ℕ) : OMA.a163511_V (q, t) 1 = t * q := by
  simp [OMA.a163511_V, OMA.a163511_W]

theorem OMA.a163511_V_even (q t m : ℕ) (hm : 1 ≤ m) :
    OMA.a163511_V (q, t) (2 * m) = OMA.a163511_V (q, t * q) m := by
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  have hd : Nat.digits 2 (2 * m) = 0 :: Nat.digits 2 m := by
    rw [Nat.digits_def' (by norm_num) (by omega), h1, h2]
  have hne : Nat.digits 2 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  have hs : OMA.S_oeis_a163511.step (q, t) 0 = (q, t * q) := by
    simp [OMA.S_oeis_a163511.step]
  unfold OMA.a163511_V OMA.a163511_W
  rw [hd, List.dropLast_cons_of_ne_nil hne, List.foldl_cons, hs]

theorem OMA.a163511_V_odd (q t m : ℕ) (hm : 1 ≤ m) :
    OMA.a163511_V (q, t) (2 * m + 1) = OMA.a163511_V (OMA.S_oeis_a163511.nextP q, t) m := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  have hd : Nat.digits 2 (2 * m + 1) = 1 :: Nat.digits 2 m := by
    rw [Nat.digits_def' (by norm_num) (by omega), h1, h2]
  have hne : Nat.digits 2 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  have hs : OMA.S_oeis_a163511.step (q, t) 1 = (OMA.S_oeis_a163511.nextP q, t) := by
    simp [OMA.S_oeis_a163511.step]
  unfold OMA.a163511_V OMA.a163511_W
  rw [hd, List.dropLast_cons_of_ne_nil hne, List.foldl_cons, hs]

/-- Induction along binary expansions, starting from `1`. -/
theorem OMA.a163511_bin {P : ℕ → Prop} (h1 : P 1)
    (he : ∀ m, 1 ≤ m → P m → P (2 * m)) (ho : ∀ m, 1 ≤ m → P m → P (2 * m + 1)) :
    ∀ n, 1 ≤ n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact he m (by omega) (ih m (by omega) (by omega))
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using h1
      · exact ho m hm (ih m (by omega) hm)

theorem OMA.a163511_fact_mul (t q r : ℕ) (ht : t ≠ 0) (hq : q.Prime) (hr : r.Prime)
    (hne : r ≠ q) : (t * q).factorization r = t.factorization r := by
  rw [Nat.factorization_mul ht hq.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hq).1 h)), add_zero]

theorem OMA.a163511_fact_self (t q : ℕ) (ht : t ≠ 0) (hq : q.Prime) :
    (t * q).factorization q = t.factorization q + 1 := by
  rw [Nat.factorization_mul ht hq.ne_zero, Finsupp.add_apply, hq.factorization_self]

theorem OMA.a163511_pow_dvd (p y V q : ℕ) (h : V = y ^ p) : p ∣ V.factorization q := by
  rw [h, Nat.factorization_pow]
  exact ⟨y.factorization q, by simp⟩

/-- The walk never produces `0`, and it never changes the exponent of a prime below the
current one. -/
theorem OMA.a163511_keep : ∀ n, 1 ≤ n → ∀ q t : ℕ, q.Prime → t ≠ 0 →
    OMA.a163511_V (q, t) n ≠ 0 ∧ ∀ r : ℕ, r.Prime → r < q →
      (OMA.a163511_V (q, t) n).factorization r = t.factorization r := by
  refine OMA.a163511_bin ?_ ?_ ?_
  · intro q t hq ht
    rw [OMA.a163511_V_one]
    exact ⟨mul_ne_zero ht hq.ne_zero,
      fun r hr hrq => OMA.a163511_fact_mul t q r ht hq hr hrq.ne⟩
  · intro m hm ih q t hq ht
    rw [OMA.a163511_V_even q t m hm]
    obtain ⟨h0, h⟩ := ih q (t * q) hq (mul_ne_zero ht hq.ne_zero)
    exact ⟨h0, fun r hr hrq => by rw [h r hr hrq, OMA.a163511_fact_mul t q r ht hq hr hrq.ne]⟩
  · intro m hm ih q t hq ht
    rw [OMA.a163511_V_odd q t m hm]
    obtain ⟨hq', hlt⟩ := OMA.a163511_nextP q hq.ne_zero
    obtain ⟨h0, h⟩ := ih (OMA.S_oeis_a163511.nextP q) t hq' ht
    exact ⟨h0, fun r hr hrq => h r hr (lt_trans hrq hlt)⟩

/-- After a one-bit the exponent of the current prime is frozen. -/
theorem OMA.a163511_odd_fact (q t m : ℕ) (hq : q.Prime) (ht : t ≠ 0) (hm : 1 ≤ m) :
    (OMA.a163511_V (q, t) (2 * m + 1)).factorization q = t.factorization q := by
  rw [OMA.a163511_V_odd q t m hm]
  obtain ⟨hq', hlt⟩ := OMA.a163511_nextP q hq.ne_zero
  exact (OMA.a163511_keep m hm (OMA.S_oeis_a163511.nextP q) t hq' ht).2 q hq hlt

/-- `k` zero-bits multiply the product by the `k`-th power of the current prime. -/
theorem OMA.a163511_zeros (k : ℕ) : ∀ q t m : ℕ, 1 ≤ m →
    OMA.a163511_V (q, t) (2 ^ k * m) = OMA.a163511_V (q, t * q ^ k) m := by
  induction k with
  | zero => intro q t m _; simp
  | succ k ih =>
    intro q t m hm
    have h : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    rw [h, OMA.a163511_V_even q t _ (Nat.mul_pos (pow_pos (by norm_num) k) hm),
      ih q (t * q) m hm, show t * q * q ^ k = t * q ^ (k + 1) by ring]

/-- For an odd tail and a `p`-th power value, `p` divides the exponent of the current
prime, or that exponent plus one. -/
theorem OMA.a163511_exit (p y q t m : ℕ) (hq : q.Prime) (ht : t ≠ 0) (hm : Odd m)
    (h : OMA.a163511_V (q, t) m = y ^ p) :
    p ∣ t.factorization q ∨ p ∣ t.factorization q + 1 := by
  obtain ⟨k, rfl⟩ := hm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · right
    rw [← OMA.a163511_fact_self t q ht hq]
    refine OMA.a163511_pow_dvd p y _ q ?_
    rw [← h]; simp [OMA.a163511_V_one]
  · left
    rw [← OMA.a163511_odd_fact q t k hq ht hk]
    exact OMA.a163511_pow_dvd p y _ q h

/-- Squares: a square value forces `n ≡ 2 (mod 3)` when the current exponent is even and
`n ≡ 1 (mod 3)` when it is odd. -/
theorem OMA.a163511_mod3 (y : ℕ) : ∀ n, 1 ≤ n → ∀ q t : ℕ, q.Prime → t ≠ 0 →
    (∀ r : ℕ, r.Prime → q < r → t.factorization r = 0) →
    OMA.a163511_V (q, t) n = y ^ 2 →
    n % 3 = if t.factorization q % 2 = 0 then 2 else 1 := by
  refine OMA.a163511_bin ?_ ?_ ?_
  · intro q t hq ht _ h
    rw [OMA.a163511_V_one] at h
    have h2 := OMA.a163511_pow_dvd 2 y _ q h
    rw [OMA.a163511_fact_self t q ht hq] at h2
    split_ifs <;> omega
  · intro m hm ih q t hq ht hinv h
    rw [OMA.a163511_V_even q t m hm] at h
    have key := ih q (t * q) hq (mul_ne_zero ht hq.ne_zero)
      (fun r hr hqr => by rw [OMA.a163511_fact_mul t q r ht hq hr hqr.ne']; exact hinv r hr hqr) h
    rw [OMA.a163511_fact_self t q ht hq] at key
    split_ifs at key ⊢ <;> omega
  · intro m hm ih q t hq ht hinv h
    have h2 := OMA.a163511_pow_dvd 2 y _ q h
    rw [OMA.a163511_odd_fact q t m hq ht hm] at h2
    rw [OMA.a163511_V_odd q t m hm] at h
    obtain ⟨hq', hlt⟩ := OMA.a163511_nextP q hq.ne_zero
    have key := ih (OMA.S_oeis_a163511.nextP q) t hq' ht
      (fun r hr hqr => hinv r hr (lt_trans hlt hqr)) h
    rw [hinv _ hq' hlt] at key
    simp only [Nat.zero_mod, if_true] at key
    split_ifs <;> omega

/-- Cubes: a cube value forces `n` into residue classes mod 7 determined by the current
exponent mod 3. -/
theorem OMA.a163511_mod7 (y : ℕ) : ∀ n, 1 ≤ n → ∀ q t : ℕ, q.Prime → t ≠ 0 →
    (∀ r : ℕ, r.Prime → q < r → t.factorization r = 0) →
    OMA.a163511_V (q, t) n = y ^ 3 →
    (t.factorization q % 3 = 0 → n % 7 = 2 ∨ n % 7 = 4 ∨ n % 7 = 5) ∧
    (t.factorization q % 3 = 1 → n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 6) ∧
    (t.factorization q % 3 = 2 → n % 7 = 1 ∨ n % 7 = 3 ∨ n % 7 = 4) := by
  refine OMA.a163511_bin ?_ ?_ ?_
  · intro q t hq ht _ h
    rw [OMA.a163511_V_one] at h
    have h3 := OMA.a163511_pow_dvd 3 y _ q h
    rw [OMA.a163511_fact_self t q ht hq] at h3
    refine ⟨?_, ?_, ?_⟩ <;> intro _ <;> omega
  · intro m hm ih q t hq ht hinv h
    rw [OMA.a163511_V_even q t m hm] at h
    obtain ⟨a0, a1, a2⟩ := ih q (t * q) hq (mul_ne_zero ht hq.ne_zero)
      (fun r hr hqr => by rw [OMA.a163511_fact_mul t q r ht hq hr hqr.ne']; exact hinv r hr hqr) h
    rw [OMA.a163511_fact_self t q ht hq] at a0 a1 a2
    refine ⟨?_, ?_, ?_⟩ <;> intro hh
    · have := a1 (by omega); omega
    · have := a2 (by omega); omega
    · have := a0 (by omega); omega
  · intro m hm ih q t hq ht hinv h
    have h3 := OMA.a163511_pow_dvd 3 y _ q h
    rw [OMA.a163511_odd_fact q t m hq ht hm] at h3
    rw [OMA.a163511_V_odd q t m hm] at h
    obtain ⟨hq', hlt⟩ := OMA.a163511_nextP q hq.ne_zero
    obtain ⟨a0, _, _⟩ := ih (OMA.S_oeis_a163511.nextP q) t hq' ht
      (fun r hr hqr => hinv r hr (lt_trans hlt hqr)) h
    rw [hinv _ hq' hlt] at a0
    have key := a0 rfl
    refine ⟨?_, ?_, ?_⟩ <;> intro hh <;> omega

/-- The top gap: if the two highest one-bits of `n` are `c` places apart and the value is
a `p`-th power, then `p ∣ c`. -/
theorem OMA.a163511_top (p y c : ℕ) (hc : 1 ≤ c) : ∀ a q t R : ℕ, q.Prime → t ≠ 0 →
    (∀ r : ℕ, r.Prime → q < r → t.factorization r = 0) → R < 2 ^ a →
    OMA.a163511_V (q, t) (2 ^ (a + c) + 2 ^ a + R) = y ^ p → p ∣ c := by
  intro a
  induction a with
  | zero =>
    intro q t R hq ht hinv hR h
    have hR0 : R = 0 := by simpa using hR
    subst hR0
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    obtain ⟨hq', hlt⟩ := OMA.a163511_nextP q hq.ne_zero
    have hn : 2 ^ (0 + (c' + 1)) + 2 ^ 0 + 0 = 2 * (2 ^ c' * 1) + 1 := by ring
    rw [hn, OMA.a163511_V_odd q t _ (Nat.one_le_iff_ne_zero.2 (by positivity)),
      OMA.a163511_zeros c' _ t 1 le_rfl, OMA.a163511_V_one] at h
    have hd := OMA.a163511_pow_dvd p y _ (OMA.S_oeis_a163511.nextP q) h
    rw [OMA.a163511_fact_self _ _ (mul_ne_zero ht (pow_ne_zero _ hq'.ne_zero)) hq',
      Nat.factorization_mul ht (pow_ne_zero _ hq'.ne_zero), Finsupp.add_apply, hinv _ hq' hlt,
      Nat.factorization_pow, Finsupp.smul_apply, hq'.factorization_self] at hd
    simpa using hd
  | succ a ih =>
    intro q t R hq ht hinv hR h
    have hR' : R < 2 ^ a * 2 := by rwa [pow_succ] at hR
    rcases Nat.even_or_odd' R with ⟨R', rfl | rfl⟩
    · have hn : 2 ^ (a + 1 + c) + 2 ^ (a + 1) + 2 * R' = 2 * (2 ^ (a + c) + 2 ^ a + R') := by
        ring
      rw [hn, OMA.a163511_V_even q t _ (Nat.one_le_iff_ne_zero.2 (by positivity))] at h
      exact ih q (t * q) R' hq (mul_ne_zero ht hq.ne_zero)
        (fun r hr hqr => by rw [OMA.a163511_fact_mul t q r ht hq hr hqr.ne']; exact hinv r hr hqr)
        (by omega) h
    · have hn : 2 ^ (a + 1 + c) + 2 ^ (a + 1) + (2 * R' + 1) =
          2 * (2 ^ (a + c) + 2 ^ a + R') + 1 := by ring
      obtain ⟨hq', hlt⟩ := OMA.a163511_nextP q hq.ne_zero
      rw [hn, OMA.a163511_V_odd q t _ (Nat.one_le_iff_ne_zero.2 (by positivity))] at h
      exact ih (OMA.S_oeis_a163511.nextP q) t R' hq' ht
        (fun r hr hqr => hinv r hr (lt_trans hlt hqr)) (by omega) h

/-- `s` one-bits only advance the current prime. -/
theorem OMA.a163511_ones (s : ℕ) : ∀ q t r m : ℕ, q.Prime → 1 ≤ r → m + 1 = 2 ^ s →
    ∃ q' : ℕ, q'.Prime ∧ (1 ≤ s → q < q') ∧ q ≤ q' ∧
      OMA.a163511_V (q, t) (2 ^ s * r + m) = OMA.a163511_V (q', t) r := by
  induction s with
  | zero =>
    intro q t r m hq _ hm
    obtain rfl : m = 0 := by simpa using hm
    exact ⟨q, hq, by omega, le_rfl, by simp⟩
  | succ s ih =>
    intro q t r m hq hr hm
    rw [pow_succ] at hm
    obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' + 1 := ⟨(m - 1) / 2, by omega⟩
    have hm' : m' + 1 = 2 ^ s := by omega
    obtain ⟨hq1, hlt⟩ := OMA.a163511_nextP q hq.ne_zero
    obtain ⟨q', hq', _, hle, h⟩ := ih (OMA.S_oeis_a163511.nextP q) t r m' hq1 hr hm'
    refine ⟨q', hq', fun _ => lt_of_lt_of_le hlt hle, le_trans hlt.le hle, ?_⟩
    have hn : 2 ^ (s + 1) * r + (2 * m' + 1) = 2 * (2 ^ s * r + m') + 1 := by ring
    have hpos : 1 ≤ 2 ^ s * r + m' :=
      le_trans (Nat.mul_pos (pow_pos (by norm_num) s) hr) (Nat.le_add_right _ _)
    rw [hn, OMA.a163511_V_odd q t _ hpos, h]

/-- `u = 2 ^ s v + 1` with `v` odd and `p` an odd prime: `u ^ p = 1 + 2 ^ s (2 m + 1)`
with `m ≥ 1`. -/
theorem OMA.a163511_fam6_arith (p s v : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s)
    (hv : Odd v) :
    ∃ m : ℕ, 1 ≤ m ∧ (2 ^ s * v + 1) ^ p = 2 * (2 ^ (s - 1) * (2 * m + 1)) + 1 := by
  have hgeo := geom_sum_mul_add (2 ^ s * v) p
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i ∈ Finset.range p, (2 ^ s * v + 1) ^ i := ⟨_, rfl⟩
  rw [← hQ] at hgeo
  have hue : Even (2 ^ s * v) := (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right v
  have huo : Odd (2 ^ s * v + 1) := hue.add_one
  have hQodd : Odd Q := by
    rw [hQ, Finset.odd_sum_iff_odd_card_odd,
      Finset.filter_true_of_mem (fun i _ => huo.pow), Finset.card_range]
    exact hp.odd_of_ne_two hp2
  have hQp : p ≤ Q := by
    rw [hQ]
    calc p = ∑ _i ∈ Finset.range p, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => Nat.one_le_pow _ _ (by omega))
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨m, hm⟩ := hv.mul hQodd
  have hvpos : 1 ≤ v := by obtain ⟨c, rfl⟩ := hv; omega
  have hvQ : 3 ≤ v * Q := le_trans (le_trans hp3 hQp) (Nat.le_mul_of_pos_left Q (by omega))
  refine ⟨m, by omega, ?_⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [← hgeo, Nat.add_sub_cancel, ← hm]
  ring

/-- `u + 1 = 2 ^ s (2 ^ (p - 1) w + 1)`, `s ≥ 2`, `p ≥ 5` prime: the lowest `s` bits of
`u ^ p` are ones, followed by exactly `g = v₂(p - 1)` zeros. -/
theorem OMA.a163511_fam4_arith (p s w u : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 2 ≤ s)
    (hu : u + 1 = 2 ^ s * (2 ^ (p - 1) * w + 1)) :
    ∃ g m m0 : ℕ, 1 ≤ g ∧ g + 1 < p ∧ Odd m ∧ m0 + 1 = 2 ^ s ∧
      u ^ p = 2 ^ s * (2 ^ g * m) + m0 := by
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hu
  have hPodd : ¬ 2 ∣ P + 1 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h
    omega
  have hPeven : Even P := by
    rcases Nat.even_or_odd P with h | h
    · exact h
    · exact absurd (by obtain ⟨c, rfl⟩ := h; exact ⟨c + 1, by ring⟩) hPodd
  have hP0 : P ≠ 0 := by omega
  obtain ⟨g, hg⟩ : ∃ g, g = padicValNat 2 P := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by
    rw [hg]; exact one_le_padicValNat_of_dvd hP0 (even_iff_two_dvd.1 hPeven)
  have hgdvd : 2 ^ g ∣ P := by rw [hg]; exact pow_padicValNat_dvd
  have hgle : 2 ^ g ≤ P := Nat.le_of_dvd (by omega) hgdvd
  have hglt : g < 2 ^ g := Nat.lt_two_pow_self
  -- shape of `u`
  obtain ⟨s2, rfl⟩ : ∃ s2, s = s2 + 2 := ⟨s - 2, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ P * w + 1 := ⟨_, rfl⟩
  rw [← hc] at hu
  have hcodd : Odd c := by
    rw [hc]; exact ((Nat.even_pow.2 ⟨even_two, hP0⟩).mul_right w).add_one
  have hcpos : 1 ≤ c := by rw [hc]; omega
  have hX : 1 ≤ 2 ^ s2 * c := Nat.mul_pos (pow_pos (by norm_num) s2) hcpos
  have hu' : u = 2 * (2 * (2 ^ s2 * c) - 1) + 1 := by
    have : 2 ^ (s2 + 2) * c = 4 * (2 ^ s2 * c) := by ring
    rw [this] at hu
    omega
  have hu3 : 3 ≤ u := by omega
  have hnd : ¬ 2 ∣ u := by omega
  -- 2-adic valuations
  have hv1 : padicValNat 2 (u + 1) = s2 + 2 := by
    rw [hu, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (fun h => by
        obtain ⟨k, hk⟩ := hcodd; omega), add_zero]
  have hv2 : padicValNat 2 (u - 1) = 1 := by
    have hk : u - 1 = 2 * (2 * (2 ^ s2 * c) - 1) := by omega
    rw [hk, padicValNat.mul (by norm_num) (by omega), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by omega)]
  have hlte := padicValNat.pow_two_sub_pow (x := u) (y := 1) (by omega) (by omega) hnd hP0 hPeven
  rw [one_pow, hv1, hv2, ← hg] at hlte
  have hupow : 3 ≤ u ^ P :=
    le_trans hu3 (Nat.le_self_pow hP0 u)
  obtain ⟨k, θ, hθ, hkθ⟩ := Nat.exists_eq_two_pow_mul_odd (n := u ^ P - 1) (by omega)
  have hk : k = s2 + 2 + g := by
    have hval : padicValNat 2 (u ^ P - 1) = k := by
      rw [hkθ, padicValNat.mul (by positivity) (by obtain ⟨c', rfl⟩ := hθ; omega),
        padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun h => by obtain ⟨c', hc'⟩ := hθ; omega), add_zero]
    omega
  subst hk
  have huP : u ^ P = 2 ^ (s2 + 2 + g) * θ + 1 := by omega
  obtain ⟨d, hd⟩ : ∃ d, P = g + (d + 1) := ⟨P - g - 1, by omega⟩
  refine ⟨g, u * θ + 2 ^ (d + 1) * w, 2 ^ (s2 + 2) - 1, hg1, by omega, ?_, ?_, ?_⟩
  · have huodd : Odd u := Nat.odd_iff.2 (by omega)
    exact (huodd.mul hθ).add_even ((Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right w)
  · have : 1 ≤ 2 ^ (s2 + 2) := Nat.one_le_two_pow
    omega
  · have h1 : u ^ (P + 1) + 1 = 2 ^ (s2 + 2) * (2 ^ g * (u * θ + 2 ^ (d + 1) * w)) +
        2 ^ (s2 + 2) := by
      calc u ^ (P + 1) + 1 = u ^ P * u + 1 := by rw [pow_succ]
        _ = (2 ^ (s2 + 2 + g) * θ + 1) * u + 1 := by rw [huP]
        _ = 2 ^ (s2 + 2 + g) * θ * u + (u + 1) := by ring
        _ = 2 ^ (s2 + 2 + g) * θ * u + 2 ^ (s2 + 2) * c := by rw [hu]
        _ = 2 ^ (s2 + 2 + g) * θ * u + 2 ^ (s2 + 2) * (2 ^ (g + (d + 1)) * w + 1) := by
            rw [hc, ← hd]
        _ = _ := by ring
    have : 1 ≤ 2 ^ (s2 + 2) := Nat.one_le_two_pow
    omega

theorem OMA.a163511_bern_lo (X : ℕ) : ∀ n : ℕ, X ^ (n + 1) + n * X ^ n ≤ X * (X + 1) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc X ^ (n + 1 + 1) + (n + 1) * X ^ (n + 1)
        ≤ X ^ (n + 1 + 1) + (n + 1) * X ^ (n + 1) + n * X ^ n := Nat.le_add_right _ _
      _ = (X ^ (n + 1) + n * X ^ n) * (X + 1) := by ring
      _ ≤ X * (X + 1) ^ n * (X + 1) := Nat.mul_le_mul_right _ ih
      _ = X * (X + 1) ^ (n + 1) := by ring

theorem OMA.a163511_bern_hi (X : ℕ) : ∀ n : ℕ, n ≤ X →
    X ^ 2 * (X + 1) ^ n ≤ X ^ (n + 2) + n * X ^ (n + 1) + n ^ 2 * X ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have key : n ^ 2 * X ^ n ≤ (n + 1) * X ^ (n + 1) := by
      calc n ^ 2 * X ^ n = n * n * X ^ n := by ring
        _ ≤ (n + 1) * X * X ^ n := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (n + 1) * X ^ (n + 1) := by ring
    calc X ^ 2 * (X + 1) ^ (n + 1) = X ^ 2 * (X + 1) ^ n * (X + 1) := by ring
      _ ≤ (X ^ (n + 2) + n * X ^ (n + 1) + n ^ 2 * X ^ n) * (X + 1) :=
          Nat.mul_le_mul_right _ (ih (by omega))
      _ = X ^ (n + 3) + (n + 1) * X ^ (n + 2) + (n ^ 2 + n) * X ^ (n + 1) + n ^ 2 * X ^ n := by
          ring
      _ ≤ X ^ (n + 3) + (n + 1) * X ^ (n + 2) + (n ^ 2 + n) * X ^ (n + 1) +
            (n + 1) * X ^ (n + 1) := Nat.add_le_add_left key _
      _ = X ^ (n + 1 + 2) + (n + 1) * X ^ (n + 1 + 1) + (n + 1) ^ 2 * X ^ (n + 1) := by ring

theorem OMA.a163511_sq_lt : ∀ n : ℕ, n * n < 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> norm_num
    · have h1 : (n + 1) * (n + 1) ≤ 2 * (n * n) := by nlinarith
      calc (n + 1) * (n + 1) ≤ 2 * (n * n) := h1
        _ < 2 * 2 ^ (n + 1) := by omega
        _ = 2 ^ (n + 1 + 1) := by ring

/-- The two highest one-bits of `(2 ^ s + 1) ^ p` are `s - ⌊log₂ p⌋` places apart when
`s > p ≥ 5`. -/
theorem OMA.a163511_fam5_arith (p s : ℕ) (hp5 : 5 ≤ p) (hs : p + 1 ≤ s) :
    ∃ L R : ℕ, 2 ≤ L ∧ L < p ∧ L ≤ s ∧ R < 2 ^ (s * (p - 1) + L) ∧
      (2 ^ s + 1) ^ p = 2 ^ (s * (p - 1) + L + (s - L)) + 2 ^ (s * (p - 1) + L) + R := by
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (P + 1) := ⟨_, rfl⟩
  have hLlo : 2 ^ L ≤ P + 1 := by rw [hL]; exact Nat.pow_log_le_self 2 (by omega)
  have hLhi : P + 1 < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have : 2 ^ (L + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hLp : L < P + 1 := lt_of_lt_of_le Nat.lt_two_pow_self hLlo
  have hLs : L ≤ s := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ s := ⟨_, rfl⟩
  have hXpos : 0 < X := by rw [hX]; positivity
  have hsq : (P + 1) * (P + 1) < X := by
    have h1 := OMA.a163511_sq_lt (P + 1)
    have h2 : 2 ^ (P + 1 + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    rw [hX]; omega
  have hPX : P + 1 ≤ X := by nlinarith
  obtain ⟨A, hA⟩ : ∃ A, A = X ^ P := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; positivity
  obtain ⟨U, hU⟩ : ∃ U, U = (X + 1) ^ (P + 1) := ⟨_, rfl⟩
  -- lower bound
  have hlo : A * X + (P + 1) * A ≤ U := by
    have h := OMA.a163511_bern_lo X (P + 1)
    rw [← hU] at h
    have h' : X * (A * X + (P + 1) * A) ≤ X * U := by
      calc X * (A * X + (P + 1) * A) = X ^ (P + 1 + 1) + (P + 1) * X ^ (P + 1) := by
            rw [hA]; ring
        _ ≤ X * U := h
    exact Nat.le_of_mul_le_mul_left h' hXpos
  -- upper bound
  have hhi : U < A * X + (P + 2) * A := by
    have h := OMA.a163511_bern_hi X (P + 1) hPX
    rw [← hU] at h
    have h1 : (P + 1) ^ 2 * X ^ (P + 1) < X ^ (P + 1 + 1) := by
      calc (P + 1) ^ 2 * X ^ (P + 1) = (P + 1) * (P + 1) * X ^ (P + 1) := by ring
        _ < X * X ^ (P + 1) := Nat.mul_lt_mul_of_pos_right hsq (by positivity)
        _ = X ^ (P + 1 + 1) := by ring
    have h' : X ^ 2 * U < X ^ 2 * (A * X + (P + 2) * A) := by
      calc X ^ 2 * U ≤ X ^ (P + 1 + 2) + (P + 1) * X ^ (P + 1 + 1) + (P + 1) ^ 2 * X ^ (P + 1) := h
        _ < X ^ (P + 1 + 2) + (P + 1) * X ^ (P + 1 + 1) + X ^ (P + 1 + 1) :=
            Nat.add_lt_add_left h1 _
        _ = X ^ 2 * (A * X + (P + 2) * A) := by rw [hA]; ring
    exact Nat.lt_of_mul_lt_mul_left h'
  -- powers of two
  have e1 : 2 ^ (s * P + L) = 2 ^ L * A := by
    rw [hA, hX, pow_add, ← pow_mul]; ring
  have e2 : 2 ^ (s * P + L + (s - L)) = A * X := by
    have : s * P + L + (s - L) = s * P + s := by omega
    rw [this, hA, hX, pow_add, ← pow_mul]
  have hUeq : (2 ^ s + 1) ^ (P + 1) = U := by rw [hU, hX]
  have hLA : 2 ^ L * A ≤ (P + 1) * A := Nat.mul_le_mul_right _ hLlo
  have hLA2 : (P + 2) * A ≤ 2 * (2 ^ L * A) := by
    have : P + 2 ≤ 2 * 2 ^ L := by rw [pow_succ] at hLhi; omega
    calc (P + 2) * A ≤ 2 * 2 ^ L * A := Nat.mul_le_mul_right _ this
      _ = 2 * (2 ^ L * A) := by ring
  refine ⟨L, U - A * X - 2 ^ L * A, hL2, hLp, hLs, ?_, ?_⟩
  · rw [e1]; omega
  · rw [e1, e2, hUeq]; omega

/-- The solved families: squares (mod 3), cubes (mod 7), powers of two, the bottom
set-bit gap, the block of low one-bits, and the top gap of `(2 ^ s + 1) ^ p`. -/
theorem OMA.solution : OMA.R_oeis_a163511_R2.H2 := by
  intro p u j y hp hu hu0 hcase hEq
  have hN : (2 ^ j * u) ^ p ≠ 0 := pow_ne_zero _ (mul_ne_zero (by positivity) (by omega))
  rw [OMA.a163511_a_eq _ hN] at hEq
  have hinv1 : ∀ r : ℕ, r.Prime → 2 < r → (1 : ℕ).factorization r = 0 := by
    intro r _ _; simp
  by_cases h2 : p = 2
  · subst h2
    have key := OMA.a163511_mod3 y _ (Nat.one_le_iff_ne_zero.2 hN) 2 1 Nat.prime_two one_ne_zero
      hinv1 hEq
    simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, Nat.zero_mod,
      if_true] at key
    rw [Nat.pow_mod] at key
    have hlt := Nat.mod_lt (2 ^ j * u) (by norm_num : 0 < 3)
    interval_cases (2 ^ j * u) % 3 <;> simp at key
  by_cases h3 : p = 3
  · subst h3
    obtain ⟨key, _, _⟩ := OMA.a163511_mod7 y _ (Nat.one_le_iff_ne_zero.2 hN) 2 1 Nat.prime_two
      one_ne_zero hinv1 hEq
    have key' := key (by simp)
    rw [Nat.pow_mod] at key'
    have hlt := Nat.mod_lt (2 ^ j * u) (by norm_num : 0 < 7)
    interval_cases (2 ^ j * u) % 7 <;> simp at key'
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra hlt
    have h4 : p = 4 := by omega
    subst h4
    exact absurd hp (by decide)
  -- strip the trailing zeros
  have hU : 1 ≤ u ^ p := Nat.one_le_pow _ _ hu0
  have hN2 : (2 ^ j * u) ^ p = 2 ^ (j * p) * u ^ p := by rw [mul_pow, ← pow_mul]
  rw [hN2, OMA.a163511_zeros (j * p) 2 1 (u ^ p) hU, one_mul] at hEq
  have ht : (2 ^ (j * p) : ℕ) ≠ 0 := by positivity
  have hinv : ∀ r : ℕ, r.Prime → 2 < r → (2 ^ (j * p)).factorization r = 0 := by
    intro r hr h2r
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow hd)
    omega
  -- the bottom set-bit gap
  have key6 : ∀ s v : ℕ, 1 ≤ s → Odd v → u = 2 ^ s * v + 1 → ¬ p ∣ s - 1 → False := by
    intro s v hs hv hu' hns
    obtain ⟨m, hm1, hm⟩ := OMA.a163511_fam6_arith p s v hp h2 hs hv
    obtain ⟨hq1, hlt⟩ := OMA.a163511_nextP 2 (by norm_num)
    have hpos : 1 ≤ 2 ^ (s - 1) * (2 * m + 1) :=
      Nat.mul_pos (pow_pos (by norm_num) _) (by omega)
    rw [hu', hm, OMA.a163511_V_odd 2 _ _ hpos,
      OMA.a163511_zeros (s - 1) _ _ (2 * m + 1) (by omega)] at hEq
    have hd := OMA.a163511_pow_dvd p y _ (OMA.S_oeis_a163511.nextP 2) hEq
    rw [OMA.a163511_odd_fact _ _ m hq1 (mul_ne_zero ht (pow_ne_zero _ hq1.ne_zero)) hm1,
      Nat.factorization_mul ht (pow_ne_zero _ hq1.ne_zero), Finsupp.add_apply, hinv _ hq1 hlt,
      Nat.factorization_pow, Finsupp.smul_apply, hq1.factorization_self] at hd
    exact hns (by simpa using hd)
  rcases hcase with h | h | h | h | h | h
  · exact h2 h
  · exact h3 h
  · -- `u = 1`
    subst h
    rw [one_pow, OMA.a163511_V_one] at hEq
    have hd := OMA.a163511_pow_dvd p y _ 2 hEq
    rw [OMA.a163511_fact_self _ 2 ht Nat.prime_two, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.prime_two.factorization_self] at hd
    have h1 : p ∣ 1 := (Nat.dvd_add_right (by simp : p ∣ (j * p) • 1)).1 hd
    have := Nat.le_of_dvd one_pos h1
    omega
  · -- a block of `s` low one-bits
    obtain ⟨s, w, hs, hu'⟩ := h
    obtain ⟨g, m, m0, hg1, hgp, hm, hm0, hpow⟩ := OMA.a163511_fam4_arith p s w u hp hp5 hs hu'
    have hmpos : 1 ≤ m := by obtain ⟨c, rfl⟩ := hm; omega
    obtain ⟨q', hq', hlt, _, hV⟩ := OMA.a163511_ones s 2 (2 ^ (j * p)) (2 ^ g * m) m0
      Nat.prime_two (Nat.mul_pos (pow_pos (by norm_num) g) hmpos) hm0
    rw [hpow, hV, OMA.a163511_zeros g q' _ m hmpos] at hEq
    have hlt' := hlt (by omega)
    have ht' : 2 ^ (j * p) * q' ^ g ≠ 0 := mul_ne_zero ht (pow_ne_zero _ hq'.ne_zero)
    have hfac : (2 ^ (j * p) * q' ^ g).factorization q' = g := by
      rw [Nat.factorization_mul ht (pow_ne_zero _ hq'.ne_zero), Finsupp.add_apply,
        hinv _ hq' hlt', Nat.factorization_pow, Finsupp.smul_apply, hq'.factorization_self]
      simp
    rcases OMA.a163511_exit p y q' _ m hq' ht' hm hEq with hd | hd
    · rw [hfac] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · rw [hfac] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  · -- `u = 2 ^ s + 1`
    obtain ⟨s, hs, hu'⟩ := h
    by_cases hps : p ∣ s - 1
    · have hsp : p + 1 ≤ s := by
        have := Nat.le_of_dvd (by omega) hps
        omega
      obtain ⟨L, R, hL2, hLp, hLs, hR, hpow⟩ := OMA.a163511_fam5_arith p s hp5 hsp
      rw [hu', hpow] at hEq
      have hc := OMA.a163511_top p y (s - L) (by omega) _ 2 _ R Nat.prime_two ht hinv hR hEq
      have hsplit : s - 1 = (s - L) + (L - 1) := by omega
      rw [hsplit] at hps
      have hd := (Nat.dvd_add_right hc).1 hps
      have := Nat.le_of_dvd (by omega) hd
      omega
    · exact key6 s 1 (by omega) odd_one (by rw [hu']; ring) hps
  · obtain ⟨s, v, hs, hv, hu', hns⟩ := h
    exact key6 s v hs hv hu' hns
