import OMAStatements.S_oeis_a387959

-- Credit: @billylubanski
-- A387959: an exact arithmetic criterion without prime indices or an extremum.
-- Only odd composites, twice a prime, multiples of eight, and an exceptional
-- family need testing. The converse is proved below as well.
namespace OMA.R_oeis_a387959_R2

open OMA.S_oeis_a387959

/-- Odd composite moduli need a collision among primes strictly below the modulus. -/
def H1 : Prop := ∀ d : ℕ, 26 ≤ d → Odd d → ¬ d.Prime →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < d ∧ (p - 1)^2 ≡ (q - 1)^2 [MOD d]

/-- At twice a prime the collision is equivalent to a restricted binary Goldbach statement.
The forward use of this idea also appears in oeis-a387959.R1.H2.R1. -/
def H2 : Prop := ∀ r : ℕ, 13 ≤ r → r.Prime →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2

/-- The remaining even cases. A collision involving 2 at an odd composite d is
possible only when d divides s(s-2) for some prime s below d. -/
def H3 : Prop := ∀ m : ℕ, 26 ≤ m →
  (8 ∣ m ∨ ∃ d s : ℕ, m = 2 * d ∧ Odd d ∧ ¬ d.Prime ∧ s.Prime ∧ s < d ∧ d ∣ s * (s - 2)) →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < m ∧ (p - 1)^2 ≡ (q - 1)^2 [MOD m]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f8d242a61fd/reductions/oeis-a387959.R1.lean (via LTS Wiki)
lemma inf_primes : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

lemma prime_prime (i : ℕ) : (prime i).Prime := Nat.nth_mem_of_infinite inf_primes _

lemma prime_lt {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : prime i < prime j :=
  Nat.nth_strictMono inf_primes (by omega)

/-- The upper bound: `prime (n + 1)` separates the squares. -/
lemma injOn_top (n : ℕ) (hn : 1 ≤ n) :
    Set.InjOn (fun i => (prime i - 1) ^ 2 % prime (n + 1)) (Set.Icc 1 n) := by
  intro i hi j hj hij
  simp only [Set.mem_Icc] at hi hj
  simp only at hij
  set q := prime (n + 1) with hqdef
  have hq := prime_prime (n + 1)
  have hq3 : 3 ≤ q := by
    have h2 : prime 2 = 3 := by
      show Nat.nth Nat.Prime 1 = 3
      exact Nat.nth_prime_one_eq_three
    rw [hqdef, ← h2]
    rcases (show n + 1 = 2 ∨ 2 < n + 1 by omega) with h | h
    · rw [h]
    · exact (prime_lt (by norm_num) h).le
  set p := prime i with hpdef
  set p' := prime j with hp'def
  have hp := prime_prime i
  have hp' := prime_prime j
  have hpq : p < q := prime_lt hi.1 (by omega)
  have hp'q : p' < q := prime_lt hj.1 (by omega)
  have h2p := hp.two_le
  have h2p' := hp'.two_le
  have hmod : (p - 1) ^ 2 ≡ (p' - 1) ^ 2 [MOD q] := hij
  have hdvd := (Nat.modEq_iff_dvd.1 hmod)
  push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ p')] at hdvd
  have hfac : ((p' : ℤ) - 1) ^ 2 - ((p : ℤ) - 1) ^ 2 = ((p' : ℤ) - p) * ((p' : ℤ) + p - 2) := by ring
  rw [hfac] at hdvd
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hdvd with h | h
  · obtain ⟨k, hk⟩ := h
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk' | hk' | hk'
      · nlinarith
      · exact hk'
      · nlinarith
    rw [hk0, mul_zero, sub_eq_zero] at hk
    have hpp : p = p' := by exact_mod_cast hk.symm
    have := Nat.nth_injective inf_primes hpp
    omega
  · exfalso
    obtain ⟨k, hk⟩ := h
    have hk1 : k = 1 := by
      rcases lt_trichotomy k 1 with hk' | hk' | hk'
      · have : k ≤ 0 := by omega
        nlinarith
      · exact hk'
      · have : 2 ≤ k := by omega
        nlinarith
    rw [hk1, mul_one] at hk
    have hsum : p' + p = q + 2 := by omega
    rcases hq.eq_two_or_odd with hq2 | hq2
    · omega
    rcases hp.eq_two_or_odd with h1 | h1 <;> rcases hp'.eq_two_or_odd with h2 | h2 <;> omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f8d242a61fd/reductions/oeis-a387959.R1.H2.R1.lean (via LTS Wiki)
private lemma index_below {p n : ℕ} (hp : p.Prime) (hlt : p < prime (n + 1)) :
    ∃ i ∈ Set.Icc 1 n, prime i = p := by
  have he := Nat.nth_count hp
  have h : Nat.nth Nat.Prime (Nat.count Nat.Prime p) < Nat.nth Nat.Prime n := by
    simpa [prime, he] using hlt
  have hi := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp h
  exact ⟨Nat.count Nat.Prime p + 1, ⟨by omega, by omega⟩, by simpa [prime] using he⟩


private lemma four_zero {p : ℕ} (hp : Odd p) : (p - 1)^2 ≡ 0 [MOD 4] := by
  obtain ⟨k, rfl⟩ := hp
  rw [Nat.add_sub_cancel, mul_pow]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2^2) (k^2))

private lemma lift_pair {d p q : ℕ} (hd : Odd d) (hp : Odd p) (hq : Odd q)
    (h : (p - 1)^2 ≡ (q - 1)^2 [MOD d]) : (p - 1)^2 ≡ (q - 1)^2 [MOD 4 * d] := by
  have hc : Nat.Coprime 4 d := hd.coprime_two_left.pow_left 2
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨(four_zero hp).trans (four_zero hq).symm, h⟩

private lemma odd_pair {d p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (h : (p - 1)^2 ≡ (q - 1)^2 [MOD 2 * d]) : Odd p ∧ Odd q := by
  have ho := hq.odd_of_ne_two (by have := hp.two_le; omega)
  refine ⟨hp.odd_of_ne_two ?_, ho⟩
  intro h2
  subst p
  have hf := (h.of_dvd (dvd_mul_right 2 d)).trans
    ((four_zero ho).of_dvd (by decide : 2 ∣ 4))
  exact absurd hf (by decide)

/-- An odd-prime pair lifts directly. A pair starting at 2 is precisely the
obstruction allowed for in H3, since (q - 1)^2 - 1 = q(q - 2). -/
private lemma pair_twice (h1 : H1) (h2 : H2) (h3 : H3) {d : ℕ} (hd : Odd d) (hmin : 3 ≤ d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * d ∧ (p - 1)^2 ≡ (q - 1)^2 [MOD 2 * d] := by
  have hd2 := Nat.odd_iff.mp hd
  by_cases hs : d < 13
  · have : d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, 5, by decide⟩
    · exact ⟨5, 7, by decide⟩
    · exact ⟨5, 11, by decide⟩
    · exact ⟨7, 13, by decide⟩
    · exact ⟨11, 13, by decide⟩
  by_cases hr : d.Prime
  · obtain ⟨p, q, hp, hq, hpq, hq2, hsum⟩ := h2 d (by omega) hr
    refine ⟨p, q, hp, hq, hpq, hq2, Nat.modEq_iff_dvd.mpr ?_⟩
    have := hp.two_le
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)]
    refine ⟨(q : ℤ) - p, ?_⟩
    have he : (2 : ℤ) * d = q + (p : ℤ) - 2 := by omega
    rw [he]
    ring
  by_cases hl : d < 26
  · have : d = 15 ∨ d = 21 ∨ d = 25 := by
      have h : d ≠ 13 ∧ d ≠ 17 ∧ d ≠ 19 ∧ d ≠ 23 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst d <;> exact hr (by decide)
      omega
    rcases this with rfl | rfl | rfl
    · exact ⟨5, 17, by decide⟩
    · exact ⟨5, 11, by decide⟩
    · exact ⟨23, 29, by decide⟩
  obtain ⟨p, q, hp, hq, hpq, hqd, hmod⟩ := h1 d (by omega) hd hr
  rcases hp.eq_two_or_odd with rfl | ho
  · apply h3 (2*d) (by omega)
    refine Or.inr ⟨d, q, rfl, hd, hr, hq, hqd, ?_⟩
    have hh := Nat.modEq_iff_dvd.mp hmod
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hh
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q)]
    convert hh using 1
    norm_num
    ring
  · have hoq := hq.odd_of_ne_two (by have := hp.two_le; omega)
    exact ⟨p, q, hp, hq, hpq, by omega, (lift_pair hd (Nat.odd_iff.mpr ho) hoq hmod).of_dvd
      (mul_dvd_mul_right (by decide : 2 ∣ 4) d)⟩

private lemma large_pair (h1 : H1) (h2 : H2) (h3 : H3) {m : ℕ} (hm : 26 ≤ m) (hc : ¬m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < m ∧ (p - 1)^2 ≡ (q - 1)^2 [MOD m] := by
  by_cases ho : Odd m
  · exact h1 m hm ho hc
  by_cases he : 8 ∣ m
  · exact h3 m hm (Or.inl he)
  obtain ⟨d, hd, hmd⟩ : ∃ d, Odd d ∧ (m = 2*d ∨ m = 4*d) := by
    simp only [Nat.odd_iff] at ho ⊢
    by_cases hf : 4 ∣ m
    · exact ⟨m/4, by omega, Or.inr (by omega)⟩
    · exact ⟨m/2, by omega, Or.inl (by omega)⟩
  obtain ⟨p, q, hp, hq, hpq, hqd, hmod⟩ := pair_twice h1 h2 h3 hd (by omega)
  refine ⟨p, q, hp, hq, hpq, by omega, ?_⟩
  rcases hmd with rfl | rfl
  · exact hmod
  · obtain ⟨hop, hoq⟩ := odd_pair hp hq hpq hmod
    exact lift_pair hd hop hoq (hmod.of_dvd (dvd_mul_left _ _))

/-- The exceptions n = 4 and n = 9 let us use a prime just beyond m
when m is 9 or 25. -/
private lemma next_bound {n m q k : ℕ} (hm : m < prime (n+1))
    (hcount : Nat.count Nat.Prime m.succ = k) (hnext : Nat.count Nat.Prime q.succ = k+1)
    (hne : n ≠ k) : q < prime (n+1) := by
  simp only [prime, Nat.add_sub_cancel] at hm ⊢
  have ha := (Nat.count_le_iff_le_nth inf_primes).mpr (Nat.succ_le_of_lt hm)
  apply Nat.succ_le_iff.mp
  apply (Nat.count_le_iff_le_nth inf_primes).mp
  omega

private lemma pair_below (h1 : H1) (h2 : H2) (h3 : H3) {n m : ℕ} (hn : 1 ≤ n)
    (hx : n ∉ ({1, 2, 4, 9} : Finset ℕ)) (hm : m < prime (n+1)) (hm0 : 0 < m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < prime (n+1) ∧ (p - 1)^2 ≡ (q - 1)^2 [MOD m] := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have h5 : 5 < prime (n+1) := by
    simp only [prime, Nat.add_sub_cancel]
    apply Nat.succ_le_iff.mp
    apply (Nat.count_le_iff_le_nth inf_primes).mp
    change Nat.count Nat.Prime 6 ≤ n
    have : Nat.count Nat.Prime 6 = 3 := by decide
    omega
  by_cases h2m : m = 2
  · subst m
    exact ⟨3, 5, by decide, by decide, by decide, h5, by decide⟩
  by_cases hp : m.Prime
  · have := hp.two_le
    refine ⟨2, m, by decide, hp, by omega, hm, Nat.modEq_iff_dvd.mpr ?_⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    exact ⟨(m : ℤ) - 2, by ring⟩
  by_cases h26 : 26 ≤ m
  · obtain ⟨p, q, hp', hq, hpq, hqm, he⟩ := large_pair h1 h2 h3 h26 hp
    exact ⟨p, q, hp', hq, hpq, hqm.trans hm, he⟩
  by_cases h9 : m = 9
  · subst m
    have ht : 11 < prime (n+1) := next_bound (k:=4) hm (by decide) (by decide) hx.2.2.1
    exact ⟨2, 11, by decide, by decide, by decide, ht, by decide⟩
  by_cases h25 : m = 25
  · subst m
    have ht : 29 < prime (n+1) := next_bound (k:=9) hm (by decide) (by decide) hx.2.2.2
    exact ⟨23, 29, by decide, by decide, by decide, ht, by decide⟩
  have hlt : m < 26 := by omega
  interval_cases m <;> first
    | exact absurd (by decide) hp
    | exact (h2m rfl).elim
    | exact (h9 rfl).elim
    | exact (h25 rfl).elim
    | exact ⟨3, 5, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨3, 7, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨5, 7, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨5, 11, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨2, 5, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨7, 13, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨11, 13, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨3, 11, by decide, by decide, by decide, by omega, by decide⟩

/-- The original conjecture supplies collisions by taking n to be the number
of primes strictly below m. The few residual cases at n = 9 are explicit. -/
private lemma from_target (ht : type_of% @OMA.S_oeis_a387959.main) {m : ℕ}
    (hm : 26 ≤ m) (hc : ¬m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < m ∧ (p - 1)^2 ≡ (q - 1)^2 [MOD m] := by
  by_cases hs : m < 30
  · interval_cases m
    · exact ⟨11, 17, by decide⟩
    · exact ⟨7, 13, by decide⟩
    · exact ⟨5, 11, by decide⟩
    · exact absurd (by decide) hc
  let n := Nat.count Nat.Prime m
  have hn : 10 ≤ n := by
    have h : Nat.count Nat.Prime 30 = 10 := by decide
    rw [← h]
    exact Nat.count_monotone Nat.Prime (by omega)
  have hx : n ∉ ({1, 2, 4, 9} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hl : m < prime (n+1) := by
    have hle : m ≤ prime (n+1) := by
      simp only [prime, Nat.add_sub_cancel]
      exact (Nat.count_le_iff_le_nth inf_primes).mp le_rfl
    exact lt_of_le_of_ne hle (fun e => hc (e.symm ▸ prime_prime (n+1)))
  have hlt : ∀ i ∈ Set.Icc 1 n, prime i < m := by
    intro i hi
    simp only [Set.mem_Icc] at hi
    apply (Nat.lt_nth_iff_count_lt inf_primes).mp
    change i - 1 < n
    omega
  by_contra! h
  have hi : Set.InjOn (fun i => (prime i - 1)^2 % m) (Set.Icc 1 n) := by
    intro i hi j hj he
    simp only at he
    rcases lt_trichotomy (prime i) (prime j) with hij | hij | hij
    · exact (h _ _ (prime_prime i) (prime_prime j) hij (hlt j hj) he).elim
    · have := Nat.nth_injective inf_primes hij
      simp only [Set.mem_Icc] at hi hj
      omega
    · exact (h _ _ (prime_prime j) (prime_prime i) hij (hlt i hi) he.symm).elim
  have ha : a n ≤ m := Nat.sInf_le ⟨by omega, hi⟩
  rw [ht n (by omega) hx] at ha
  omega

/-- No extra number-theoretic hypothesis is introduced: each of the three
conditions follows from A387959. For 2r, the difference of two odd primes
is even and less than 2r, so the odd prime r must divide the shifted sum. -/
lemma necessary (ht : type_of% @OMA.S_oeis_a387959.main) : H1 ∧ H2 ∧ H3 := by
  refine ⟨fun _ hm _ hc => from_target ht hm hc, ?_, ?_⟩
  · intro r hr hrp
    have hc := Nat.not_prime_of_dvd_of_lt (dvd_mul_right 2 r) le_rfl (by omega)
    obtain ⟨p, q, hp, hq, hpq, hqr, hmod⟩ := from_target ht (by omega) hc
    refine ⟨p, q, hp, hq, hpq, hqr, ?_⟩
    obtain ⟨hop, hoq⟩ := odd_pair hp hq hpq hmod
    have hor := hrp.odd_of_ne_two (by omega)
    simp only [Nat.odd_iff] at hop hoq hor
    have hp2 := hp.two_le
    have hd := Nat.modEq_iff_dvd.mp (hmod.of_dvd (dvd_mul_left r 2))
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)] at hd
    have he : ((q : ℤ) - 1)^2 - ((p : ℤ) - 1)^2 = (q - (p : ℤ)) * (q + (p : ℤ) - 2) := by ring
    rw [he] at hd
    rcases (Nat.prime_iff_prime_int.mp hrp).dvd_or_dvd hd with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : k = 1 := by
        by_contra hn
        rcases (show k ≤ 0 ∨ 2 ≤ k by omega) with h | h <;> nlinarith
      rw [hk1, mul_one] at hk
      omega
    · have hkb : 1 ≤ k ∧ k ≤ 3 := by
        constructor
        · by_contra! h
          have : k ≤ 0 := by omega
          nlinarith
        · by_contra! h
          have : 4 ≤ k := by omega
          nlinarith
      obtain ⟨hklo, hkhi⟩ := hkb
      interval_cases k <;> norm_num at hk <;> omega
  · intro m hm he
    apply from_target ht hm
    apply Nat.not_prime_of_dvd_of_lt (m:=2) _ le_rfl (by omega)
    rcases he with hd | ⟨d, s, rfl, _⟩
    · exact dvd_trans (by decide : 2 ∣ 8) hd
    · exact dvd_mul_right _ _

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387959.main := by
  intro h1 h2 h3 n hn hx
  let S := {m : ℕ | 0 < m ∧ Set.InjOn (fun i => (prime i - 1)^2 % m) (Set.Icc 1 n)}
  have hqS : prime (n+1) ∈ S := ⟨(prime_prime _).pos, injOn_top n hn⟩
  have hlo : ∀ m ∈ S, prime (n+1) ≤ m := by
    rintro m ⟨hm0, hinj⟩
    by_contra! hm
    obtain ⟨p, q, hp, hq, hpq, hqt, he⟩ := pair_below h1 h2 h3 hn hx hm hm0
    obtain ⟨i, hi, hip⟩ := index_below hp (hpq.trans hqt)
    obtain ⟨j, hj, hjq⟩ := index_below hq hqt
    have hij := hinj hi hj (by simpa only [hip, hjq] using
      (show (p-1)^2 % m = (q-1)^2 % m from he))
    subst j
    omega
  exact le_antisymm (Nat.sInf_le hqS) (le_csInf ⟨_, hqS⟩ hlo)

end OMA.R_oeis_a387959_R2
