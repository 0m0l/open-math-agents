import OMAStatements.S_mse_2931716

/-!
# Finite witness table for 1 <= i <= 12 in mse-2931716

For every i with 1 <= i <= 12, an explicit exponent r in {1, 2, 3} makes
p + q prime where sum_{n=1}^i 1 / n^r = p / q in lowest terms:
  i=1: r=1 (2), i=2: r=1 (5), i=3: r=1 (17), i=4: r=1 (37), i=5: r=1 (197),
  i=6: r=2 (8969), i=7: r=1 (503), i=8: r=3 (144564473), i=9: r=1 (9649),
  i=10: r=1 (9901), i=11: r=1 (111431), i=12: r=2 (394184789).

At i = 13 the smallest exponent is r = 34 (producing a 189-digit prime).
We prove 1 <= i <= 12 inline (using Pratt/Lucas certificates for the larger primes)
and split the remainder at i = 100 into H1 (13 <= i <= 100) and H2 (100 < i).
-/

namespace OMA.R_mse_2931716_R1

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma powModFuel_cast (fuel a e m : ℕ) (hfuel : e < 2 ^ fuel) :
    ((powModFuel fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero => simp at hfuel; subst hfuel; simp [powModFuel]
  | succ fuel ih =>
    rw [powModFuel]
    split_ifs with he0 hev
    · subst he0; simp
    · have hih := ih (e / 2) (by rw [pow_succ'] at hfuel; omega)
      rw [ZMod.natCast_mod, Nat.cast_mul, hih, ← pow_add, ← two_mul,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)]
    · have hih := ih (e / 2) (by rw [pow_succ'] at hfuel; omega)
      have hodd : 2 * (e / 2) + 1 = e := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hih,
        ← pow_add, ← two_mul, ← pow_succ, hodd]

private def powMod (a e m : ℕ) : ℕ := powModFuel 32 a e m

private lemma powMod_cast {a e m : ℕ} (he : e < 2 ^ 32) :
    ((powMod a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e :=
  powModFuel_cast 32 a e m he

private lemma zmod_pow_eq_one {p a e : ℕ} (he : e < 2 ^ 32) (h : powMod a e p = 1) :
    (a : ZMod p) ^ e = 1 := by
  rw [← powMod_cast he, h]; simp

private lemma zmod_pow_ne_one {p a e : ℕ} (hp : 1 < p) (he : e < 2 ^ 32)
    (h : powMod a e p ≠ 1) (hlt : powMod a e p < p) :
    (a : ZMod p) ^ e ≠ 1 := by
  intro heq
  rw [← powMod_cast he] at heq
  have : NeZero p := ⟨by omega⟩
  have h1 : (powMod a e p : ℕ) % p = (1 : ℕ) % p := by
    rw [← ZMod.val_natCast, ← ZMod.val_natCast]
    simpa using congrArg ZMod.val heq
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at h1
  exact h h1

private lemma dvd_list_prod_of_prime {q : ℕ} (hq : q.Prime) : ∀ {fs : List ℕ}, q ∣ fs.prod → ∃ r ∈ fs, q ∣ r
  | [], hdvd => by simp at hdvd; exact absurd hdvd hq.ne_one
  | x :: xs, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨x, List.mem_cons_self, h1⟩
    · obtain ⟨r, hr, hd⟩ := dvd_list_prod_of_prime hq h2
      exact ⟨r, List.mem_cons_of_mem _ hr, hd⟩

private lemma lucas_cert (p a : ℕ) (hp : 1 < p) (hlt : p - 1 < 2 ^ 32) (fs : List ℕ)
    (hprod : p - 1 = fs.prod)
    (hpr : ∀ q ∈ fs, q.Prime)
    (h1 : powMod a (p - 1) p = 1)
    (h2 : ∀ q ∈ fs, powMod a ((p - 1) / q) p ≠ 1 ∧ powMod a ((p - 1) / q) p < p) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) (zmod_pow_eq_one hlt h1) ?_
  intro q hq hdvd
  rw [hprod] at hdvd
  obtain ⟨r, hr, hqr⟩ := dvd_list_prod_of_prime hq hdvd
  have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hpr r hr)).mp hqr
  subst hreq
  have hdiv : (p - 1) / q < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
  exact zmod_pow_ne_one hp hdiv (h2 q hr).1 (h2 q hr).2

private lemma prime_111431 : Nat.Prime 111431 := by
  refine lucas_cert 111431 13 (by decide) (by decide) [2, 5, 11, 1013] (by decide) ?_ (by decide) (by decide)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_695021 : Nat.Prime 695021 := by
  refine lucas_cert 695021 2 (by decide) (by decide) [2, 2, 5, 19, 31, 59] (by decide) ?_ (by decide) (by decide)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_1390043 : Nat.Prime 1390043 := by
  refine lucas_cert 1390043 2 (by decide) (by decide) [2, 695021] (by decide) ?_ (by decide) (by decide)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime_695021

private lemma prime_144564473 : Nat.Prime 144564473 := by
  refine lucas_cert 144564473 3 (by decide) (by decide) [2, 2, 2, 13, 1390043] (by decide) ?_ (by decide) (by decide)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1390043

private lemma prime_27283 : Nat.Prime 27283 := by
  refine lucas_cert 27283 5 (by decide) (by decide) [2, 3, 4547] (by decide) ?_ (by decide) (by decide)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

private lemma prime_98546197 : Nat.Prime 98546197 := by
  refine lucas_cert 98546197 5 (by decide) (by decide) [2, 2, 3, 7, 43, 27283] (by decide) ?_ (by decide) (by decide)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_27283

private lemma prime_394184789 : Nat.Prime 394184789 := by
  refine lucas_cert 394184789 2 (by decide) (by decide) [2, 2, 98546197] (by decide) ?_ (by decide) (by decide)
  intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_98546197

private lemma sum_val (i r a b : ℕ) (hb : b ≠ 0) (hcop : Nat.Coprime a b)
    (hsum : (∑ n ∈ Finset.Icc 1 i, 1 / (n : ℚ) ^ r) = (a : ℚ) / (b : ℚ))
    (hp : (a + b).Prime) :
    let s : ℚ := ∑ n ∈ Finset.Icc 1 i, 1 / (n : ℚ) ^ r
    (s.num.natAbs + s.den).Prime := by
  dsimp only
  let q : ℚ := ⟨(a : ℤ), b, hb, by simpa using hcop⟩
  have hq : (a : ℚ) / (b : ℚ) = q := by
    have h1 := Rat.num_div_den q
    simpa [q] using h1
  rw [hsum, hq]
  simpa [q] using hp

/-- Finite range: 13 <= i <= 100. -/
def H1 : Prop :=
  ∀ i : ℕ, 13 ≤ i → i ≤ 100 → ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 i, 1 / (n : ℚ) ^ r
    (s.num.natAbs + s.den).Prime

/-- Asymptotic tail: 100 < i. -/
def H2 : Prop :=
  ∀ i : ℕ, 100 < i → ∃ r : ℕ, 1 ≤ r ∧
    let s : ℚ := ∑ n ∈ Finset.Icc 1 i, 1 / (n : ℚ) ^ r
    (s.num.natAbs + s.den).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_2931716.main := by
  intro h1 h2 i hi
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ (13 ≤ i ∧ i ≤ 100) ∨ 100 < i)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hlo, hhi⟩ | hbig
  · exact ⟨1, le_rfl, sum_val 1 1 1 1 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num)⟩
  · exact ⟨1, le_rfl, sum_val 2 1 3 2 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num)⟩
  · exact ⟨1, le_rfl, sum_val 3 1 11 6 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num)⟩
  · exact ⟨1, le_rfl, sum_val 4 1 25 12 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num)⟩
  · exact ⟨1, le_rfl, sum_val 5 1 137 60 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num)⟩
  · exact ⟨2, by decide, sum_val 6 2 5369 3600 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num)⟩
  · exact ⟨1, le_rfl, sum_val 7 1 363 140 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num)⟩
  · exact ⟨3, by decide, sum_val 8 3 78708473 65856000 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) prime_144564473⟩
  · exact ⟨1, le_rfl, sum_val 9 1 7129 2520 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num)⟩
  · exact ⟨1, le_rfl, sum_val 10 1 7381 2520 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) (by norm_num)⟩
  · exact ⟨1, le_rfl, sum_val 11 1 83711 27720 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) prime_111431⟩
  · exact ⟨2, by decide, sum_val 12 2 240505109 153679680 (by decide) (by decide) (by norm_num [Finset.sum_Icc_succ_top]) prime_394184789⟩
  · exact h1 i hlo hhi
  · exact h2 i hbig

end OMA.R_mse_2931716_R1
