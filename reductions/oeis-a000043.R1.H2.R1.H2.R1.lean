import OMAReductions.R_oeis_a000043_R1_H2_R1

/-!
# Structural reduction and small-exponent elimination for `oeis-a000043.R1.H2.R1.H2`

Reduces `OMA.R_oeis_a000043_R1_H2_R1.H2` (`p` prime and `(p - 1) ^ (2^p - 2) ≡ 1 [MOD 2^p - 1]`
implies `2^p - 1` prime or `p` a Fermat prime) to three strictly stronger regimes:

1. **Small-exponent elimination (`p < 101`)**:
   * `p ∈ {2, 3, 5, 7, 13, 17, 19, 31, 61, 89}` give Mersenne primes `2^p - 1`, certified by
     Lucas primality (`checked_lucas_fast`).
   * `p ∈ {11, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97}` fail the congruence
     `(p - 1) ^ (2^p - 2) ≡ 1 [MOD 2^p - 1]`, certified via `modPow`.
2. **Odd-part congruence reduction (`odd_part_cong`, `not_fermat_odd_part`)**:
   Since `p ∣ 2^p - 2` and `2^p ≡ 1 [MOD 2^p - 1]`, writing `p - 1 = 2^a * u` (`Odd u`)
   reduces `(p - 1)^(2^p - 2) ≡ 1 [MOD 2^p - 1]` to `u^(2^p - 2) ≡ 1 [MOD 2^p - 1]`, and
   non-Fermat primality forces `3 ≤ u`.
3. **Mersenne factor & Wieferich constraints (`mersenne_factor_props`, `wieferich_of_sq_dvd`)**:
   Every prime divisor `q ∣ 2^p - 1` satisfies `2 * p ∣ q - 1` and `q % 8 = 1 ∨ q % 8 = 7`.
   Splitting by `p % 4` and `Squarefree (2^p - 1)` yields:
   * `H1`: `p % 4 = 3`, `Squarefree (2^p - 1)`, `((p - 1)/2)^(2^p - 2) ≡ 1 [MOD 2^p - 1]`.
   * `H2`: `p % 4 = 1`, `Squarefree (2^p - 1)`, `u^(2^p - 2) ≡ 1 [MOD 2^p - 1]` (`3 ≤ u`).
   * `H3`: `¬ Squarefree (2^p - 1)` forces a prime `q` with `q^2 ∣ 2^p - 1` and
     `2^(q - 1) ≡ 1 [MOD q^2]` (a Wieferich prime).
-/

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1

private def modPow (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := modPow (b * b % m) (e / 2) m
    if e % 2 = 0 then half else b * half % m

private lemma modPow_eq : ∀ (e b m : ℕ), modPow b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro b m
    cases e with
    | zero => simp [modPow]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
      have hrec := ih ((k + 1) / 2) hlt (b * b % m) m
      unfold modPow
      rw [if_neg (Nat.succ_ne_zero k)]
      dsimp only
      rw [hrec, ← Nat.pow_mod (b * b) ((k + 1) / 2) m, ← pow_two, ← pow_mul]
      split_ifs with heven
      · have hmul : 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [hmul]
      · have hmul : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
        rw [Nat.mul_mod_mod, ← pow_succ', hmul]

private lemma prime_mem_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with left | right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a (by simp))).mp left))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => pr q (by simp [hq])) right))

private lemma zmod_pow_eq_one_iff {n g e : ℕ} (hn : 1 < n) :
    ((g : ZMod n) ^ e = 1) ↔ modPow g e n = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [modPow_eq, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  change g ^ e % n = 1 % n ↔ g ^ e % n = 1
  rw [Nat.mod_eq_of_lt hn]

private lemma checked_lucas_fast (n g : ℕ) (L : List ℕ) (hn : 1 < n)
    (fact : n - 1 = L.prod) (pr : ∀ q ∈ L, Nat.Prime q)
    (one : modPow g (n - 1) n = 1)
    (rest : ∀ q ∈ L, modPow g ((n - 1) / q) n ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n) ((zmod_pow_eq_one_iff hn).mpr one)
  intro q hq dv
  have hmem := prime_mem_product hq L pr (fact ▸ dv)
  exact (mt (zmod_pow_eq_one_iff hn).mp) (rest q hmem)

private lemma cert2 : Nat.Prime 2 := by norm_num1
private lemma cert3 : Nat.Prime 3 := by norm_num1
private lemma cert5 : Nat.Prime 5 := by norm_num1
private lemma cert7 : Nat.Prime 7 := by norm_num1
private lemma cert11 : Nat.Prime 11 := by norm_num1
private lemma cert13 : Nat.Prime 13 := by norm_num1
private lemma cert17 : Nat.Prime 17 := by norm_num1
private lemma cert19 : Nat.Prime 19 := by norm_num1
private lemma cert23 : Nat.Prime 23 := by norm_num1
private lemma cert31 : Nat.Prime 31 := by norm_num1
private lemma cert41 : Nat.Prime 41 := by norm_num1
private lemma cert61 : Nat.Prime 61 := by norm_num1
private lemma cert89 : Nat.Prime 89 := by norm_num1
private lemma cert127 : Nat.Prime 127 := by norm_num1
private lemma cert151 : Nat.Prime 151 := by norm_num1
private lemma cert257 : Nat.Prime 257 := by norm_num1
private lemma cert331 : Nat.Prime 331 := by norm_num1
private lemma cert353 : Nat.Prime 353 := by norm_num1
private lemma cert397 : Nat.Prime 397 := by norm_num1
private lemma cert683 : Nat.Prime 683 := by norm_num1
private lemma cert1321 : Nat.Prime 1321 := by norm_num1
private lemma cert1913 : Nat.Prime 1913 := by norm_num1
private lemma cert2113 : Nat.Prime 2113 := by norm_num1
private lemma cert8707 : Nat.Prime 8707 := by norm_num1

private lemma cert2931542417 : Nat.Prime 2931542417 := by
  apply checked_lucas_fast 2931542417 3 [2, 2, 2, 2, 11, 1913, 8707] (by norm_num)
  · decide +kernel
  · simp [cert2, cert11, cert1913, cert8707]
  · decide +kernel
  · decide +kernel

private lemma mersenne_prime_13 : Nat.Prime (2 ^ 13 - 1) := by
  rw [show 2 ^ 13 - 1 = 8191 by norm_num]
  apply checked_lucas_fast 8191 17 [2, 3, 3, 5, 7, 13] (by norm_num)
  · decide +kernel
  · simp [cert2, cert3, cert5, cert7, cert13]
  · decide +kernel
  · decide +kernel

private lemma mersenne_prime_17 : Nat.Prime (2 ^ 17 - 1) := by
  rw [show 2 ^ 17 - 1 = 131071 by norm_num]
  apply checked_lucas_fast 131071 3 [2, 3, 5, 17, 257] (by norm_num)
  · decide +kernel
  · simp [cert2, cert3, cert5, cert17, cert257]
  · decide +kernel
  · decide +kernel

private lemma mersenne_prime_19 : Nat.Prime (2 ^ 19 - 1) := by
  rw [show 2 ^ 19 - 1 = 524287 by norm_num]
  apply checked_lucas_fast 524287 3 [2, 3, 3, 3, 7, 19, 73] (by norm_num)
  · decide +kernel
  · simp [cert2, cert3, cert7, cert19, show Nat.Prime 73 by norm_num1]
  · decide +kernel
  · decide +kernel

private lemma mersenne_prime_31 : Nat.Prime (2 ^ 31 - 1) := by
  rw [show 2 ^ 31 - 1 = 2147483647 by norm_num]
  apply checked_lucas_fast 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331] (by norm_num)
  · decide +kernel
  · simp [cert2, cert3, cert7, cert11, cert31, cert151, cert331]
  · decide +kernel
  · decide +kernel

private lemma mersenne_prime_61 : Nat.Prime (2 ^ 61 - 1) := by
  rw [show 2 ^ 61 - 1 = 2305843009213693951 by norm_num]
  apply checked_lucas_fast 2305843009213693951 37 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by norm_num)
  · decide +kernel
  · simp [cert2, cert3, cert5, cert7, cert11, cert13, cert31, cert41, cert61, cert151, cert331, cert1321]
  · decide +kernel
  · decide +kernel

private lemma mersenne_prime_89 : Nat.Prime (2 ^ 89 - 1) := by
  rw [show 2 ^ 89 - 1 = 618970019642690137449562111 by norm_num]
  apply checked_lucas_fast 618970019642690137449562111 3
    [2, 3, 5, 17, 23, 89, 353, 397, 683, 2113, 2931542417] (by norm_num)
  · decide +kernel
  · simp [cert2, cert3, cert5, cert17, cert23, cert89, cert353, cert397, cert683, cert2113, cert2931542417]
  · decide +kernel
  · decide +kernel

private lemma composite_refuted_lt101 :
    ([11, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97] : List ℕ).all
      (fun p => modPow (p - 1) (2 ^ p - 2) (2 ^ p - 1) != 1) = true := by
  decide +kernel

private lemma primes_lt101_cover :
    ∀ p ∈ List.range 101, Nat.Prime p →
      p ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89] : List ℕ) ∨
      p ∈ ([11, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97] : List ℕ) := by
  decide +kernel

private lemma small_primes_ok {p : ℕ} (hp : p.Prime) (hlt : p < 101)
    (hcong : (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1]) :
    (2 ^ p - 1).Prime := by
  rcases primes_lt101_cover p (List.mem_range.mpr hlt) hp with hm | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert3
    · exact cert7
    · exact cert31
    · exact cert127
    · exact mersenne_prime_13
    · exact mersenne_prime_17
    · exact mersenne_prime_19
    · exact mersenne_prime_31
    · exact mersenne_prime_61
    · exact mersenne_prime_89
  · exfalso
    have hneq := List.all_eq_true.mp composite_refuted_lt101 p hc
    simp only [bne_iff_ne, ne_eq] at hneq
    apply hneq
    rw [modPow_eq]
    have hm1 : 1 < 2 ^ p - 1 := by
      have hp2 : 2 ≤ p := hp.two_le
      have h4 : 4 ≤ 2 ^ p := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp2
      omega
    change (p - 1) ^ (2 ^ p - 2) % (2 ^ p - 1) = 1 % (2 ^ p - 1) at hcong
    change (p - 1) ^ (2 ^ p - 2) % (2 ^ p - 1) = 1
    have h1m : 1 % (2 ^ p - 1) = 1 := Nat.mod_eq_of_lt hm1
    exact hcong.trans h1m

private lemma not_fermat_odd_part {p a u : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hnf : ¬ ∃ m : ℕ, p = 2 ^ (2 ^ m) + 1) (hu : Odd u) (hfac : p - 1 = 2 ^ a * u) :
    3 ≤ u := by
  by_contra hlt
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hu1 : u = 1 := by
    obtain ⟨t, ht⟩ := hu
    omega
  subst hu1
  rw [mul_one] at hfac
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    subst this
    omega
  have ha_ne : a ≠ 0 := by omega
  obtain ⟨m, d, hd_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha_ne
  by_cases hd1 : d = 1
  · subst hd1
    rw [mul_one] at hfac
    exact hnf ⟨m, by omega⟩
  · have hd3 : 3 ≤ d := by obtain ⟨t, ht⟩ := hd_odd; omega
    let x := 2 ^ (2 ^ m)
    have hx_gt : 1 < x := one_lt_pow₀ (by norm_num) (pow_ne_zero m (by norm_num))
    have hdvd : x + 1 ∣ x ^ d + 1 := by
      simpa only [one_pow] using hd_odd.nat_add_dvd_pow_add_pow x 1
    have hp_eq : p = x ^ d + 1 := by
      dsimp [x]
      rw [← pow_mul]
      omega
    rw [← hp_eq] at hdvd
    have hgt1 : 1 < x + 1 := by omega
    have hltp : x + 1 < p := by
      rw [hp_eq]
      have hxpow : x < x ^ d := lt_self_pow₀ hx_gt (by omega)
      omega
    rcases hp.eq_one_or_self_of_dvd (x + 1) hdvd with h1 | hs
    · omega
    · omega

private lemma odd_part_cong {p a u : ℕ} (hp : p.Prime)
    (hfac : p - 1 = 2 ^ a * u)
    (hcong : (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1]) :
    u ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] := by
  have : Fact p.Prime := ⟨hp⟩
  have h2p_ge : 2 ≤ 2 ^ p := by
    have : 1 ≤ p := hp.one_lt.le
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) this
  have hp_dvd : p ∣ 2 ^ p - 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h2p_ge, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.pow_card, sub_self]
  obtain ⟨c, hc⟩ := hp_dvd
  have h2_mod : 2 ^ p ≡ 1 [MOD 2 ^ p - 1] := by
    let m := 2 ^ p - 1
    change 2 ^ p % m = 1 % m
    rw [show 2 ^ p = 1 + 1 * m from by omega, Nat.add_mul_mod_self_right]
  have h2pow_mod : (2 ^ a) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] := by
    rw [← pow_mul, hc, show a * (p * c) = p * (a * c) by ring, pow_mul]
    simpa only [one_pow] using h2_mod.pow (a * c)
  rw [hfac, mul_pow] at hcong
  have hmul := h2pow_mod.symm.mul_right (u ^ (2 ^ p - 2))
  simp only [one_mul] at hmul
  exact hmul.trans hcong

private lemma mersenne_factor_props {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ p - 1) :
    2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 7) := by
  have h2p_ge : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.one_lt.le
  have hodd_m : Odd (2 ^ p - 1) := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    have h2m : 2 ∣ 2 ^ p - 1 := even_iff_two_dvd.mp hev
    have h2p : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    have : 2 ∣ 2 ^ p - (2 ^ p - 1) := Nat.dvd_sub h2p h2m
    rw [show 2 ^ p - (2 ^ p - 1) = 1 by omega] at this
    omega
  have hodd_q : Odd q := hodd_m.of_dvd_nat hdvd
  have hq2 : q ≠ 2 := by obtain ⟨t, ht⟩ := hodd_q; omega
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have h2q_pow : (2 : ZMod q) ^ p = 1 := by
    have hz : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have h2_ne_zero : (2 : ZMod q) ≠ 0 := by
    intro h0
    change ((2 : ℕ) : ZMod q) = 0 at h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq cert2).mp h0)
  have h2_ne_one : (2 : ZMod q) ≠ 1 := by
    intro h1
    have hq2le : 2 ≤ q := hq.two_le
    have hq3 : 3 ≤ q := by obtain ⟨t, ht⟩ := hodd_q; omega
    have hsub : ((2 - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub (by norm_num), Nat.cast_ofNat, Nat.cast_one, h1, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at hsub
    have := Nat.le_of_dvd (by norm_num) hsub
    omega
  let u2 : (ZMod q)ˣ := Units.mk0 2 h2_ne_zero
  have hu2_pow : u2 ^ p = 1 := by
    ext
    simpa [u2] using h2q_pow
  have hu2_ne : u2 ≠ 1 := by
    intro he
    apply h2_ne_one
    exact congrArg Units.val he
  have hord : orderOf u2 = p := orderOf_eq_prime hu2_pow hu2_ne
  have hpdvd : p ∣ q - 1 := by
    have hd := orderOf_dvd_card (x := u2)
    rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hd
    exact hd
  have h2dvd : 2 ∣ q - 1 := by
    obtain ⟨t, ht⟩ := hodd_q
    omega
  have hp_odd : p ≠ 2 := by omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes cert2 hp).mpr hp_odd.symm
  have h2pdvd : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2dvd hpdvd
  have hsq : IsSquare (2 : ZMod q) := by
    have hp_odd' : Odd p := hp.odd_of_ne_two hp_odd
    obtain ⟨t, ht⟩ := hp_odd'
    refine ⟨(2 : ZMod q) ^ (t + 1), ?_⟩
    calc (2 : ZMod q) = (2 : ZMod q) ^ p * 2 := by rw [h2q_pow, one_mul]
      _ = (2 : ZMod q) ^ (t + 1) * (2 : ZMod q) ^ (t + 1) := by
        rw [← pow_add, ← pow_succ, ht]; congr 1; omega
  exact ⟨h2pdvd, (ZMod.exists_sq_eq_two_iff hq2).mp hsq⟩

private lemma wieferich_of_sq_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hsq : q ^ 2 ∣ 2 ^ p - 1) (hpq : 2 * p ∣ q - 1) :
    2 ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have h2p_ge : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.one_lt.le
  have h2p_mod : 2 ^ p ≡ 1 [MOD q ^ 2] := by
    have hq2_gt : 1 < q ^ 2 := one_lt_pow₀ hq.one_lt (by norm_num)
    change 2 ^ p % q ^ 2 = 1 % q ^ 2
    rw [Nat.mod_eq_of_lt hq2_gt]
    obtain ⟨c, hc⟩ := hsq
    have hc1 : 0 < c := by
      by_contra hc0
      have : c = 0 := by omega
      rw [this, mul_zero] at hc
      omega
    have h2p : 2 ^ p = 1 + q ^ 2 * c := by omega
    rw [h2p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq2_gt]
  obtain ⟨k, hk⟩ := hpq
  rw [hk, show 2 * p * k = p * (2 * k) by ring, pow_mul]
  simpa only [one_pow] using h2p_mod.pow (2 * k)

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 101 ≤ p → p % 4 = 3 → Squarefree (2 ^ p - 1) →
    ((p - 1) / 2) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → 2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 7)) →
    (2 ^ p - 1).Prime

def H2 : Prop :=
  ∀ p a u : ℕ, p.Prime → 101 ≤ p → p % 4 = 1 → 2 ≤ a → Odd u → 3 ≤ u →
    p - 1 = 2 ^ a * u → Squarefree (2 ^ p - 1) →
    u ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → 2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 7)) →
    (2 ^ p - 1).Prime

def H3 : Prop :=
  ∀ p q a u : ℕ, p.Prime → 101 ≤ p → q.Prime → 1 ≤ a → Odd u → 3 ≤ u →
    p - 1 = 2 ^ a * u → q ^ 2 ∣ 2 ^ p - 1 → 2 * p ∣ q - 1 →
    (q % 8 = 1 ∨ q % 8 = 7) → 2 ^ (q - 1) ≡ 1 [MOD q ^ 2] →
    u ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000043_R1_H2_R1.H2 := by
  intro h1 h2 h3 p hp hcong
  by_cases hlt : p < 101
  · exact Or.inl (small_primes_ok hp hlt hcong)
  have hp101 : 101 ≤ p := by omega
  have hp2 : 2 < p := by omega
  by_cases hfermat : ∃ m : ℕ, p = 2 ^ (2 ^ m) + 1
  · exact Or.inr hfermat
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp1_ne : p - 1 ≠ 0 := by omega
  obtain ⟨a, u, hu_odd, hfac⟩ := Nat.exists_eq_two_pow_mul_odd hp1_ne
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    subst this
    rw [pow_zero, one_mul] at hfac
    obtain ⟨t, ht⟩ := hu_odd
    obtain ⟨s, hs⟩ := hp_odd
    omega
  have hu3 : 3 ≤ u := not_fermat_odd_part hp hp2 hfermat hu_odd hfac
  have hu_cong : u ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] :=
    odd_part_cong hp hfac hcong
  have hfac_props : ∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 →
      2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 7) :=
    fun q hq hd => mersenne_factor_props hp hp2 hq hd
  by_cases hsq : Squarefree (2 ^ p - 1)
  · rcases (show p % 4 = 1 ∨ p % 4 = 3 by obtain ⟨t, ht⟩ := hp_odd; omega) with hp4 | hp4
    · have ha2 : 2 ≤ a := by
        by_contra ha_lt
        have : a = 1 := by omega
        subst this
        rw [pow_one] at hfac
        obtain ⟨t, ht⟩ := hu_odd
        omega
      exact Or.inl (h2 p a u hp hp101 hp4 ha2 hu_odd hu3 hfac hsq hu_cong hfac_props)
    · have ha1_eq : a = 1 := by
        by_contra ha_gt
        have ha2 : 2 ≤ a := by omega
        have hd4 : 4 ∣ 2 ^ a * u := dvd_mul_of_dvd_left (pow_dvd_pow 2 ha2) u
        rw [← hfac] at hd4
        omega
      subst ha1_eq
      have hu_eq : u = (p - 1) / 2 := by
        rw [hfac, pow_one, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hu_eq] at hu_cong
      exact Or.inl (h1 p hp hp101 hp4 hsq hu_cong hfac_props)
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨q, hq_prime, hq_sq⟩ := hsq
    rw [← sq] at hq_sq
    have hq_dvd : q ∣ 2 ^ p - 1 := dvd_trans (dvd_pow_self q (by norm_num)) hq_sq
    obtain ⟨h2p_q, hq8⟩ := hfac_props q hq_prime hq_dvd
    have hwief : 2 ^ (q - 1) ≡ 1 [MOD q ^ 2] := wieferich_of_sq_dvd hp hq_prime hq_sq h2p_q
    exact (h3 p q a u hp hp101 hq_prime ha1 hu_odd hu3 hfac hq_sq h2p_q hq8 hwief hu_cong).elim

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1
