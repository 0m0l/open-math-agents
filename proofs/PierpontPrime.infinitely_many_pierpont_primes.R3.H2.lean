import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R3

/-!
Proof of `OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R3.H2`:
there are only finitely many proper prime powers `p ^ k` (`k ≥ 2`) of the form
`2 ^ a * 3 ^ b + 1`.

Every such prime power satisfies `p ^ k ≤ 289`:
- No odd prime `q` divides `k`: writing `x = p ^ (k / q) ≥ 2`, the odd cyclotomic
  cofactor `S = ∑_{j < q} x ^ j` divides `3 ^ b`, forcing `x ≡ 1 (mod 3)` and
  `q = 3`; yet `x ^ 2 + x + 1 ≡ 3 (mod 9)` cannot equal `3 ^ c` for `x ≥ 2`.
- Hence `2 ∣ k`, so `x ^ 2 - 1 = 2 ^ a * 3 ^ b` for `x = p ^ (k / 2) ≥ 2`.
  For even `x`, `x = 2` (`n = 4`); for odd `x = 2 * u + 1`, coprimality of
  `u` and `u + 1` reduces to Gersonides' equation `|2 ^ r - 3 ^ s| = 1`, which
  forces `u ≤ 8` and `n = x ^ 2 ≤ 289`.
-/

namespace OMA.P_PierpontPrime_infinitely_many_pierpont_primes_R3_H2

private lemma three_pow_mod_eight (s : ℕ) : 3 ^ s % 8 = 1 ∨ 3 ^ s % 8 = 3 := by
  induction s with
  | zero => left; rfl
  | succ s ih =>
    rcases ih with h | h
    · right; rw [pow_succ]; omega
    · left; rw [pow_succ]; omega

private lemma three_pow_mod_four (s : ℕ) :
    3 ^ s % 4 = if s % 2 = 0 then 1 else 3 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pow_succ]
    by_cases hs : s % 2 = 0
    · simp only [hs, ↓reduceIte] at ih
      have hs1 : (s + 1) % 2 ≠ 0 := by omega
      simp only [hs1, ↓reduceIte]
      omega
    · simp only [hs, ↓reduceIte] at ih
      have hs1 : (s + 1) % 2 = 0 := by omega
      simp only [hs1, ↓reduceIte]
      omega

private lemma geom_sum_mul_sub_one (x q : ℕ) (hx : 1 ≤ x) :
    (x - 1) * (∑ j ∈ Finset.range q, x ^ j) = x ^ q - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hx1 : 1 ≤ x ^ q := one_le_pow₀ hx
    have hmul : (x - 1) * x ^ q = x ^ (q + 1) - x ^ q := by
      rw [Nat.sub_mul, one_mul, pow_succ']
    rw [hmul]
    have hle : x ^ q ≤ x ^ (q + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma geom_sum_mod_two (x q : ℕ) (hq : q % 2 = 1) :
    (∑ j ∈ Finset.range q, x ^ j) % 2 = 1 := by
  by_cases hx : x % 2 = 0
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hzero : (∑ k ∈ Finset.range q', x ^ (k + 1)) % 2 = 0 := by
      have hdvd : 2 ∣ ∑ k ∈ Finset.range q', x ^ (k + 1) := by
        refine Finset.dvd_sum fun k _ => ?_
        rw [pow_succ]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hx) _
      exact Nat.mod_eq_zero_of_dvd hdvd
    simp only [pow_zero]
    omega
  · have hmod : ∀ n : ℕ, (∑ j ∈ Finset.range n, x ^ j) % 2 = n % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hxpow : x ^ n % 2 = 1 := by
          clear ih
          induction n with
          | zero => simp
          | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]; omega
        omega
    rw [hmod q, hq]

private lemma two_pow_mod_three_odd (x q : ℕ) (hx : x % 3 = 2) (hq : q % 2 = 1) :
    x ^ q % 3 = 2 := by
  have hgen : ∀ n : ℕ, x ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod]
      by_cases hn : n % 2 = 0
      · simp only [hn, ↓reduceIte] at ih
        have hn1 : (n + 1) % 2 ≠ 0 := by omega
        simp only [hn1, ↓reduceIte]
        rw [ih, hx]
      · simp only [hn, ↓reduceIte] at ih
        have hn1 : (n + 1) % 2 = 0 := by omega
        simp only [hn1, ↓reduceIte]
        rw [ih, hx]
  rw [hgen q]
  have hne : q % 2 ≠ 0 := by omega
  simp [hne]

private lemma no_odd_prime_pow_factor {x q a b : ℕ} (hx : 2 ≤ x) (hq : q.Prime) (hq2 : q ≠ 2)
    (heq : x ^ q = 2 ^ a * 3 ^ b + 1) : False := by
  let S : ℕ := ∑ j ∈ Finset.range q, x ^ j
  have hfac : (x - 1) * S = 2 ^ a * 3 ^ b := by
    have h1 := geom_sum_mul_sub_one x q (by omega)
    dsimp only [S]
    omega
  have hqodd : q % 2 = 1 := by
    have := hq.eq_two_or_odd
    rcases this with h | h
    · exact absurd h hq2
    · exact h
  have hSodd : S % 2 = 1 := geom_sum_mod_two x q hqodd
  have hScop2 : Nat.Coprime S (2 ^ a) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hSodd)).pow_right a
  have hSdvd3 : S ∣ 3 ^ b :=
    hScop2.dvd_of_dvd_mul_left ⟨x - 1, by linarith⟩
  obtain ⟨c, _, hSc⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hSdvd3
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hSge7 : 7 ≤ S := by
    have hsub : Finset.range 3 ⊆ Finset.range q := Finset.range_mono hq3
    have hle : ∑ j ∈ Finset.range 3, x ^ j ≤ S :=
      Finset.sum_le_sum_of_subset hsub
    have h3 : ∑ j ∈ Finset.range 3, x ^ j = 1 + x + x ^ 2 := by
      simp [Finset.sum_range_succ]
    rw [h3] at hle
    nlinarith
  have hc1 : 1 ≤ c := by
    by_contra hc0
    have : c = 0 := by omega
    subst this
    simp at hSc
    omega
  have h3dvdS : 3 ∣ S := by
    rw [hSc]
    exact dvd_pow_self 3 (by omega)
  have h3dvdxq : 3 ∣ x ^ q - 1 := by
    have h1 : S ∣ x ^ q - 1 := ⟨x - 1, by rw [mul_comm, hfac]; omega⟩
    exact dvd_trans h3dvdS h1
  have hxqmod : x ^ q % 3 = 1 := by
    have hpos : 1 ≤ x ^ q := one_le_pow₀ (by omega)
    omega
  have hxmod : x % 3 = 1 := by
    have hlt : x % 3 < 3 := Nat.mod_lt x (by decide)
    by_cases h0 : x % 3 = 0
    · have : 3 ∣ x ^ q := dvd_pow (Nat.dvd_of_mod_eq_zero h0) (by omega)
      omega
    · by_cases h2 : x % 3 = 2
      · have := two_pow_mod_three_odd x q h2 hqodd
        omega
      · omega
  have hSmod3 : S % 3 = q % 3 := by
    have hgen : ∀ n : ℕ, (∑ j ∈ Finset.range n, x ^ j) % 3 = n % 3 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hxpow : x ^ n % 3 = 1 := by
          clear ih
          induction n with
          | zero => simp
          | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn, hxmod]
        omega
    exact hgen q
  have hqeq3 : q = 3 := by
    have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q |>.symm
  subst hqeq3
  have hS_eval : S = 1 + x + x ^ 2 := by
    simp [S, Finset.sum_range_succ]
  have hnot9 : ¬ 9 ∣ S := by
    intro h9
    obtain ⟨t, ht⟩ : ∃ t : ℕ, x = 3 * t + 1 := ⟨x / 3, by omega⟩
    rw [hS_eval, ht] at h9
    have hval : 1 + (3 * t + 1) + (3 * t + 1) ^ 2 = 9 * (t ^ 2 + t) + 3 := by ring
    rw [hval] at h9
    omega
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have : c = 1 := by omega
    subst this
    simp at hSc
    omega
  apply hnot9
  rw [hSc]
  have h9eq : (9 : ℕ) = 3 ^ 2 := by decide
  rw [h9eq]
  exact Nat.pow_dvd_pow 3 hc2

private lemma two_three_diff_one {u a b : ℕ}
    (hdvd : u * (u + 1) ∣ 2 ^ a * 3 ^ b) : u ≤ 8 := by
  by_contra hgt
  have hu9 : 9 ≤ u := by omega
  have hu_dvd : u ∣ 2 ^ a * 3 ^ b := dvd_trans (dvd_mul_right u (u + 1)) hdvd
  have hv_dvd : u + 1 ∣ 2 ^ a * 3 ^ b := dvd_trans (dvd_mul_left (u + 1) u) hdvd
  by_cases h2u : 2 ∣ u
  · have h2nv : ¬ 2 ∣ u + 1 := by omega
    have hcopv2 : Nat.Coprime (u + 1) (2 ^ a) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2nv |>.symm.pow_right a
    have hvdvd3 : u + 1 ∣ 3 ^ b := hcopv2.dvd_of_dvd_mul_left hv_dvd
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hvdvd3
    have hs3 : 3 ≤ s := by
      by_contra hlt
      interval_cases s <;> simp at hs <;> omega
    have h3v : 3 ∣ u + 1 := by
      rw [hs]; exact dvd_pow_self 3 (by omega)
    have h3nu : ¬ 3 ∣ u := by omega
    have hcopu3 : Nat.Coprime u (3 ^ b) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3nu |>.symm.pow_right b
    have hudvd2 : u ∣ 2 ^ a := hcopu3.dvd_of_dvd_mul_right hu_dvd
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hudvd2
    have hr4 : 4 ≤ r := by
      by_contra hlt
      interval_cases r <;> simp at hr <;> omega
    have h4u : 4 ∣ u := by
      rw [hr]
      exact dvd_trans (by decide : 4 ∣ 2 ^ 4) (Nat.pow_dvd_pow 2 hr4)
    have hs_even : s % 2 = 0 := by
      have hmod := three_pow_mod_four s
      by_cases hse : s % 2 = 0
      · exact hse
      · simp only [hse, ↓reduceIte] at hmod
        omega
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = 2 * t := ⟨s / 2, by omega⟩
    have ht2 : 2 ≤ t := by omega
    have hprod : (3 ^ t - 1) * (3 ^ t + 1) = 2 ^ r := by
      have h3t1 : 1 ≤ 3 ^ t := one_le_pow₀ (by decide)
      have hsq : 3 ^ (2 * t) = 3 ^ t * 3 ^ t := by rw [two_mul, pow_add]
      have hdiff : (3 ^ t - 1) * (3 ^ t + 1) = 3 ^ t * 3 ^ t - 1 := by
        zify [h3t1]
        have h1 : (1 : ℕ) ≤ 3 ^ t * 3 ^ t := Nat.mul_pos h3t1 h3t1
        zify [h1]
        ring
      rw [hdiff, ← hsq, ← hs, ← hr]
      omega
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ t + 1, hprod.symm⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ t - 1, by rw [mul_comm]; exact hprod.symm⟩
    have h3t9 : 9 ≤ 3 ^ t := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) ht2)
    have hi3 : 3 ≤ i := by
      by_contra hlt
      interval_cases i <;> simp at hi <;> omega
    have hj3 : 3 ≤ j := by
      by_contra hlt
      interval_cases j <;> simp at hj <;> omega
    have h4i : 4 ∣ 2 ^ i := dvd_trans (by decide : 4 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 hi3)
    have h4j : 4 ∣ 2 ^ j := dvd_trans (by decide : 4 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 hj3)
    omega
  · have hcopu2 : Nat.Coprime u (2 ^ a) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2u |>.symm.pow_right a
    have hudvd3 : u ∣ 3 ^ b := hcopu2.dvd_of_dvd_mul_left hu_dvd
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hudvd3
    have hs2 : 2 ≤ s := by
      by_contra hlt
      interval_cases s <;> simp at hs <;> omega
    have h3u : 3 ∣ u := by
      rw [hs]; exact dvd_pow_self 3 (by omega)
    have h3nv : ¬ 3 ∣ u + 1 := by omega
    have hcopv3 : Nat.Coprime (u + 1) (3 ^ b) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3nv |>.symm.pow_right b
    have hvdvd2 : u + 1 ∣ 2 ^ a := hcopv3.dvd_of_dvd_mul_right hv_dvd
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hvdvd2
    have hr4 : 4 ≤ r := by
      by_contra hlt
      interval_cases r <;> simp at hr <;> omega
    have h8v : 8 ∣ u + 1 := by
      rw [hr]
      exact dvd_trans (by decide : 8 ∣ 2 ^ 4) (Nat.pow_dvd_pow 2 hr4)
    have hmod := three_pow_mod_eight s
    omega

end OMA.P_PierpontPrime_infinitely_many_pierpont_primes_R3_H2

theorem OMA.solution : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R3.H2 := by
  open OMA.P_PierpontPrime_infinitely_many_pierpont_primes_R3_H2 in
  refine (Set.finite_Iic 289).subset ?_
  rintro n ⟨⟨p, k, hp, hk2, rfl⟩, a, b, heq⟩
  change p ^ k ≤ 289
  have h2k : 2 ∣ k := by
    let q := k.minFac
    have hqprime : q.Prime := Nat.minFac_prime (by omega)
    have hqdvd : q ∣ k := Nat.minFac_dvd k
    by_cases hq2 : q = 2
    · exact hq2 ▸ hqdvd
    · obtain ⟨m, hm⟩ := hqdvd
      have hm1 : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this; simp at hm; omega
      have hx2 : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have heqx : (p ^ m) ^ q = 2 ^ a * 3 ^ b + 1 := by
        rw [← pow_mul, mul_comm, ← hm, heq]
      exact (no_odd_prime_pow_factor hx2 hqprime hq2 heqx).elim
  obtain ⟨m, rfl⟩ := h2k
  have hm1 : 1 ≤ m := by omega
  let x : ℕ := p ^ m
  have hx2 : 2 ≤ x := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hxsq : x ^ 2 = 2 ^ a * 3 ^ b + 1 := by
    have : p ^ (2 * m) = (p ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [← this]
    exact heq
  have hprod : (x - 1) * (x + 1) = 2 ^ a * 3 ^ b := by
    have h1 : 1 ≤ x * x := by nlinarith
    have hdiff : (x - 1) * (x + 1) = x ^ 2 - 1 := by
      zify [show 1 ≤ x by omega, show 1 ≤ x ^ 2 by nlinarith]
      ring
    rw [hdiff, hxsq]
    omega
  have hx17 : x ≤ 17 := by
    by_cases hxeven : x % 2 = 0
    · have hodd1 : (x - 1) % 2 = 1 := by omega
      have hodd2 : (x + 1) % 2 = 1 := by omega
      have hcop1 : Nat.Coprime (x - 1) (2 ^ a) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd1)).pow_right a
      have hcop2 : Nat.Coprime (x + 1) (2 ^ a) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd2)).pow_right a
      have hd1 : x - 1 ∣ 3 ^ b := hcop1.dvd_of_dvd_mul_left ⟨x + 1, by linarith⟩
      have hd2 : x + 1 ∣ 3 ^ b := hcop2.dvd_of_dvd_mul_left ⟨x - 1, by linarith⟩
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd1
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd2
      by_cases hi0 : i = 0
      · subst hi0; simp at hi; omega
      · have h3i : 3 ∣ 3 ^ i := dvd_pow_self 3 hi0
        have hj0 : j ≠ 0 := by
          intro h; subst h; simp at hj; omega
        have h3j : 3 ∣ 3 ^ j := dvd_pow_self 3 hj0
        omega
    · obtain ⟨u, hu⟩ : ∃ u : ℕ, x = 2 * u + 1 := ⟨x / 2, by omega⟩
      have hdvd : u * (u + 1) ∣ 2 ^ a * 3 ^ b := by
        refine ⟨4, ?_⟩
        rw [← hprod, hu]
        have : 2 * u + 1 - 1 = 2 * u := by omega
        rw [this]
        ring
      have hu8 : u ≤ 8 := two_three_diff_one hdvd
      omega
  have hpeq : p ^ (2 * m) = x ^ 2 := by
    dsimp only [x]
    rw [mul_comm, pow_mul]
  rw [hpeq]
  nlinarith
