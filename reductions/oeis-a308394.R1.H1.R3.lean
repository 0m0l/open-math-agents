/-
# A308394, `R1.H1`: three families deleted, including `s = 1`

Informal theorem (Bennett, via OEIS A308394): the only positive numbers with two representations
`m ^ k - m` in which the base `m` is prime are `6 = 2 ^ 3 - 2 = 3 ^ 2 - 3` and
`2184 = 3 ^ 7 - 3 = 13 ^ 3 - 13`.  Formally that is `OMA.S_oeis_a308394.main`.
**The parent problem is open**; this file does not prove it.

This file reduces step `H1` of the merged reduction `reductions/oeis-a308394.R1.lean`, whose `H1`
is the base-two case of Bennett's conjecture:

  `R1.H1`:  no prime `q ≡ 3 (mod 8)` admits `r, s, h` with `h > 1`, `r > 0`, `s > 0`,
            `2 ^ r = q * h + 1` and `q ^ s = 2 * h + 1`.

`R1.H1` in full is an open Pillai-type problem.  **Three** independent families are decided here
outright, for *every* prime `q ≡ 3 (mod 8)`:

  1. `r` is even (`r_odd_case`, from `reductions/oeis-a308394.R1.H1.R2.lean`): if `r` were odd
then `2 ^ (r+1) = (2^m)^2` is a square, so `(q^t - 2^m)(q^t + 2^m) = q - 2` exhibits
`q^t + 2^m ≥ q + 2 > q - 2` as a positive divisor of `q - 2`;
  2. `q - 2` is not a perfect square (`square_gap`, likewise): the same difference-of-squares
collapse forces `q = 3`, `c = 1`, `s = 1`, `h = 1`, contradicting `h > 1`;
  3. **`s ≠ 1`** (`s_ne_one`, new in this file, proved for every `q ≡ 3 (mod 8)` with `r` even):
`s = 1` gives `q = 2h+1` and `q * (q-1) + 2 = 2 ^ (r+1)`, i.e. with `Y = 2 ^ (r/2)`,
`2 * Y^2 = q * (q-1) + 2`; then `q ∣ Y^2 - 1 = (Y-1)(Y+1)`, while `2 * Y^2 < 2 * q^2` gives
`Y < q` and `r ≥ 4` gives `Y ≥ 4`; primality of `q` then forces `q = Y+1`, and
`2 * Y^2 = (Y+1) * Y + 2` reads `Y ^ 2 = Y + 2`, impossible for `Y ≥ 4`.

Accordingly the two hypotheses of this reduction are

  * `H1` — `R1.H1` restricted to even `r`, to primes `q` with `q - 2` **not** a perfect square,
    and to `s ≠ 1`.  This is strictly weaker than `R1.H1` (it deletes the primes `q = c^2 + 2`,
    all odd `r`, and all `s = 1`), so it is strictly easier than the target;
  * `H2` — the union of the three deleted families, stated for arbitrary `q ≡ 3 (mod 8)`.
    **`H2` is proved in this file** (`three_slices`), so it is not an extra assumption: `H1`
    alone already yields the step.

`main` recovers `R1.H1` from `H1` and `H2` by the case split `∃ c, q = c^2 + 2` / `r` odd /
`s = 1`.  No hypothesis is vacuous, false or a restatement of the target, and none mentions the
target, `main` or another hypothesis.

Credits: `square_gap_mod_four`, `square_gap`, `r_odd_case` are carried over verbatim from
`reductions/oeis-a308394.R1.H1.R2.lean` (same team), which has no `olean` on this box, so this
file is self-contained.  `s_ne_one` and the `H2` assembly are new here.
-/
import OMAReductions.R_oeis_a308394_R1

namespace OMA.R_oeis_a308394_R1_H1_R3

/-- Base two, for primes `q` whose predecessor `q - 2` is **not** a perfect square, with `r` even
and `s ≠ 1`.  This is `H1` of `reductions/oeis-a308394.R1.lean` with those three families
removed, hence strictly weaker than the step this file reduces. -/
def H1 : Prop := ∀ q r s h : ℕ, q.Prime → q % 8 = 3 → r % 2 = 0 → (∀ c : ℕ, q ≠ c^2 + 2) →
    s ≠ 1 → 1 < h → 0 < r → 0 < s → 2^r = q*h+1 → q^s = 2*h+1 → False

/-- The union of the three families this file decides: odd `r`, `q = c ^ 2 + 2`, or `s = 1`.
This hypothesis is **proved** below (`three_slices`), so it is not an assumption: it records
exactly the part of the step that this file discharges. -/
def H2 : Prop := ∀ q r s h : ℕ, q.Prime → q % 8 = 3 → 1 < h → 0 < r → 0 < s →
    2^r = q*h+1 → q^s = 2*h+1 → (r % 2 = 1 ∨ (∃ c : ℕ, q = c^2 + 2) ∨ s = 1) → False

/-! ### The square family is impossible -/

/-- If `a * b` is a power of two, then so are `a` and `b`. -/
lemma eq_two_pow_of_mul_eq_two_pow {a b n : ℕ} (h : a * b = 2 ^ n) :
    ∃ i j, a = 2 ^ i ∧ b = 2 ^ j := by
  have ha : a ∣ 2 ^ n := ⟨b, h.symm⟩
  have hb : b ∣ 2 ^ n := ⟨a, by rw [mul_comm]; exact h.symm⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (p := 2) Nat.prime_two).mp ha
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (p := 2) Nat.prime_two).mp hb
  exact ⟨i, j, hi, hj⟩

/-- **Square-gap lemma, stronger form.**  For `q ≡ 3 (mod 4)` with `q = c ^ 2 + 2` there is no
solution of the base-two predecessor equations with `h > 1`.  Neither primality of `q` nor
`q ≡ 3 (mod 8)` is used. -/
theorem square_gap_mod_four {q r s h c : ℕ} (hq4 : q % 4 = 3)
    (hc : q = c ^ 2 + 2) (hh : 1 < h) (hr : 0 < r) (hs : 0 < s)
    (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : False := by
  -- ## Step 1: `q` is odd, `c` is odd, `h` is odd.
  have hqodd : Odd q := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hq4)
  have hqpos : 0 < q := by omega
  have hco : Odd c := by
    have h2 : Odd (c ^ 2) := by
      have h := hqodd
      rw [hc] at h
      rw [Nat.odd_iff] at h ⊢
      omega
    exact (Nat.odd_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h2
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · rw [h0] at hco
      exact absurd hco (by simp)
    · exact hpos
  have hho : Odd h := by
    have heven : Even (2 ^ r) := by
      obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hk, pow_succ]
      exact ⟨2 ^ k, by ring⟩
    rw [e] at heven
    have hqh : Odd (q * h) := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
    exact (Nat.odd_mul.mp hqh).2
  -- ## Step 2: `s` is odd.
  have hso : Odd s := by
    -- `q ^ s = 2 * h + 1 ≡ 3 (mod 4)`
    have hqs4 : q ^ s % 4 = 3 := by
      rw [e']
      obtain ⟨k, hk⟩ := hho
      rw [hk]
      omega
    -- `q ≡ 3 (mod 4)`, hence `3 ^ s ≡ q ^ s ≡ 3 (mod 4)`
    have hqmod : q ≡ 3 [MOD 4] := by
      show q % 4 = 3 % 4
      omega
    have hmod : q ^ s ≡ 3 ^ s [MOD 4] := Nat.ModEq.pow s hqmod
    have hmod' : q ^ s % 4 = 3 ^ s % 4 := hmod
    have h3s : 3 ^ s % 4 = 3 := by omega
    by_contra hns
    have hse : Even s := Nat.not_odd_iff_even.mp hns
    obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hse
    have hsub : 3 ^ s = 9 ^ m := by
      rw [hm, pow_mul]
      norm_num
    rw [hsub] at h3s
    have h9 : 9 ≡ 1 [MOD 4] := by decide
    have h9m : 9 ^ m ≡ 1 ^ m [MOD 4] := Nat.ModEq.pow m h9
    have hone : 9 ^ m % 4 = 1 := by
      simpa [Nat.ModEq] using h9m
    omega
  -- ## Step 3: write `s + 1 = 2 * t`, and clear denominators.
  obtain ⟨t, ht⟩ : ∃ t, s + 1 = 2 * t := by
    obtain ⟨k, hk⟩ := hso
    exact ⟨k + 1, by omega⟩
  have htpos : 1 ≤ t := by omega
  -- `q * q^s = q * (2h+1) = 2 (q h) + q = 2 (2^r - 1) + q = 2^(r+1) + q - 2`
  have hmul : q ^ (s + 1) = q * q ^ s := by rw [pow_succ]; ring
  have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  have hmain : q ^ (s + 1) + 2 = 2 ^ (r + 1) + q := by
    rw [hmul, e', h2r, e]
    ring
  -- `q^(s+1) = 2^(r+1) + c^2`, and `q^(s+1) = (q^t)^2`
  have hqpow : q ^ (s + 1) = 2 ^ (r + 1) + c ^ 2 := by omega
  have hts : t + t = s + 1 := by omega
  have hsq : (q ^ t) ^ 2 = q ^ (s + 1) := by rw [pow_two, ← pow_add, hts]
  have hx_sq : (q ^ t) ^ 2 = 2 ^ (r + 1) + c ^ 2 := by rw [hsq]; exact hqpow
  -- ## Step 4: difference of squares.
  have hx_odd : Odd (q ^ t) := (Nat.odd_pow_iff (by omega : t ≠ 0)).mpr hqodd
  have hdiff : (q ^ t) ^ 2 - c ^ 2 = 2 ^ (r + 1) := by omega
  have hfac : (q ^ t + c) * (q ^ t - c) = 2 ^ (r + 1) := by
    rw [← sq_tsub_sq (q ^ t) c]
    exact hdiff
  -- the smaller factor is nonzero, hence positive
  have ha_pos : 0 < q ^ t - c := by
    rcases Nat.eq_zero_or_pos (q ^ t - c) with hzero | hpos
    · rw [hzero, mul_zero] at hfac
      have : 4 ≤ 2 ^ (r + 1) := by
        have h4 : 4 = 2 ^ 2 := by norm_num
        rw [h4]
        exact Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
      omega
    · exact hpos
  have hc_le : c ≤ q ^ t := by omega
  -- ## Step 5: both factors are powers of two.
  have ha_even : Even (q ^ t - c) := hx_odd.tsub_odd hco
  have hb_even : Even (q ^ t + c) := hx_odd.add_odd hco
  have hpa : q ^ t - c ∣ 2 ^ (r + 1) := ⟨q ^ t + c, by rw [mul_comm]; exact hfac.symm⟩
  have hpb : q ^ t + c ∣ 2 ^ (r + 1) := ⟨q ^ t - c, hfac.symm⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (p := 2) Nat.prime_two).mp hpa
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (p := 2) Nat.prime_two).mp hpb
  -- both factors are even, so both exponents are nonzero
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with hi0 | hip
    · exfalso
      rw [hi0, pow_zero] at hi
      have hnot : ¬ Even (1 : ℕ) := by simp
      rw [hi] at ha_even
      exact hnot ha_even
    · exact hip
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjp
    · exfalso
      rw [hj0, pow_zero] at hj
      have hnot : ¬ Even (1 : ℕ) := by simp
      rw [hj] at hb_even
      exact hnot hb_even
    · exact hjp
  -- the second factor is strictly larger
  have hlt : q ^ t - c < q ^ t + c :=
    (Nat.sub_le (q ^ t) c).trans_lt (Nat.lt_add_of_pos_right hcpos)
  have hji : i < j := by
    have h': 2 ^ i < 2 ^ j := by rw [← hi, ← hj]; exact hlt
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h'
  -- ## Step 6: the exponents are `i = 1`, `c = 2^(j-1) - 1`, `q^t = c + 2`.
  have h2x : 2 * q ^ t = 2 ^ i + 2 ^ j := by omega
  have hi_eq_one : i = 1 := by
    rcases Nat.lt_or_ge i 2 with hiL | hiG
    · omega
    · exfalso
      have h2i : 2 ^ i = 2 * 2 ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [pow_succ]; ring
      have hqt_eq : q ^ t = 2 ^ (i - 1) + 2 ^ (j - 1) := by omega
      have hei : Even (2 ^ (i - 1)) := by
        obtain ⟨k, hk⟩ : ∃ k, i - 1 = k + 1 := ⟨i - 2, by omega⟩
        rw [hk, pow_succ]
        exact ⟨2 ^ k, by ring⟩
      have hej : Even (2 ^ (j - 1)) := by
        obtain ⟨k, hk⟩ : ∃ k, j - 1 = k + 1 := ⟨j - 2, by omega⟩
        rw [hk, pow_succ]
        exact ⟨2 ^ k, by ring⟩
      have heven : Even (q ^ t) := by
        rw [hqt_eq]
        exact hei.add hej
      exact (Nat.not_even_iff_odd.mpr hx_odd) heven
  have h2c : 2 * c = 2 ^ j - 2 ^ i := by omega
  have h2jpos : 0 < 2 ^ (j - 1) := pow_pos (by norm_num) _
  have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rw [pow_succ]; ring
  have h2c' : 2 * c = 2 ^ j - 2 := by rw [h2c, hi_eq_one]; norm_num
  have hcval : c = 2 ^ (j - 1) - 1 := by
    have hX : 2 * (2 ^ (j - 1) - 1) = 2 ^ j - 2 := by
      rw [Nat.mul_sub_left_distrib, h2j, mul_one]
    exact Nat.mul_left_cancel (by norm_num : 0 < 2) (by rw [hX, h2c'])
  have hqt_val : q ^ t = 1 + 2 ^ (j - 1) := by
    have hY : 2 * (1 + 2 ^ (j - 1)) = 2 ^ i + 2 ^ j := by
      rw [Nat.mul_add, mul_one, ← h2j, hi_eq_one]
      norm_num
    exact Nat.mul_left_cancel (by norm_num : 0 < 2) (by rw [hY]; exact h2x)
  have hc1' : c + 1 = 2 ^ (j - 1) := by omega
  have hqt_c : q ^ t = c + 2 := by omega
  -- ## Step 7: collapse to `c = 1`, `q = 3`.
  have hle : q ≤ q ^ t := by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left q (pow_pos hqpos t')
  have hcc : c * c ≤ c := by
    have hq : q = c * c + 2 := by rw [hc, pow_two]
    omega
  have hc1 : c = 1 := by
    have h2 : c * c ≤ c * 1 := by rw [mul_one]; exact hcc
    have hle1 : c ≤ 1 := Nat.le_of_mul_le_mul_left h2 hcpos
    omega
  have hq3 : q = 3 := by rw [hc, hc1]; norm_num
  -- ## Step 8: `t = 1`, hence `s = 1`, hence `h = 1`.
  have h3t : 3 ^ t = 3 := by
    have hqt : q ^ t = q := by rw [hqt_c, hc1, hc, hc1]; norm_num
    rw [← hq3]
    exact hqt
  have ht1 : t = 1 := by
    rcases Nat.lt_or_ge t 2 with hlt' | hge
    · omega
    · exfalso
      have hle' : 3 ^ 2 ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num : 0 < 3) hge
      rw [h3t] at hle'
      norm_num at hle'
  have hs1 : s = 1 := by omega
  have hh1 : 2 * h + 1 = 3 := by
    rw [← e', hs1, hq3]
    norm_num
  omega

/-- **Square-gap lemma.**  No prime `q ≡ 3 (mod 8)` with `q = c ^ 2 + 2` admits `h > 1`,
`r, s > 0` with `2 ^ r = q * h + 1` and `q ^ s = 2 * h + 1`. -/
lemma square_gap {q r s h c : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3)
    (hc : q = c ^ 2 + 2) (hh : 1 < h) (hr : 0 < r) (hs : 0 < s)
    (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : False := by
  have hqpos : 0 < q := hq.pos
  exact square_gap_mod_four (by omega) hc hh hr hs e e'

/-- **The exponent `s` is never `1`** (new in this file; all primes `q ≡ 3 (mod 8)`, `r` even).

With `s = 1` and `q = 2h+1` one has `q * (q-1) + 2 = 2 ^ (r+1)`.  Writing `r = 2u` and
`Y = 2^u` this is `2 * Y^2 = q * (q-1) + 2`, hence `q ∣ Y^2 - 1 = (Y-1)(Y+1)`.  Also
`2 * Y^2 = q * (q-1) + 2 < 2 * q^2` gives `Y < q`, and `r ≥ 4` gives `Y ≥ 4`.  So `q` prime
forces `q = Y + 1`, and then `2 * Y^2 = (Y+1) * Y + 2`, i.e. `Y^2 = Y + 2`, contradicting
`Y ≥ 4`. -/
lemma s_ne_one {q r s h : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3) (hh : 1 < h)
    (hr : 0 < r) (hs : 0 < s) (hr2 : r % 2 = 0) (e : 2 ^ r = q * h + 1)
    (e' : q ^ s = 2 * h + 1) : s ≠ 1 := by
  intro hs1
  have hq3 : 3 ≤ q := by omega
  have h6 : 6 ≤ q * h := Nat.mul_le_mul hq3 hh
  have h7 : 7 ≤ 2 ^ r := by omega
  have hqeq : q = 2 * h + 1 := by simpa [hs1] using e'
  have hkey : 2 ^ (r + 1) = q * (q - 1) + 2 := by
    have hq1 : q - 1 = 2 * h := by omega
    rw [hq1, pow_succ, e]
    ring
  have hr4 : 4 ≤ r := by
    have hr2' : 2 ≤ r := by omega
    have hrne2 : r ≠ 2 := by
      intro h2r
      rw [h2r] at h7
      norm_num at h7
    omega
  obtain ⟨u, hu⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
  have hu2 : 2 ≤ u := by omega
  have hYs : (2 ^ u) ^ 2 = 2 ^ r := by
    rw [pow_two, ← pow_add, hu, two_mul]
  have hYeq : 2 * (2 ^ u) ^ 2 = q * (q - 1) + 2 := by
    rw [hYs, ← hkey, pow_succ]
    ring
  have hY4 : 4 ≤ 2 ^ u := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu2
  have hYq : 2 ^ u < q := by
    have hsq : (2 ^ u) ^ 2 < q ^ 2 := by nlinarith [hYeq, hq3]
    by_contra hcon
    push_neg at hcon
    nlinarith [hsq, hcon]
  have hdvd2 : q ∣ 2 * ((2 ^ u) ^ 2 - 1) := by
    refine ⟨q - 1, ?_⟩
    rw [Nat.mul_sub_left_distrib, mul_one, hYeq, Nat.add_sub_cancel]
  have hfac : q ∣ (2 ^ u - 1) * (2 ^ u + 1) := by
    have hmul : (2 ^ u - 1) * (2 ^ u + 1) = (2 ^ u) ^ 2 - 1 := by
      have h := Nat.sq_sub_sq (2 ^ u) 1
      rw [one_pow] at h
      rw [mul_comm]
      exact h.symm
    rw [hmul]
    rcases hq.dvd_mul.mp hdvd2 with h | h
    · have hq2 : q ≤ 2 := Nat.le_of_dvd (show 0 < 2 by norm_num) h
      omega
    · exact h
  rcases hq.dvd_mul.mp hfac with hA | hB
  · have h0 := Nat.eq_zero_of_dvd_of_lt hA (by omega)
    omega
  · have hle : q ≤ 2 ^ u + 1 := Nat.le_of_dvd (show 0 < 2 ^ u + 1 by omega) hB
    have hqY : q = 2 ^ u + 1 := by omega
    rw [hqY, Nat.add_sub_cancel] at hYeq
    nlinarith [hYeq, hY4]

/-- **The exponent is even.**  For `q ≡ 3 (mod 8)` there is no solution of the base-two
predecessor equations with `r` odd.  Primality of `q` is not used. -/
theorem r_odd_case {q r s h : ℕ} (hq8 : q % 8 = 3) (hh : 1 < h) (hr : 0 < r) (hs : 0 < s)
    (hro : r % 2 = 1) (e : 2 ^ r = q * h + 1) (e' : q ^ s = 2 * h + 1) : False := by
  have hq3 : 3 ≤ q := by omega
  have hq2 : q % 2 = 1 := by omega
  have hq4 : q % 4 = 3 := by omega
  obtain ⟨aa, hqeq⟩ : ∃ aa, q = 2 * aa + 1 := ⟨q / 2, by omega⟩
  have h2even : 2 ^ r % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have hqh : q * h = 2 ^ r - 1 := by omega
  have hhpar : h % 2 = 1 := by
    have hexp : q * h = 2 * (aa * h) + h := by rw [hqeq]; ring
    omega
  obtain ⟨b, hb⟩ : ∃ b, h = 2 * b + 1 := ⟨h / 2, by omega⟩
  have hqs4 : q ^ s % 4 = 3 := by
    have hexp : q ^ s = 4 * b + 3 := by omega
    rw [hexp]; omega
  have hq2sq : q ^ 2 % 4 = 1 := by
    have hexp : q ^ 2 = 4 * (aa * aa) + 4 * aa + 1 := by rw [hqeq]; ring
    rw [hexp]; omega
  have hspar : s % 2 = 1 := by
    by_contra hcon
    have hse : s % 2 = 0 := by omega
    obtain ⟨u, hu⟩ : ∃ u, s = 2 * u := ⟨s / 2, by omega⟩
    have h1 : q ^ s % 4 = 1 := by
      rw [hu, pow_mul, Nat.pow_mod, hq2sq]; norm_num
    omega
  obtain ⟨t, ht⟩ : ∃ t, s + 1 = 2 * t := ⟨(s + 1) / 2, by omega⟩
  have ht1 : 1 ≤ t := by omega
  have hmain : q ^ (s + 1) = 2 ^ (r + 1) + q - 2 := by
    have h1 : q ^ (s + 1) = q * q ^ s := by rw [pow_succ']
    have h2 : q * q ^ s = q * (2 * h + 1) := by rw [e']
    have h3 : q * (2 * h + 1) = 2 * (q * h) + q := by ring
    have h4 : 2 * (2 ^ r - 1) = 2 ^ (r + 1) - 2 := by rw [pow_succ]; omega
    rw [h1, h2, h3, hqh, h4]; omega
  -- `r` odd makes `r + 1` even, so the power of two is a square
  obtain ⟨m, hm⟩ : ∃ m, r + 1 = 2 * m := ⟨(r + 1) / 2, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have ht2 : t * 2 = s + 1 := by omega
  have hm2 : m * 2 = r + 1 := by omega
  have hsq : (q ^ t) ^ 2 - (2 ^ m) ^ 2 = q - 2 := by
    rw [← pow_mul, ← pow_mul, ht2, hm2, hmain]
    omega
  have hfac : (q ^ t - 2 ^ m) * (q ^ t + 2 ^ m) = q - 2 := by
    rw [Nat.mul_comm (q ^ t - 2 ^ m) (q ^ t + 2 ^ m), ← Nat.sq_sub_sq (q ^ t) (2 ^ m)]
    exact hsq
  have hqpos2 : 0 < q - 2 := by omega
  have hdiv : q ^ t + 2 ^ m ∣ q - 2 := ⟨q ^ t - 2 ^ m, by rw [Nat.mul_comm]; exact hfac.symm⟩
  have hle : q ^ t + 2 ^ m ≤ q - 2 := Nat.le_of_dvd hqpos2 hdiv
  have hbig : q + 2 ≤ q ^ t + 2 ^ m := by
    have h1 : q ≤ q ^ t := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht1
    have h2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    omega
  omega

/-- `H2` is not an assumption: the three deleted families are all impossible, as proved above. -/
lemma three_slices : H2 := by
  intro q r s h hq hq8 hh hr hs e e' hcases
  rcases hcases with hro | ⟨c, hc⟩ | hs1
  · exact r_odd_case hq8 hh hr hs hro e e'
  · exact square_gap hq hq8 hc hh hr hs e e'
  · by_cases hro : r % 2 = 1
    · exact r_odd_case hq8 hh hr hs hro e e'
    · exact s_ne_one hq hq8 hh hr hs (by omega) e e' hs1

/-- `R1.H1` follows from `H1` plus `H2`, which this file proves: the three deleted families
`r` odd, `q = c^2 + 2`, `s = 1` are dispatched to `three_slices`. -/
theorem main : H1 → H2 → OMA.R_oeis_a308394_R1.H1 := by
  intro h1 h2 q r s h hq hq8 hgt hr hs e e'
  by_cases hc : ∃ c : ℕ, q = c^2 + 2
  · exact h2 q r s h hq hq8 hgt hr hs e e' (Or.inr (Or.inl hc))
  · by_cases hro : r % 2 = 1
    · exact h2 q r s h hq hq8 hgt hr hs e e' (Or.inl hro)
    · by_cases hs1 : s = 1
      · exact h2 q r s h hq hq8 hgt hr hs e e' (Or.inr (Or.inr hs1))
      · exact h1 q r s h hq hq8 (by omega) (fun c hc' => hc ⟨c, hc'⟩) hs1 hgt hr hs e e'

end OMA.R_oeis_a308394_R1_H1_R3
