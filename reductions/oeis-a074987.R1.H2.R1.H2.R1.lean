import OMAReductions.R_oeis_a074987_R1_H2_R1

/-!
# A074987 step `oeis-a074987.R1.H2.R1.H2`: the `¬ 8 ∣ n` branch, split at the 3-adic block

Credit: @MBimrose

Target (the step, from the merged reduction `reductions/oeis-a074987.R1.H2.R1.lean`):

  `H2 := ∀ n, 0 < n → 1806^2 ∣ n → ¬ 8 ∣ n →`
  `        (∀ p ∈ [5,13,17,19,29,37,73,97,109,113,127,163,173,193,197,257], p ∣ n → p^2 ∣ n) →`
  `        ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n`

## The idea

Every totient-twin construction of the "phi-exchange" kind factors `n = d * c` with `d` and `c`
coprime, replaces the block `d` by a block `X` with `φ X = φ d`, and outputs `m = X * c`
(`totient_swap` below).  The hypotheses of `H2` force the blocks `2^2, 3^e, 7^c, 43^k` to be
present, but they never forbid any other prime from being present either.  A *pure* forced-block
identity does not exist:

  `φ(2^a 3^b 7^c 43^k) = 2^(a+2) · 3^(b+1) · 7^c · 43^(k-1)`,

so comparing the `43`-, `7`-, `3`- and `2`-adic valuations of `φ` forces `(a,b,c,k) = (a',b',c',k')`.
Hence every swap needs a prime `r` that does *not* divide `n`.

The `3`-adic forced block is the one with an infinite family of such partners, and that is what this
file proves outright:

* `d = 4 * 3^e` (so `n = 4 * 3^e * M` with `2 ∤ M` and `3 ∤ M`, from `4 ∣ n`, `¬ 8 ∣ n`, `3^e ‖ n`)
  has `φ d = 4 * 3^(e-1)`;
* if `r = 4 * 3^(e-1) + 1` is prime and `r ∤ n`, then `X = r` has `φ X = φ d` (`twin_of_three_slice`);
* if `r = 2 * 3^j + 1` is prime with `1 ≤ j < e` and `r ∤ n`, then `X = r * 3^(e-j)` has
  `φ X = φ d` (`twin_of_three_slice_mul`); this is why `57 * n / 108` and `171 * n / 324` work.

Instances (`e`, `d`, `X`): `(2, 36, 13)`, `(3, 108, 37)`, `(3, 108, 57)`, `(4, 324, 109)`,
`(4, 324, 171)`, `(7, 8748, 2917)`, `(15, 4*3^15, 19131877)`, besides the `2*3^j+1` family
`7, 19, 163, 487, 1459, 39367`.

So the case `3^2 ‖ n` (i.e. `9 ∣ n` and `¬ 27 ∣ n`) is closed completely except for `13 ∣ n`:
with `e = 2` the family's partner is `13 = 4 * 3 + 1`, so `¬ 13 ∣ n` gives
`m = 13 n / 36` (`twin_of_13`); note `X = 26 = 2 * 13` also works whenever `13 ∤ n`, while
`21, 28, 42` are killed by `7 ∣ n/36`.  That leaves two residual classes, `H1` and `H2` below: `3^2 ‖ n` together with `13 ∣ n`, and
`27 ∣ n` together with the failure of the `43`-slice of the last section (`43^k ‖ n` and
`r = 84 * 43^(k-1) + 1` prime but `r ∣ n`).  Both are strictly narrower than the target, and the
split is the case analysis the swap construction actually requires, not an arbitrary predicate on
`n`.  With the two extra families (`twin_of_pow_gap`, `twin_of_43_slice`) the file thus closes
outright: all of `3^2 ‖ n` except `13 ∣ n`, and all of `27 ∣ n` except the `43`-saturated case.

## The residual, honestly

Neither `H1` nor `H2` is expected to be easy: in the "saturated" regime (all candidate partner
primes dividing `n`) the swap mechanism is provably unavailable, e.g.
`n_B = 2^2 * (∏ over {3,7,43} ∪ the sixteen listed primes) p^L` with `L = ceil(log_3 B) + 1` is
admissible, and a swap block `d` is a product of *whole* prime-power blocks `p^{v_p(n)}`: those are
`4, 3^L, 7^L, 43^L` and the `p^L` for the sixteen listed primes, so with `3^L > B` only `d = 1` and
`d = 4` are available, and neither admits a partner (for `d = 4` the partners are `3, 4, 6`, and
`3 ∣ n/4`).  So the residual is a Carmichael-type supply problem, not a finite case table.  What is
proved here is the complementary infinite family.
-/

namespace OMA.R_oeis_a074987_R1_H2_R1_H2_R1

/-- **Phi-exchange.**  If `n = d * c` with `d` and `c` coprime, and `X` has the totient of `d`,
is different from `d`, is coprime to `c` and is at most `2 * d`, then `X * c` is a twin of `n`.
The proof is the multiplicativity of `Nat.totient`. -/
theorem twin_of_coprime_swap (n d c X : ℕ) (hn : 0 < n) (hdecomp : n = d * c)
    (hcop : d.Coprime c) (hXphi : Nat.totient X = Nat.totient d) (hXne : X ≠ d)
    (hXcop : X.Coprime c) (hXle : X ≤ 2 * d) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; rw [zero_mul] at hdecomp; omega
    · exact h
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; rw [mul_zero] at hdecomp; omega
    · exact h
  refine ⟨X * c, ?_, ?_, ?_⟩
  · intro h
    apply hXne
    have h' : X * c = d * c := by rw [← hdecomp]; exact h
    exact Nat.eq_of_mul_eq_mul_right hc h'
  · have h' : X * c ≤ (2 * d) * c := Nat.mul_le_mul_right c hXle
    rw [hdecomp]
    calc X * c ≤ 2 * d * c := h'
      _ = 2 * (d * c) := by ring
  · rw [hdecomp, Nat.totient_mul hcop, Nat.totient_mul hXcop, hXphi]

/-- **Exact valuations are coprime to the cofactor.**  If `p^e` divides `n` but `p^(e+1)` does not,
then `p^e` is coprime to `n / p^e`. -/
theorem coprime_div_of_pow_not (p e m : ℕ) (hp : p.Prime) (he : 0 < e)
    (hpe : p ^ e ∣ m) (hpe' : ¬ p ^ (e + 1) ∣ m) : (m / p ^ e).Coprime (p ^ e) := by
  have hm : m = p ^ e * (m / p ^ e) := (Nat.mul_div_cancel' hpe).symm
  have hpd : ¬ p ∣ (m / p ^ e) := by
    intro h
    apply hpe'
    obtain ⟨k, hk⟩ := h
    rw [hm, hk, pow_succ]
    exact mul_dvd_mul_left _ (dvd_mul_right p k)
  have h1 : p.Coprime (m / p ^ e) := hp.coprime_iff_not_dvd.mpr hpd
  have h2 : (p ^ e).Coprime (m / p ^ e) := (Nat.coprime_pow_left_iff he p _).mpr h1
  exact h2.symm

/-- `φ (4 * 3^e) = 4 * 3^(e-1)` for `e ≥ 1`. -/
theorem totient_four_mul_three_pow (e : ℕ) (he : 1 ≤ e) :
    Nat.totient (4 * 3 ^ e) = 4 * 3 ^ (e - 1) := by
  have hcop : (4 : ℕ).Coprime (3 ^ e) := by
    have h23 : (2 : ℕ).Coprime 3 := by norm_num
    have h : (2 : ℕ).Coprime (3 ^ e) := (Nat.coprime_pow_right_iff he 2 3).mpr h23
    have h' : ((2 : ℕ) ^ 2).Coprime (3 ^ e) := (Nat.coprime_pow_left_iff (by norm_num) 2 _).mpr h
    simpa using h'
  have h4 : Nat.totient (4 : ℕ) = 2 := by
    have h : Nat.totient ((2 : ℕ) ^ 2) = 2 ^ (2 - 1) * (2 - 1) :=
      Nat.totient_prime_pow (by norm_num) (by norm_num)
    simpa using h
  have h3 : Nat.totient (3 ^ e) = 3 ^ (e - 1) * 2 := by
    have h := Nat.totient_prime_pow (p := 3) (by norm_num) (n := e) he
    simpa using h
  rw [Nat.totient_mul hcop, h4, h3]
  ring

/-- **The `3`-adic gap family, `X = r`.**  Let `n = 4 * 3^e * M` with `2 ∤ M` and `3 ∤ M`
(hypotheses `4 ∣ n`, `¬ 8 ∣ n`, `3^e ∣ n`, `¬ 3^(e+1) ∣ n`), and let `r = 4 * 3^(e-1) + 1` be a
prime that does not divide `n`.  Then `m = r * (n / (4 * 3^e))` is a twin of `n`. -/
theorem twin_of_three_slice (n e r : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (h8 : ¬ 8 ∣ n)
    (he : 1 ≤ e) (h3 : 3 ^ e ∣ n) (h3' : ¬ 3 ^ (e + 1) ∣ n) (hr : r.Prime)
    (hreq : r = 4 * 3 ^ (e - 1) + 1) (hrn : ¬ r ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have hcop43 : (4 : ℕ).Coprime (3 ^ e) := by
    have h23 : (2 : ℕ).Coprime 3 := by norm_num
    have h : (2 : ℕ).Coprime (3 ^ e) := (Nat.coprime_pow_right_iff he 2 3).mpr h23
    have h' : ((2 : ℕ) ^ 2).Coprime (3 ^ e) := (Nat.coprime_pow_left_iff (by norm_num) 2 _).mpr h
    simpa using h'
  have hdvd : 4 * 3 ^ e ∣ n := hcop43.mul_dvd_of_dvd_of_dvd h4 h3
  have hdecomp : n = (4 * 3 ^ e) * (n / (4 * 3 ^ e)) := (Nat.mul_div_cancel' hdvd).symm
  have h2c : ¬ 2 ∣ n / (4 * 3 ^ e) := by
    intro h
    apply h8
    obtain ⟨k, hk⟩ := h
    refine ⟨3 ^ e * k, ?_⟩
    rw [hdecomp, hk]; ring
  have h3c : ¬ 3 ∣ n / (4 * 3 ^ e) := by
    intro h
    apply h3'
    obtain ⟨k, hk⟩ := h
    refine ⟨4 * k, ?_⟩
    rw [hdecomp, hk, pow_succ]; ring
  have hcopc : (4 * 3 ^ e).Coprime (n / (4 * 3 ^ e)) := by
    have h4c : (4 : ℕ).Coprime (n / (4 * 3 ^ e)) := by
      have h2 : (2 : ℕ).Coprime (n / (4 * 3 ^ e)) :=
        (Nat.prime_two.coprime_iff_not_dvd).mpr h2c
      have h' : ((2 : ℕ) ^ 2).Coprime (n / (4 * 3 ^ e)) :=
        (Nat.coprime_pow_left_iff (by norm_num) 2 _).mpr h2
      simpa using h'
    have h3c' : (3 ^ e).Coprime (n / (4 * 3 ^ e)) :=
      (Nat.coprime_pow_left_iff he 3 _).mpr ((Nat.prime_three.coprime_iff_not_dvd).mpr h3c)
    exact h4c.mul_left h3c'
  have hphi : Nat.totient r = Nat.totient (4 * 3 ^ e) := by
    rw [Nat.totient_prime hr, hreq, totient_four_mul_three_pow e he, Nat.add_sub_cancel]
  have hrlt : r < 4 * 3 ^ e := by
    rw [hreq]
    have h3pos : 0 < 3 ^ (e - 1) := pow_pos (by norm_num) _
    have h3e : 3 ^ e = 3 ^ (e - 1) * 3 := by
      have h : 3 ^ e = 3 ^ (e - 1) * 3 ^ 1 := by rw [← pow_add]; congr 1; omega
      simpa using h
    rw [h3e]; nlinarith [h3pos]
  have hrc : r.Coprime (n / (4 * 3 ^ e)) :=
    (hr.coprime_iff_not_dvd).mpr (fun h => hrn (h.trans (Nat.div_dvd_of_dvd hdvd)))
  exact twin_of_coprime_swap n (4 * 3 ^ e) (n / (4 * 3 ^ e)) r hn hdecomp hcopc hphi
    (by omega) hrc (by omega)

/-- **The `3`-adic gap family, `X = r * 3^(e-j)`.**  With the same decomposition of `n`, a prime
`r = 2 * 3^j + 1` (`1 ≤ j < e`) that does not divide `n` gives the twin
`m = r * 3^(e-j) * (n / (4 * 3^e))`. -/
theorem twin_of_three_slice_mul (n e j r : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (h8 : ¬ 8 ∣ n)
    (he : 1 ≤ e) (hj : 1 ≤ j) (hje : j < e) (h3 : 3 ^ e ∣ n) (h3' : ¬ 3 ^ (e + 1) ∣ n)
    (hr : r.Prime) (hreq : r = 2 * 3 ^ j + 1) (hrn : ¬ r ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have hcop43 : (4 : ℕ).Coprime (3 ^ e) := by
    have h23 : (2 : ℕ).Coprime 3 := by norm_num
    have h : (2 : ℕ).Coprime (3 ^ e) := (Nat.coprime_pow_right_iff he 2 3).mpr h23
    have h' : ((2 : ℕ) ^ 2).Coprime (3 ^ e) := (Nat.coprime_pow_left_iff (by norm_num) 2 _).mpr h
    simpa using h'
  have hdvd : 4 * 3 ^ e ∣ n := hcop43.mul_dvd_of_dvd_of_dvd h4 h3
  have hdecomp : n = (4 * 3 ^ e) * (n / (4 * 3 ^ e)) := (Nat.mul_div_cancel' hdvd).symm
  have h2c : ¬ 2 ∣ n / (4 * 3 ^ e) := by
    intro h
    apply h8
    obtain ⟨k, hk⟩ := h
    exact ⟨3 ^ e * k, by rw [hdecomp, hk]; ring⟩
  have h3c : ¬ 3 ∣ n / (4 * 3 ^ e) := by
    intro h
    apply h3'
    obtain ⟨k, hk⟩ := h
    exact ⟨4 * k, by rw [hdecomp, hk, pow_succ]; ring⟩
  have hcopc : (4 * 3 ^ e).Coprime (n / (4 * 3 ^ e)) := by
    have h4c : (4 : ℕ).Coprime (n / (4 * 3 ^ e)) := by
      have h2 : (2 : ℕ).Coprime (n / (4 * 3 ^ e)) :=
        (Nat.prime_two.coprime_iff_not_dvd).mpr h2c
      have h' : ((2 : ℕ) ^ 2).Coprime (n / (4 * 3 ^ e)) :=
        (Nat.coprime_pow_left_iff (by norm_num) 2 _).mpr h2
      simpa using h'
    have h3c' : (3 ^ e).Coprime (n / (4 * 3 ^ e)) :=
      (Nat.coprime_pow_left_iff he 3 _).mpr ((Nat.prime_three.coprime_iff_not_dvd).mpr h3c)
    exact h4c.mul_left h3c'
  have hr3 : ¬ 3 ∣ r := by
    rw [hreq]
    have : 3 ∣ 2 * 3 ^ j := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 2
    omega
  have hr3c : r.Coprime (3 ^ (e - j)) := by
    have h1 : r.Coprime 3 := (Nat.coprime_comm).mpr ((Nat.prime_three.coprime_iff_not_dvd).mpr hr3)
    exact (Nat.coprime_pow_right_iff (by omega) r 3).mpr h1
  have hsub : 1 ≤ e - j := by omega
  have hphi : Nat.totient (r * 3 ^ (e - j)) = Nat.totient (4 * 3 ^ e) := by
    have h3j : Nat.totient (3 ^ (e - j)) = 3 ^ (e - j - 1) * 2 := by
      have h := Nat.totient_prime_pow (p := 3) (by norm_num) (n := e - j) hsub
      simpa using h
    rw [Nat.totient_mul hr3c, Nat.totient_prime hr, hreq, h3j,
      totient_four_mul_three_pow e he]
    have hpow : 3 ^ (e - j - 1) * 3 ^ j = 3 ^ (e - 1) := by
      rw [← pow_add]; congr 1; omega
    calc 2 * 3 ^ j * (3 ^ (e - j - 1) * 2) = 4 * (3 ^ (e - j - 1) * 3 ^ j) := by ring
      _ = 4 * 3 ^ (e - 1) := by rw [hpow]
  have hrle : r * 3 ^ (e - j) < 4 * 3 ^ e := by
    have hb : 0 < 3 ^ j := pow_pos (by norm_num) _
    have ha : 0 < 3 ^ (e - j) := pow_pos (by norm_num) _
    have h3e : 3 ^ e = 3 ^ j * 3 ^ (e - j) := by rw [← pow_add]; congr 1; omega
    rw [hreq, h3e]
    nlinarith [hb, ha]
  have hrc : (r * 3 ^ (e - j)).Coprime (n / (4 * 3 ^ e)) := by
    have h1 : r.Coprime (n / (4 * 3 ^ e)) :=
      (hr.coprime_iff_not_dvd).mpr (fun h => hrn (h.trans (Nat.div_dvd_of_dvd hdvd)))
    have h2 : (3 ^ (e - j)).Coprime (n / (4 * 3 ^ e)) :=
      (Nat.coprime_pow_left_iff (by omega : 0 < e - j) 3 _).mpr
        ((Nat.prime_three.coprime_iff_not_dvd).mpr h3c)
    exact h1.mul_left h2
  exact twin_of_coprime_swap n (4 * 3 ^ e) (n / (4 * 3 ^ e)) (r * 3 ^ (e - j)) hn hdecomp hcopc
    hphi (by omega) hrc (by omega)

/-- The `e = 3` instance of the gap family: `m = 37 n / 108`. -/
theorem twin_of_37 (n : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (h8 : ¬ 8 ∣ n)
    (h27 : 27 ∣ n) (h81 : ¬ 81 ∣ n) (h37 : ¬ 37 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have h3 : 3 ^ 3 ∣ n := by simpa using h27
  have h3' : ¬ 3 ^ (3 + 1) ∣ n := by simpa using h81
  exact twin_of_three_slice n 3 37 hn h4 h8 (by norm_num) h3 h3' (by norm_num) (by norm_num) h37

/-- The `e = 3, j = 2` instance: `r = 19`, so `X = 19 * 3 = 57` and `m = 57 n / 108`. -/
theorem twin_of_57 (n : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (h8 : ¬ 8 ∣ n)
    (h27 : 27 ∣ n) (h81 : ¬ 81 ∣ n) (h19 : ¬ 19 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have h3 : 3 ^ 3 ∣ n := by simpa using h27
  have h3' : ¬ 3 ^ (3 + 1) ∣ n := by simpa using h81
  exact twin_of_three_slice_mul n 3 2 19 hn h4 h8 (by norm_num) (by norm_num) (by norm_num)
    h3 h3' (by norm_num) (by norm_num) h19

/-- The `e = 4` instance of the gap family: `m = 109 n / 324`. -/
theorem twin_of_109 (n : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (h8 : ¬ 8 ∣ n)
    (h81 : 81 ∣ n) (h243 : ¬ 243 ∣ n) (h109 : ¬ 109 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have h3 : 3 ^ 4 ∣ n := by simpa using h81
  have h3' : ¬ 3 ^ (4 + 1) ∣ n := by simpa using h243
  exact twin_of_three_slice n 4 109 hn h4 h8 (by norm_num) h3 h3' (by norm_num) (by norm_num) h109

/-- The `e = 4, j = 2` instance: `r = 19`, `X = 19 * 3^2 = 171`, `m = 171 n / 324`. -/
theorem twin_of_171 (n : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (h8 : ¬ 8 ∣ n)
    (h81 : 81 ∣ n) (h243 : ¬ 243 ∣ n) (h19 : ¬ 19 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have h3 : 3 ^ 4 ∣ n := by simpa using h81
  have h3' : ¬ 3 ^ (4 + 1) ∣ n := by simpa using h243
  exact twin_of_three_slice_mul n 4 2 19 hn h4 h8 (by norm_num) (by norm_num) (by norm_num)
    h3 h3' (by norm_num) (by norm_num) h19

/-- `13 n / 36`, the `e = 2` case, restated on the divisibility hypotheses `9 ∣ n`, `¬ 27 ∣ n`. -/
theorem twin_of_13 (n : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (h8 : ¬ 8 ∣ n)
    (h9 : 9 ∣ n) (h27 : ¬ 27 ∣ n) (h13 : ¬ 13 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have h3 : 3 ^ 2 ∣ n := by simpa using h9
  have h3' : ¬ 3 ^ (2 + 1) ∣ n := by simpa using h27
  exact twin_of_three_slice n 2 13 hn h4 h8 (by norm_num) h3 h3' (by norm_num)
    (by norm_num) h13

/-- `b^(k+1) * t = b^k * (b * t)`, used to exhibit `43^(k+1) ∣ n`. -/
lemma pow_succ_mul (b k t : ℕ) : b ^ (k + 1) * t = b ^ k * (b * t) := by
  rw [pow_succ]
  ring

/-- **Prime-power gap family.**  If `p^a ‖ n` exactly and `q = p^(a-1)(p-1)+1` is a prime with
`q ∤ n` and `q < p^a`, then `m = q * (n / p^a)` is a twin of `n`.  (The mechanism that twins the
158-bit admissible input of the lane notes: `13^3 ‖ n`, `q = 2029`, `φ 2029 = 2028 = φ 13^3`.) -/
theorem twin_of_pow_gap (n p a q : ℕ) (hn : 0 < n) (hp : p.Prime) (ha : 1 ≤ a)
    (hpa : p ^ a ∣ n) (hpa' : ¬ p ^ (a + 1) ∣ n) (hq : q.Prime)
    (hqeq : q = p ^ (a - 1) * (p - 1) + 1) (hqn : ¬ q ∣ n) (hlt : q < p ^ a) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have hdecomp : n = p ^ a * (n / p ^ a) := (Nat.mul_div_cancel' hpa).symm
  have hpc : ¬ p ∣ n / p ^ a := by
    intro hdiv
    obtain ⟨c', hc'⟩ := hdiv
    refine hpa' ⟨c', ?_⟩
    calc n = p ^ a * (n / p ^ a) := hdecomp
      _ = p ^ a * (p * c') := by rw [hc']
      _ = p ^ (a + 1) * c' := by rw [pow_succ]; ring
  have hcop : (p ^ a).Coprime (n / p ^ a) :=
    Nat.Coprime.pow_left a ((hp.coprime_iff_not_dvd).mpr hpc)
  have hcvdn : n / p ^ a ∣ n := ⟨p ^ a, by rw [Nat.mul_comm]; exact hdecomp⟩
  have hqcop : q.Coprime (n / p ^ a) :=
    (hq.coprime_iff_not_dvd).mpr (fun h => hqn (h.trans hcvdn))
  have hphi : Nat.totient q = Nat.totient (p ^ a) := by
    rw [Nat.totient_prime hq, Nat.totient_prime_pow hp (by omega : 0 < a), hqeq]
    omega
  exact twin_of_coprime_swap n (p ^ a) (n / p ^ a) q hn hdecomp hcop hphi
    (by omega) hqcop (by omega)

/-- **43-slice family.**  If `4 ∣ n`, `¬ 8 ∣ n`, `43^k ‖ n` and `r = 84 * 43^(k-1) + 1` is a
prime with `r ∤ n`, then `m = r * (n / (4 * 43^k))` is a twin of `n`.  (`k = 2` gives the
compiled `3613 / 7396` swap: `φ 3613 = 3612 = φ(4 * 43^2)`.) -/
theorem twin_of_43_slice (n k r : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (h8 : ¬ 8 ∣ n)
    (hk : 1 ≤ k) (h43 : 43 ^ k ∣ n) (h43' : ¬ 43 ^ (k + 1) ∣ n) (hr : r.Prime)
    (hreq : r = 84 * 43 ^ (k - 1) + 1) (hrn : ¬ r ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have h43p : Nat.Prime 43 := by norm_num
  have hcop4 : Nat.Coprime 4 (43 ^ k) := by
    have h : Nat.Coprime 2 (43 ^ k) := Nat.Coprime.pow_right k (by norm_num)
    simpa using Nat.Coprime.pow_left 2 h
  have hdvd : 4 * 43 ^ k ∣ n := hcop4.mul_dvd_of_dvd_of_dvd h4 h43
  have hdecomp : n = (4 * 43 ^ k) * (n / (4 * 43 ^ k)) := (Nat.mul_div_cancel' hdvd).symm
  have h2c : ¬ 2 ∣ n / (4 * 43 ^ k) := by
    intro hdiv
    obtain ⟨c', hc'⟩ := hdiv
    refine h8 ⟨43 ^ k * c', ?_⟩
    calc n = 4 * 43 ^ k * (n / (4 * 43 ^ k)) := hdecomp
      _ = 4 * 43 ^ k * (2 * c') := by rw [hc']
      _ = 8 * (43 ^ k * c') := by ring
  have h43c : ¬ 43 ∣ n / (4 * 43 ^ k) := by
    intro hdiv
    obtain ⟨c', hc'⟩ := hdiv
    refine h43' ⟨4 * c', ?_⟩
    calc n = 4 * 43 ^ k * (n / (4 * 43 ^ k)) := hdecomp
      _ = 4 * 43 ^ k * (43 * c') := by rw [hc']
      _ = 43 ^ k * (43 * (4 * c')) := by ring
      _ = 43 ^ (k + 1) * (4 * c') := (pow_succ_mul 43 k (4 * c')).symm
  have hcop : (4 * 43 ^ k).Coprime (n / (4 * 43 ^ k)) := by
    have h2 : (2 : ℕ).Coprime (n / (4 * 43 ^ k)) :=
      (Nat.prime_two.coprime_iff_not_dvd).mpr h2c
    have h4' : (4 : ℕ).Coprime (n / (4 * 43 ^ k)) := by
      simpa using Nat.Coprime.pow_left 2 h2
    have h43cop : (43 : ℕ).Coprime (n / (4 * 43 ^ k)) :=
      (h43p.coprime_iff_not_dvd).mpr h43c
    have h43kcop : (43 ^ k).Coprime (n / (4 * 43 ^ k)) :=
      Nat.Coprime.pow_left k h43cop
    exact h4'.mul_left h43kcop
  have hcvdn : n / (4 * 43 ^ k) ∣ n := ⟨4 * 43 ^ k, by rw [Nat.mul_comm]; exact hdecomp⟩
  have hrcop : r.Coprime (n / (4 * 43 ^ k)) :=
    (hr.coprime_iff_not_dvd).mpr (fun h => hrn (h.trans hcvdn))
  have ht4 : Nat.totient 4 = 2 := by decide
  have ht43 : Nat.totient (43 ^ k) = 43 ^ (k - 1) * 42 :=
    Nat.totient_prime_pow h43p (by omega : 0 < k)
  have hphi : Nat.totient r = Nat.totient (4 * 43 ^ k) := by
    have h1 : Nat.totient r = 84 * 43 ^ (k - 1) := by
      rw [Nat.totient_prime hr, hreq]
      omega
    have h2 : Nat.totient (4 * 43 ^ k) = 84 * 43 ^ (k - 1) := by
      rw [Nat.totient_mul hcop4, ht4, ht43]
      ring
    rw [h1, h2]
  have hlt : r < 4 * 43 ^ k := by
    rw [hreq]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_sub_one, Nat.pow_succ']
    have hx : 1 ≤ 43 ^ k' := Nat.one_le_pow k' 43 (by norm_num)
    nlinarith
  exact twin_of_coprime_swap n (4 * 43 ^ k) (n / (4 * 43 ^ k)) r hn hdecomp hcop hphi
    (by omega) hrcop (by omega)

/-- The `13^3 -> 2029` totient identity of the prime-power gap family. -/
example : Nat.totient 2029 = Nat.totient (13 ^ 3) := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 2029),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 3)]
  norm_num

/-- The `3613 / 7396` totient identity of the 43-slice family. -/
example : Nat.totient 3613 = Nat.totient (4 * 43 ^ 2) := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3613),
    Nat.totient_mul (by norm_num : Nat.Coprime 4 (43 ^ 2)),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 43) (by norm_num : 0 < 2)]
  decide

/-- Non-vacuity: the concrete admissible input `1806^2` gets the twin `13 n / 36`. -/
example : ∃ m, m ≠ 1806 ^ 2 ∧ m ≤ 2 * 1806 ^ 2 ∧ Nat.totient m = Nat.totient (1806 ^ 2) :=
  twin_of_13 (1806 ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Non-vacuity: the concrete admissible input `1806^2 * 3` gets the twin `19 n / 36 = 57 n / 108`. -/
example : ∃ m, m ≠ 1806 ^ 2 * 3 ∧ m ≤ 2 * (1806 ^ 2 * 3) ∧
    Nat.totient m = Nat.totient (1806 ^ 2 * 3) :=
  twin_of_57 (1806 ^ 2 * 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **Residual `H1`.**  The `3^2 ‖ n` class with `13 ∣ n` (the only `3`-adic partner at `e = 2`). -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → ¬ 8 ∣ n →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ n → p ^ 2 ∣ n) →
  ¬ 27 ∣ n → 13 ∣ n →
  ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- **Residual `H2`.**  The `27 ∣ n` class *with every `43`-slice partner dividing `n`*.  If `n`
has `43 ^ k ‖ n` and `r = 84 * 43 ^ (k-1) + 1` is a prime with `r ∤ n`, the twin exists by
`twin_of_43_slice`; `H2` is the complementary case. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → ¬ 8 ∣ n →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ n → p ^ 2 ∣ n) →
  27 ∣ n →
  (∀ k r : ℕ, 1 ≤ k → 43 ^ k ∣ n → ¬ 43 ^ (k + 1) ∣ n → r.Prime →
    r = 84 * 43 ^ (k - 1) + 1 → r ∣ n) →
  ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

theorem main : H1 → H2 → OMA.R_oeis_a074987_R1_H2_R1.H2 := by
  intro h1 h2 n hn hd h8 hsq
  have h9 : 9 ∣ n := (by norm_num : (9 : ℕ) ∣ 1806 ^ 2).trans hd
  have h4 : 4 ∣ n := (by norm_num : (4 : ℕ) ∣ 1806 ^ 2).trans hd
  by_cases h27 : 27 ∣ n
  · by_cases hgap : ∃ k r : ℕ, 1 ≤ k ∧ 43 ^ k ∣ n ∧ ¬ 43 ^ (k + 1) ∣ n ∧ r.Prime ∧
      r = 84 * 43 ^ (k - 1) + 1 ∧ ¬ r ∣ n
    · obtain ⟨k, r, hk, h43, h43', hr, hreq, hrn⟩ := hgap
      exact twin_of_43_slice n k r hn h4 h8 hk h43 h43' hr hreq hrn
    · refine h2 n hn hd h8 hsq h27 ?_
      intro k r hk h43 h43' hr hreq
      by_contra hrn
      exact hgap ⟨k, r, hk, h43, h43', hr, hreq, hrn⟩
  · by_cases h13 : 13 ∣ n
    · exact h1 n hn hd h8 hsq h27 h13
    · exact twin_of_13 n hn h4 h8 h9 h27 h13

end OMA.R_oeis_a074987_R1_H2_R1_H2_R1
