import OMAReductions.R_oeis_a074987_R1
import Mathlib

/-!
# A074987 step `oeis-a074987.R1.H1`: a second reduction, by the `2^a * 3^e` block

Credit: @MBimrose

Target: step `oeis-a074987.R1.H1` of the merged reduction `reductions/oeis-a074987.R1.lean`,

  `H1 := ∀ n, 0 < n → 1806^2 ∣ n → 8 ∣ n → ∃ m, m ≠ n ∧ m ≤ 2*n ∧ Nat.totient m = Nat.totient n`.

Every φ-twin construction of the "phi-exchange" kind decomposes `n = d * c` with `d` and `c`
coprime, replaces the block `d` by a block `X` with `φ X = φ d`, and outputs `m = X * c`.  The
hypotheses force the blocks `2^a` (`a = v2(n) ≥ 3`), `3^e`, `7^c`, `43^k`, but `φ` is injective on
any box of positive exponents
(`v_p(φ(∏ q^{a_q})) = (a_p - 1) + Σ_{q ≠ p} v_p(q-1)` is diagonal in `a_p`), so a *pure* forced-block
swap never exists; every swap needs a prime `r` that does **not** divide `n`.

The `2^a · 3^e` block is the one with a cheap infinite family of such partners, and this file proves
that family outright:

* `d = 2^a * 3^e` has `φ d = 2^a * 3^(e-1)`;
* if `r = 2^a * 3^(e-1) + 1` is prime and `r ∤ n`, then `X = r` (`twin_of_two_three_slice`);
* if `r = 2^(a-1) * 3^j + 1` is prime with `j ≤ e - 1` and `r ∤ n`, then `X = r * 3^(e-j)`
  (`twin_of_two_three_slice_mul`).

So the whole class "`2^a ‖ n`, `3^e ‖ n`, and the partner `2^a·3^(e-1)+1` is absent from `n`" is
closed here; the residual `H1` below is the complementary ("saturated") class, which the rigidity
argument shows cannot be closed by a pure forced-block swap.

## Split

* `H2`: a partner is available (`∃ a e r` with exact valuations and `r ∤ n`) ⇒ twin — **proved in
  this file** as `H2_proved`;
* `H1`: the complementary case (every such `r` divides `n`) ⇒ twin — the residual.

`main : H1 → H2 → OMA.R_oeis_a074987_R1.H1` is the case split on that existential.
-/

namespace OMA.R_oeis_a074987_R1_H1_R2

/-! ## The generic φ-swap step -/

/-- **Generic swap step.**  If `n = d * c`, `d` is coprime to `c`, and `X` is a φ-twin of
`d` which is coprime to `c`, different from `d` and at most `2 * d`, then `X * c` is a
sibling of `n` (same totient, different value, at most twice as large). -/
lemma twin_aux (n d c X : ℕ) (hdc : d * c = n) (hcpos : 0 < c)
    (hcop : d.Coprime c) (hXcop : X.Coprime c)
    (hphi : Nat.totient X = Nat.totient d) (hne : X ≠ d) (hle : X ≤ 2 * d) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  refine ⟨X * c, ?_, ?_, ?_⟩
  · intro h
    have hxc : X * c = d * c := h.trans hdc.symm
    exact hne (Nat.eq_of_mul_eq_mul_right hcpos hxc)
  · calc X * c ≤ 2 * d * c := Nat.mul_le_mul_right c hle
      _ = 2 * (d * c) := by ring
      _ = 2 * n := by rw [hdc]
  · calc Nat.totient (X * c) = Nat.totient X * Nat.totient c := Nat.totient_mul hXcop
      _ = Nat.totient d * Nat.totient c := by rw [hphi]
      _ = Nat.totient (d * c) := (Nat.totient_mul hcop).symm
      _ = Nat.totient n := by rw [hdc]

/-! ## Elementary arithmetic of the block `2 ^ a · 3 ^ e` -/

private lemma two_pow_pred_mul_two (a : ℕ) (ha : 1 ≤ a) : 2 ^ (a - 1) * 2 = 2 ^ a := by
  rw [← pow_succ]
  rw [show a - 1 + 1 = a by omega]

private lemma three_pow_pred_mul_three (e : ℕ) (he : 1 ≤ e) :
    3 ^ (e - 1) * 3 = 3 ^ e := by
  rw [← pow_succ]
  rw [show e - 1 + 1 = e by omega]

private lemma two_dvd_two_pow (a : ℕ) (ha : 1 ≤ a) : (2 : ℕ) ∣ 2 ^ a :=
  pow_dvd_pow (2 : ℕ) ha

private lemma coprime_two_pow_three_pow (a e : ℕ) : (2 ^ a).Coprime (3 ^ e) :=
  Nat.Coprime.pow_right e (Nat.Coprime.pow_left a (by norm_num : (2 : ℕ).Coprime 3))

/-- For `a ≥ 1` and `e ≥ 1`, the totient of the block `2 ^ a · 3 ^ e` is
`2 ^ a · 3 ^ (e - 1)`. -/
private lemma totient_two_pow_mul_three_pow (a e : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) :
    Nat.totient (2 ^ a * 3 ^ e) = 2 ^ a * 3 ^ (e - 1) := by
  have hcop : (2 ^ a).Coprime (3 ^ e) := coprime_two_pow_three_pow a e
  rw [Nat.totient_mul hcop,
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < a),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < e)]
  show 2 ^ (a - 1) * (2 - 1) * (3 ^ (e - 1) * (3 - 1)) = 2 ^ a * 3 ^ (e - 1)
  rw [show (2 : ℕ) - 1 = 1 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
  rw [show 2 ^ (a - 1) * (3 ^ (e - 1) * 2) = (2 ^ (a - 1) * 2) * 3 ^ (e - 1) by ring,
    two_pow_pred_mul_two a ha]

/-! ## The cofactor is coprime to the block

If `2 ^ a ‖ n` and `3 ^ e ‖ n`, the cofactor `n / (2 ^ a · 3 ^ e)` is divisible by
neither `2` nor `3`, hence coprime to the block. -/

private lemma slice_setup (n a e : ℕ) (hn : 0 < n)
    (h2 : 2 ^ a ∣ n) (h2' : ¬ 2 ^ (a + 1) ∣ n) (h3 : 3 ^ e ∣ n)
    (h3' : ¬ 3 ^ (e + 1) ∣ n) :
    2 ^ a * 3 ^ e * (n / (2 ^ a * 3 ^ e)) = n ∧
      0 < n / (2 ^ a * 3 ^ e) ∧
      (2 ^ a * 3 ^ e).Coprime (n / (2 ^ a * 3 ^ e)) ∧
      ¬ 2 ∣ n / (2 ^ a * 3 ^ e) ∧ ¬ 3 ∣ n / (2 ^ a * 3 ^ e) := by
  have hdvd : 2 ^ a * 3 ^ e ∣ n :=
    (coprime_two_pow_three_pow a e).mul_dvd_of_dvd_of_dvd h2 h3
  have hdc : 2 ^ a * 3 ^ e * (n / (2 ^ a * 3 ^ e)) = n := Nat.mul_div_cancel' hdvd
  have hcpos : 0 < n / (2 ^ a * 3 ^ e) := by
    rcases Nat.eq_zero_or_pos (n / (2 ^ a * 3 ^ e)) with h | h
    · rw [h, Nat.mul_zero] at hdc
      exact absurd hdc.symm (Nat.pos_iff_ne_zero.mp hn)
    · exact h
  have h2c : ¬ 2 ∣ n / (2 ^ a * 3 ^ e) := by
    intro hdiv
    obtain ⟨c', hc'⟩ := hdiv
    refine h2' ⟨3 ^ e * c', ?_⟩
    calc n = 2 ^ a * 3 ^ e * (n / (2 ^ a * 3 ^ e)) := hdc.symm
      _ = 2 ^ a * 3 ^ e * (2 * c') := by rw [hc']
      _ = 2 ^ (a + 1) * (3 ^ e * c') := by rw [pow_succ]; ring
  have h3c : ¬ 3 ∣ n / (2 ^ a * 3 ^ e) := by
    intro hdiv
    obtain ⟨c', hc'⟩ := hdiv
    refine h3' ⟨2 ^ a * c', ?_⟩
    calc n = 2 ^ a * 3 ^ e * (n / (2 ^ a * 3 ^ e)) := hdc.symm
      _ = 2 ^ a * 3 ^ e * (3 * c') := by rw [hc']
      _ = 3 ^ (e + 1) * (2 ^ a * c') := by rw [pow_succ]; ring
  have hcop2 : (2 ^ a).Coprime (n / (2 ^ a * 3 ^ e)) :=
    Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.mpr h2c)
  have hcop3 : (3 ^ e).Coprime (n / (2 ^ a * 3 ^ e)) :=
    Nat.Coprime.pow_left e (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd).mpr h3c)
  exact ⟨hdc, hcpos, hcop2.mul_left hcop3, h2c, h3c⟩

/-! ## Family (A): swapping the block for the prime `2 ^ a · 3 ^ (e - 1) + 1` -/

/-- **`2 ^ a · 3 ^ e`-block family (single prime).**  If `2 ^ a ‖ n`, `3 ^ e ‖ n` and
`r = 2 ^ a · 3 ^ (e - 1) + 1` is a prime not dividing `n`, then `n` has a sibling:
`r * (n / (2 ^ a · 3 ^ e))`. -/
theorem twin_of_two_three_slice (n a e r : ℕ) (hn : 0 < n) (ha : 1 ≤ a) (he : 1 ≤ e)
    (h2 : 2 ^ a ∣ n) (h2' : ¬ 2 ^ (a + 1) ∣ n) (h3 : 3 ^ e ∣ n) (h3' : ¬ 3 ^ (e + 1) ∣ n)
    (hr : r.Prime) (hreq : r = 2 ^ a * 3 ^ (e - 1) + 1) (hrn : ¬ r ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  obtain ⟨hdc, hcpos, hcopdc, -, -⟩ := slice_setup n a e hn h2 h2' h3 h3'
  have h3e : 3 ^ e = 3 ^ (e - 1) * 3 := (three_pow_pred_mul_three e he).symm
  -- `r` has the same totient as the block
  have hphi : Nat.totient r = Nat.totient (2 ^ a * 3 ^ e) := by
    rw [totient_two_pow_mul_three_pow a e ha he, Nat.totient_prime hr, hreq]
    rw [Nat.add_sub_cancel]
  -- `r` is not the block itself
  have hne : r ≠ 2 ^ a * 3 ^ e := by
    intro h
    rw [hreq, h3e] at h
    rw [show 2 ^ a * (3 ^ (e - 1) * 3) = 3 * (2 ^ a * 3 ^ (e - 1)) by ring] at h
    omega
  -- `r` is at most twice the block
  have hle : r ≤ 2 * (2 ^ a * 3 ^ e) := by
    rw [hreq, h3e]
    rw [show 2 * (2 ^ a * (3 ^ (e - 1) * 3)) = 6 * (2 ^ a * 3 ^ (e - 1)) by ring]
    have hT : 1 ≤ 2 ^ a * 3 ^ (e - 1) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero a (by norm_num))
        (pow_ne_zero (e - 1) (by norm_num)))
    omega
  -- `r` is coprime to the cofactor
  have hrcop : r.Coprime (n / (2 ^ a * 3 ^ e)) := by
    refine (hr.coprime_iff_not_dvd).mpr ?_
    intro hd
    exact hrn (hd.trans ⟨2 ^ a * 3 ^ e, by rw [Nat.mul_comm]; exact hdc.symm⟩)
  exact twin_aux n (2 ^ a * 3 ^ e) (n / (2 ^ a * 3 ^ e)) r hdc hcpos hcopdc hrcop hphi hne hle

/-! ## Family (B): swapping the block for `r · 3 ^ (e - j)`

Here `r = 2 ^ (a - 1) · 3 ^ j + 1` is prime and `j ≤ e - 1`.  The new number
`X = r · 3 ^ (e - j)` still has totient `2 ^ a · 3 ^ (e - 1)`, because
`φ X = (2 ^ (a - 1) · 3 ^ j) · (2 · 3 ^ (e - j - 1))`.  The only prime that can make `r`
share the factor `3` with `3 ^ (e - j)` is `r = 3` (then `a = 2`, `j = 0`), and that case
is excluded by `r ∤ n` since `3 ∣ n`. -/

/-- **`2 ^ a · 3 ^ e`-block family (prime times a power of `3`).**  If `2 ^ a ‖ n`,
`3 ^ e ‖ n` and `r = 2 ^ (a - 1) · 3 ^ j + 1` is a prime not dividing `n`, with
`j ≤ e - 1`, then `n` has a sibling: `r · 3 ^ (e - j) * (n / (2 ^ a · 3 ^ e))`. -/
theorem twin_of_two_three_slice_mul (n a e j r : ℕ) (hn : 0 < n) (ha : 1 ≤ a) (he : 1 ≤ e)
    (hj : j ≤ e - 1) (h2 : 2 ^ a ∣ n) (h2' : ¬ 2 ^ (a + 1) ∣ n) (h3 : 3 ^ e ∣ n)
    (h3' : ¬ 3 ^ (e + 1) ∣ n) (hr : r.Prime) (hreq : r = 2 ^ (a - 1) * 3 ^ j + 1)
    (hrn : ¬ r ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  obtain ⟨hdc, hcpos, hcopdc, -, h3c⟩ := slice_setup n a e hn h2 h2' h3 h3'
  -- `3 ∣ n`, hence `3 ∤ r` (otherwise `r = 3` would divide `n`)
  have h3n : 3 ∣ n := by
    have h : 3 ^ 1 ∣ n := (pow_dvd_pow (3 : ℕ) he).trans h3
    simpa using h
  have h3r : ¬ 3 ∣ r := by
    intro hd
    have hr3 : r = 3 :=
      ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hr).mp hd).symm
    exact hrn (hr3 ▸ h3n)
  -- `3 ^ e = 3 ^ j * 3 ^ (e - j)`
  have hpow : 3 ^ e = 3 ^ j * 3 ^ (e - j) := by
    rw [← pow_add]
    rw [show j + (e - j) = e by omega]
  -- `r` is coprime to `3 ^ (e - j)`
  have hcopr3 : r.Coprime (3 ^ (e - j)) :=
    Nat.Coprime.pow_right (e - j)
      (Nat.coprime_comm.mp (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd).mpr h3r))
  -- the totient of `X = r * 3 ^ (e - j)`
  have hphi : Nat.totient (r * 3 ^ (e - j)) = Nat.totient (2 ^ a * 3 ^ e) := by
    rw [Nat.totient_mul hcopr3, totient_two_pow_mul_three_pow a e ha he,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega : 0 < e - j),
      Nat.totient_prime hr, hreq]
    rw [Nat.add_sub_cancel, show (3 : ℕ) - 1 = 2 by norm_num]
    rw [show 2 ^ (a - 1) * 3 ^ j * (3 ^ (e - j - 1) * 2) =
      (2 ^ (a - 1) * 2) * (3 ^ j * 3 ^ (e - j - 1)) by ring]
    rw [two_pow_pred_mul_two a ha]
    rw [show 3 ^ j * 3 ^ (e - j - 1) = 3 ^ (e - 1) by
      rw [← pow_add]
      rw [show j + (e - j - 1) = e - 1 by omega]]
  -- `X` is not the block itself
  have hne : r * 3 ^ (e - j) ≠ 2 ^ a * 3 ^ e := by
    intro h
    have hrd : r = 2 ^ a * 3 ^ j := by
      refine Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < (3 : ℕ)) (e - j)) ?_
      calc r * 3 ^ (e - j) = 2 ^ a * 3 ^ e := h
        _ = 2 ^ a * (3 ^ j * 3 ^ (e - j)) := by rw [hpow]
        _ = 2 ^ a * 3 ^ j * 3 ^ (e - j) := by ring
    -- then `2 ∣ r`, so `r = 2`, so `r ∣ n`, contradiction
    have h2dvd : (2 : ℕ) ∣ r := by
      rw [hrd]
      exact dvd_mul_of_dvd_left (two_dvd_two_pow a ha) (3 ^ j)
    have hr2 : r = 2 :=
      ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 2) hr).mp h2dvd).symm
    refine hrn (hr2 ▸ ?_)
    exact (two_dvd_two_pow a ha).trans h2
  -- `X` is at most twice the block
  have hle : r * 3 ^ (e - j) ≤ 2 * (2 ^ a * 3 ^ e) := by
    have hXeq : r * 3 ^ (e - j) = 2 ^ (a - 1) * 3 ^ e + 3 ^ (e - j) := by
      rw [hreq, hpow]
      ring
    have h2a : 2 * (2 ^ a * 3 ^ e) = 4 * (2 ^ (a - 1) * 3 ^ e) := by
      rw [show 2 ^ a = 2 ^ (a - 1) * 2 from (two_pow_pred_mul_two a ha).symm]
      ring
    rw [hXeq, h2a]
    have hB : 3 ^ (e - j) ≤ 3 ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    have hA : 3 ^ e ≤ 2 ^ (a - 1) * 3 ^ e := by
      calc 3 ^ e = 1 * 3 ^ e := (one_mul _).symm
        _ ≤ 2 ^ (a - 1) * 3 ^ e := Nat.mul_le_mul_right _ Nat.one_le_two_pow
    omega
  -- `X` is coprime to the cofactor
  have hXcop : (r * 3 ^ (e - j)).Coprime (n / (2 ^ a * 3 ^ e)) := by
    have hrc : r.Coprime (n / (2 ^ a * 3 ^ e)) := by
      refine (hr.coprime_iff_not_dvd).mpr ?_
      intro hd
      exact hrn (hd.trans ⟨2 ^ a * 3 ^ e, by rw [Nat.mul_comm]; exact hdc.symm⟩)
    have hcop3c : (3 ^ (e - j)).Coprime (n / (2 ^ a * 3 ^ e)) :=
      Nat.Coprime.pow_left (e - j) (((by norm_num : Nat.Prime 3).coprime_iff_not_dvd).mpr h3c)
    exact hrc.mul_left hcop3c
  exact twin_aux n (2 ^ a * 3 ^ e) (n / (2 ^ a * 3 ^ e)) (r * 3 ^ (e - j)) hdc hcpos hcopdc
    hXcop hphi hne hle


/-- **Residual `H1`.**  Every `2^a * 3^e` partner divides `n` (the saturated case). -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
  (∀ a e r : ℕ, 1 ≤ a → 1 ≤ e → 2 ^ a ∣ n → ¬ 2 ^ (a + 1) ∣ n → 3 ^ e ∣ n →
    ¬ 3 ^ (e + 1) ∣ n → r.Prime → r = 2 ^ a * 3 ^ (e - 1) + 1 → r ∣ n) →
  ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- **`H2`.**  Some `2^a * 3^e` partner is available (exact valuations and `r ∤ n`). -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
  (∃ a e r : ℕ, 1 ≤ a ∧ 1 ≤ e ∧ 2 ^ a ∣ n ∧ ¬ 2 ^ (a + 1) ∣ n ∧ 3 ^ e ∣ n ∧
    ¬ 3 ^ (e + 1) ∣ n ∧ r.Prime ∧ r = 2 ^ a * 3 ^ (e - 1) + 1 ∧ ¬ r ∣ n) →
  ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- `H2` is proved: extract the partner and apply the family. -/
theorem H2_proved : H2 := by
  intro n hn _ _ ⟨a, e, r, ha, he, h2, h2', h3, h3', hr, hreq, hrn⟩
  exact twin_of_two_three_slice n a e r hn ha he h2 h2' h3 h3' hr hreq hrn

theorem main : H1 → H2 → OMA.R_oeis_a074987_R1.H1 := by
  intro h1 h2 n hn hd h8
  by_cases hgap : ∃ a e r : ℕ, 1 ≤ a ∧ 1 ≤ e ∧ 2 ^ a ∣ n ∧ ¬ 2 ^ (a + 1) ∣ n ∧ 3 ^ e ∣ n ∧
      ¬ 3 ^ (e + 1) ∣ n ∧ r.Prime ∧ r = 2 ^ a * 3 ^ (e - 1) + 1 ∧ ¬ r ∣ n
  · exact h2 n hn hd h8 hgap
  · refine h1 n hn hd h8 ?_
    intro a e r ha he h2 h2' h3 h3' hr hreq
    by_contra hrn
    exact hgap ⟨a, e, r, ha, he, h2, h2', h3, h3', hr, hreq, hrn⟩

end OMA.R_oeis_a074987_R1_H1_R2
