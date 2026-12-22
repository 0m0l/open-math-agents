import OMAReductions.R_oeis_a074987_R1_H1_R1

-- Credit: @MBimrose. This file supplies the totient-twin harvest lemmas for the step
-- `oeis-a074987.R1.H1.R1.H2` of the merged reduction `reductions/oeis-a074987.R1.H1.R1.lean`.
/-
# Totient twins `m ≠ n`, `m ≤ 2 n`, `φ m = φ n` for `1806 ^ 2 ∣ n`, `8 ∣ n`

Harvest lemmas for the reduction step `oeis-a074987.R1.H1.R1.H2`
(`reductions/oeis-a074987.R1.H1.R1.lean`).  The file imports only the reduction module
`OMAReductions.R_oeis_a074987_R1_H1_R1` and does not copy any of the merged reduction machinery.

## The mechanism

Let `q` be a prime.  If

* `q - 1 ∣ n`, say `n = (q - 1) * k`,
* `q ∤ n`, hence `q ∤ k`,
* every prime factor `p` of `q - 1` still divides `k` (i.e. `n` contains `q - 1` with
  every exponent *strictly larger*),

then `m = q * k = q * n / (q - 1)` satisfies

`φ m = φ (q k) = (q - 1) * φ k = φ ((q - 1) k) = φ n`,

because `φ (d * k) = d * φ k` whenever every prime of `d` divides `k`.  Moreover `m > n`
and `m / n = q / (q - 1) ≤ 2` for every prime `q`.

## The lemmas

* `totient_mul_of_forall_prime_dvd` — the workhorse `φ (d * k) = d * φ k`.
* `totient_mul_div_pred`, `twin_of_prime_not_dvd` — the scheme for a general prime `q`.
* `totient_of_multiplier` — the totient identity for `n = d * r * t`, `m = q * r * t`
  with `q - 1 = d` and every prime of `d` dividing `r`.
* `twin_of_five_not_dvd` — `q = 5`, `m = 5 * n / 4`; needs `8 ∣ n` and `5 ∤ n`.
  (Note: `8 ∣ n` is needed, not merely `4 ∣ n`: `n = 4`, `m = 5` is a counterexample to
  the `4 ∣ n` version, since `φ 4 = 2 ≠ 4 = φ 5`.)
* `twin_of_thirteen_not_dvd` — `q = 13`, `m = 13 * n / 12`; needs `72 ∣ n` and `13 ∤ n`.
* `twin_of_nineteen_not_dvd` … `twin_of_onehundredninetyseven_not_dvd` — the same for
  `q = 19, 29, 37, 73, 127, 173, 197`, with the respective divisibility hypotheses
  `108, 392, 216, 432, 5292, 14792, 2744 ∣ n` (each of these is `d * rad d` with
  `d = q - 1`, the least `n` for which `n` contains `q - 1` with all exponents strictly
  larger).
* `twin_of_eleven_not_dvd` … `twin_of_twohundredeleven_not_dvd` — the hard pattern where
  `5²` and `13²` both divide `n`: `q = 11, 53, 79, 131, 157, 211` with divisibility
  hypotheses `100, 1352, 6084, 16900, 12168, 44100 ∣ n`, all implied by the forced
  `2^3 * 3^2 * 5^2 * 7^2 * 13^2 * 43^2 ∣ n`; each applies as long as `q ∤ n`.
-/

import Mathlib

namespace OMA.R_oeis_a074987_R1_H1_R1_H2_R1

/-! ### The workhorse: `φ (d * k) = d * φ k` when every prime of `d` divides `k` -/

/-- If every prime factor of `d` also divides `k` (and `k ≠ 0`), then `φ (d * k) = d * φ k`.
Indeed `φ (p * x) = p * φ x` whenever `p` is prime and `p ∣ x`, so one can peel off the
prime factors of `d` one at a time. -/
theorem totient_mul_of_forall_prime_dvd {d k : ℕ} (hk : 0 < k)
    (h : ∀ p, p.Prime → p ∣ d → p ∣ k) : (d * k).totient = d * k.totient := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases eq_or_ne d 0 with h0 | h0
    · subst h0; simp
    rcases eq_or_ne d 1 with h1 | h1
    · subst h1; simp
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    have hk' : p ∣ k := h p hp hpd
    have hpdvd : d / p ∣ d := Nat.div_dvd_of_dvd hpd
    have hpos : 0 < d / p :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hpd) (by have := hp.two_le; omega)
    have hpm : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hlt : d / p < d := by
      calc d / p < 2 * (d / p) := by omega
        _ ≤ p * (d / p) := Nat.mul_le_mul_right _ hp.two_le
        _ = d := hpm
    have ih' := ih (d / p) hlt (fun q hq hqd => h q hq (hqd.trans hpdvd))
    have hd1 : d * k = p * (d / p * k) := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hpd]
    have hd2 : d * k.totient = p * (d / p * k.totient) := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hpd]
    rw [hd1, hd2,
      Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hk' (d / p)), ih']

/-! ### The general prime scheme -/

/-- For a prime `q` with `(q - 1) ∣ n`, `q ∤ n`, and every prime factor of `q - 1`
dividing `n / (q - 1)`: the multiplier `q / (q - 1)` preserves the totient. -/
theorem totient_mul_div_pred {q n : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hd : (q - 1) ∣ n) (hqn : ¬ q ∣ n)
    (hstrict : ∀ p, p.Prime → p ∣ q - 1 → p ∣ n / (q - 1)) :
    (q * (n / (q - 1))).totient = n.totient := by
  have hq2 : 0 < q - 1 := by have := hq.two_le; omega
  have hk : 0 < n / (q - 1) := Nat.div_pos (Nat.le_of_dvd hn hd) hq2
  have hqk : ¬ q ∣ n / (q - 1) := by
    intro hcon
    exact hqn (by rw [← Nat.mul_div_cancel' hd]; exact dvd_mul_of_dvd_right hcon (q - 1))
  calc (q * (n / (q - 1))).totient
      = (q - 1) * (n / (q - 1)).totient := Nat.totient_mul_of_prime_of_not_dvd hq hqk
    _ = ((q - 1) * (n / (q - 1))).totient :=
        (totient_mul_of_forall_prime_dvd hk hstrict).symm
    _ = n.totient := by rw [Nat.mul_div_cancel' hd]

/-- For a prime `q` with `(q - 1) ∣ n`, `q ∤ n`, and every prime factor of `q - 1`
dividing `n / (q - 1)`: `m = q * n / (q - 1)` is a totient twin of `n`. -/
theorem twin_of_prime_not_dvd {q n : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hd : (q - 1) ∣ n) (hqn : ¬ q ∣ n)
    (hstrict : ∀ p, p.Prime → p ∣ q - 1 → p ∣ n / (q - 1)) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  have hq2 : 0 < q - 1 := by have := hq.two_le; omega
  have hk : 0 < n / (q - 1) := Nat.div_pos (Nat.le_of_dvd hn hd) hq2
  refine ⟨q * (n / (q - 1)), ?_, ?_, totient_mul_div_pred hq hn hd hqn hstrict⟩
  · -- `m ≠ n`: `q * k > (q - 1) * k = n`
    have hlt : (q - 1) * (n / (q - 1)) < q * (n / (q - 1)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hk
    have hne : n = (q - 1) * (n / (q - 1)) := (Nat.mul_div_cancel' hd).symm
    omega
  · -- `m ≤ 2 * n`: `q ≤ 2 * (q - 1)`
    have hle : q * (n / (q - 1)) ≤ (2 * (q - 1)) * (n / (q - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have heq : (2 * (q - 1)) * (n / (q - 1)) = 2 * n := by
      rw [Nat.mul_assoc, Nat.mul_div_cancel' hd]
    omega

/-- Totient identity for the multiplier `q / (q - 1)` in the shape used below:
for `n = d * r * t` and `m = q * r * t` with `q - 1 = d`, `q ∤ r * t`, and every prime
of `d` dividing `r`, one has `φ m = φ n`. -/
theorem totient_of_multiplier {q d k : ℕ} (hq : q.Prime) (hd : q - 1 = d)
    (hqk : ¬ q ∣ k) (hk : ∀ p, p.Prime → p ∣ d → p ∣ k) (h0 : 0 < k) :
    (q * k).totient = (d * k).totient := by
  have h1 : (q * k).totient = (q - 1) * k.totient :=
    Nat.totient_mul_of_prime_of_not_dvd hq hqk
  have h2 : (d * k).totient = d * k.totient :=
    totient_mul_of_forall_prime_dvd h0 hk
  rw [h1, h2, hd]

/-! ### Small helpers for concrete primes -/

/-- If `p` and `q` are prime and `p ∣ q`, then `p = q`. -/
theorem prime_eq_of_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) : p = q :=
  ((Nat.dvd_prime hq).1 h).resolve_left hp.ne_one

/-- If `p` and `q` are prime and `p ∣ q ^ e`, then `p = q`. -/
theorem prime_eq_of_dvd_prime_pow {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ∣ q ^ e) : p = q := by
  rcases (Nat.dvd_prime hq).1 (hp.dvd_of_dvd_pow h) with h1 | h1
  · exact absurd h1 hp.ne_one
  · exact h1

/-- If `p` is prime and `p ∣ 2 ^ a * m` with `a > 0`, then `p = 2` or `p ∣ m`. -/
theorem prime_eq_two_or_dvd_of_dvd_two_pow_mul {p a m : ℕ} (hp : p.Prime)
    (h : p ∣ 2 ^ a * m) : p = 2 ∨ p ∣ m := by
  rcases (hp.dvd_mul).1 h with h2 | h2
  · exact Or.inl (prime_eq_of_dvd_prime_pow hp Nat.prime_two h2)
  · exact Or.inr h2

/-- If `p` is prime and `p ∣ 4` then `p = 2`. -/
theorem prime_eq_two_of_dvd_four {p : ℕ} (hp : p.Prime) (h : p ∣ 4) : p = 2 := by
  rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 2) (m := 1) hp (by simpa using h) with h2 | h2
  · exact h2
  · exact absurd (Nat.dvd_one.1 h2) hp.ne_one

/-- If `p` is prime and `p ∣ 12` then `p = 2 ∨ p = 3`. -/
theorem prime_eq_two_or_three_of_dvd_twelve {p : ℕ} (hp : p.Prime) (h : p ∣ 12) :
    p = 2 ∨ p = 3 := by
  rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 2) (m := 3) hp (by simpa using h) with h2 | h3
  · exact Or.inl h2
  · exact Or.inr (((Nat.dvd_prime (by norm_num : Nat.Prime 3)).1 h3).resolve_left hp.ne_one)

/-- If `p` is prime and `p ∣ 9` then `p = 3`. -/
theorem prime_eq_three_of_dvd_nine {p : ℕ} (hp : p.Prime) (h : p ∣ 9) : p = 3 :=
  prime_eq_of_dvd_prime_pow (q := 3) (e := 2) hp (by norm_num) (by simpa using h)

/-- If `p` is prime and `p ∣ 7` then `p = 7`. -/
theorem prime_eq_seven_of_dvd_seven {p : ℕ} (hp : p.Prime) (h : p ∣ 7) : p = 7 :=
  ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 h).resolve_left hp.ne_one

/-- If `p` is prime and `p ∣ 43` then `p = 43`. -/
theorem prime_eq_fortythree_of_dvd_fortythree {p : ℕ} (hp : p.Prime) (h : p ∣ 43) : p = 43 :=
  ((Nat.dvd_prime (by norm_num : Nat.Prime 43)).1 h).resolve_left hp.ne_one

/-- If `p` is prime and `p ∣ 49` then `p = 7`. -/
theorem prime_eq_seven_of_dvd_fortynine {p : ℕ} (hp : p.Prime) (h : p ∣ 49) : p = 7 :=
  prime_eq_of_dvd_prime_pow (q := 7) (e := 2) hp (by norm_num) (by simpa using h)

/-! ### `q = 5`: the multiplier `5 / 4` -/

/-- `8 ∣ n` and `5 ∤ n` imply `φ (5 * n / 4) = φ n`. -/
theorem totient_five_mul_div_four {n : ℕ} (hn : 0 < n) (h8 : 8 ∣ n) (h5 : ¬ 5 ∣ n) :
    (5 * n / 4).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h8
  have h5' : ¬ 5 ∣ 2 * t := by
    intro hcon
    exact h5 (by rw [show 8 * t = 4 * (2 * t) by ring]; exact dvd_mul_of_dvd_right hcon 4)
  have hdiv : 5 * (8 * t) / 4 = 5 * (2 * t) := by
    rw [show 5 * (8 * t) = 4 * (5 * (2 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 4)]
  have hkey : ∀ p, p.Prime → p ∣ 4 → p ∣ 2 * t := by
    intro p hp hpd
    rw [prime_eq_two_of_dvd_four hp hpd]
    exact dvd_mul_right 2 t
  calc (5 * (8 * t) / 4).totient = (5 * (2 * t)).totient := by rw [hdiv]
    _ = 4 * (2 * t).totient := Nat.totient_mul_of_prime_of_not_dvd (by norm_num) h5'
    _ = (4 * (2 * t)).totient :=
        (totient_mul_of_forall_prime_dvd (d := 4) (k := 2 * t) (by omega) hkey).symm
    _ = (8 * t).totient := by rw [show 4 * (2 * t) = 8 * t by ring]

/-- `8 ∣ n`, `5 ∤ n`: `m = 5 * n / 4` is a totient twin of `n`. -/
theorem twin_of_five_not_dvd {n : ℕ} (hn : 0 < n) (h8 : 8 ∣ n) (h5 : ¬ 5 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h8
  have hdiv : 5 * (8 * t) / 4 = 5 * (2 * t) := by
    rw [show 5 * (8 * t) = 4 * (5 * (2 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 4)]
  refine ⟨5 * (8 * t) / 4, ?_, ?_, totient_five_mul_div_four (n := 8 * t) (by omega) ⟨t, rfl⟩ h5⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-! ### `q = 13`: the multiplier `13 / 12` -/

/-- `72 ∣ n` (i.e. `8 ∣ n` and `9 ∣ n`) and `13 ∤ n` imply `φ (13 * n / 12) = φ n`. -/
theorem totient_thirteen_mul_div_twelve {n : ℕ} (hn : 0 < n) (h72 : 72 ∣ n)
    (h13 : ¬ 13 ∣ n) : (13 * n / 12).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h72
  have h13' : ¬ 13 ∣ 6 * t := by
    intro hcon
    exact h13 (by rw [show 72 * t = 12 * (6 * t) by ring]; exact dvd_mul_of_dvd_right hcon 12)
  have hdiv : 13 * (72 * t) / 12 = 13 * (6 * t) := by
    rw [show 13 * (72 * t) = 12 * (13 * (6 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 12)]
  have hkey : ∀ p, p.Prime → p ∣ 12 → p ∣ 6 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_three_of_dvd_twelve hp hpd with h2 | h3
    · rw [h2]; exact ⟨3 * t, by ring⟩
    · rw [h3]; exact ⟨2 * t, by ring⟩
  calc (13 * (72 * t) / 12).totient = (13 * (6 * t)).totient := by rw [hdiv]
    _ = 12 * (6 * t).totient := Nat.totient_mul_of_prime_of_not_dvd (by norm_num) h13'
    _ = (12 * (6 * t)).totient :=
        (totient_mul_of_forall_prime_dvd (d := 12) (k := 6 * t) (by omega) hkey).symm
    _ = (72 * t).totient := by rw [show 12 * (6 * t) = 72 * t by ring]

/-- `72 ∣ n` (i.e. `8 ∣ n` and `9 ∣ n`), `13 ∤ n`: `m = 13 * n / 12` is a totient twin. -/
theorem twin_of_thirteen_not_dvd {n : ℕ} (hn : 0 < n) (h72 : 72 ∣ n) (h13 : ¬ 13 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h72
  have hdiv : 13 * (72 * t) / 12 = 13 * (6 * t) := by
    rw [show 13 * (72 * t) = 12 * (13 * (6 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 12)]
  refine ⟨13 * (72 * t) / 12, ?_, ?_,
    totient_thirteen_mul_div_twelve (n := 72 * t) (by omega) ⟨t, rfl⟩ h13⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-! ### The same for `q = 19, 29, 37, 73, 127, 173, 197` -/

/-- `108 ∣ n` and `19 ∤ n` imply `φ (19 * n / 18) = φ n`. -/
theorem totient_nineteen_mul_div_eighteen {n : ℕ} (hn : 0 < n) (h108 : 108 ∣ n)
    (h19 : ¬ 19 ∣ n) : (19 * n / 18).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h108
  have h19' : ¬ 19 ∣ 6 * t := by
    intro hcon
    exact h19 (by rw [show 108 * t = 18 * (6 * t) by ring]; exact dvd_mul_of_dvd_right hcon 18)
  have hdiv : 19 * (108 * t) / 18 = 19 * (6 * t) := by
    rw [show 19 * (108 * t) = 18 * (19 * (6 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 18)]
  have hkey : ∀ p, p.Prime → p ∣ 18 → p ∣ 6 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 1) (m := 9) hp (by simpa using hpd) with h2 | h3
    · rw [h2]; exact ⟨3 * t, by ring⟩
    · rw [prime_eq_three_of_dvd_nine hp h3]; exact ⟨2 * t, by ring⟩
  calc (19 * (108 * t) / 18).totient = (19 * (6 * t)).totient := by rw [hdiv]
    _ = (18 * (6 * t)).totient :=
        totient_of_multiplier (q := 19) (d := 18) (k := 6 * t) (by norm_num) (by norm_num) h19' hkey (by omega)
    _ = (108 * t).totient := by rw [show 18 * (6 * t) = 108 * t by ring]

/-- `108 ∣ n` and `19 ∤ n`: `m = 19 * n / 18` is a totient twin of `n`. -/
theorem twin_of_nineteen_not_dvd {n : ℕ} (hn : 0 < n) (h108 : 108 ∣ n) (h19 : ¬ 19 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h108
  have hdiv : 19 * (108 * t) / 18 = 19 * (6 * t) := by
    rw [show 19 * (108 * t) = 18 * (19 * (6 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 18)]
  refine ⟨19 * (108 * t) / 18, ?_, ?_,
    totient_nineteen_mul_div_eighteen (n := 108 * t) (by omega) ⟨t, rfl⟩ h19⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `392 ∣ n` and `29 ∤ n` imply `φ (29 * n / 28) = φ n`. -/
theorem totient_twentynine_mul_div_twentyeight {n : ℕ} (hn : 0 < n) (h392 : 392 ∣ n)
    (h29 : ¬ 29 ∣ n) : (29 * n / 28).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h392
  have h29' : ¬ 29 ∣ 14 * t := by
    intro hcon
    exact h29 (by rw [show 392 * t = 28 * (14 * t) by ring]; exact dvd_mul_of_dvd_right hcon 28)
  have hdiv : 29 * (392 * t) / 28 = 29 * (14 * t) := by
    rw [show 29 * (392 * t) = 28 * (29 * (14 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 28)]
  have hkey : ∀ p, p.Prime → p ∣ 28 → p ∣ 14 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 2) (m := 7) hp (by simpa using hpd) with h2 | h7
    · rw [h2]; exact ⟨7 * t, by ring⟩
    · rw [prime_eq_seven_of_dvd_seven hp h7]; exact ⟨2 * t, by ring⟩
  calc (29 * (392 * t) / 28).totient = (29 * (14 * t)).totient := by rw [hdiv]
    _ = (28 * (14 * t)).totient :=
        totient_of_multiplier (q := 29) (d := 28) (k := 14 * t) (by norm_num) (by norm_num) h29' hkey (by omega)
    _ = (392 * t).totient := by rw [show 28 * (14 * t) = 392 * t by ring]

/-- `392 ∣ n` and `29 ∤ n`: `m = 29 * n / 28` is a totient twin of `n`. -/
theorem twin_of_twentynine_not_dvd {n : ℕ} (hn : 0 < n) (h392 : 392 ∣ n) (h29 : ¬ 29 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h392
  have hdiv : 29 * (392 * t) / 28 = 29 * (14 * t) := by
    rw [show 29 * (392 * t) = 28 * (29 * (14 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 28)]
  refine ⟨29 * (392 * t) / 28, ?_, ?_,
    totient_twentynine_mul_div_twentyeight (n := 392 * t) (by omega) ⟨t, rfl⟩ h29⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `216 ∣ n` and `37 ∤ n` imply `φ (37 * n / 36) = φ n`. -/
theorem totient_thirtyseven_mul_div_thirtysix {n : ℕ} (hn : 0 < n) (h216 : 216 ∣ n)
    (h37 : ¬ 37 ∣ n) : (37 * n / 36).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h216
  have h37' : ¬ 37 ∣ 6 * t := by
    intro hcon
    exact h37 (by rw [show 216 * t = 36 * (6 * t) by ring]; exact dvd_mul_of_dvd_right hcon 36)
  have hdiv : 37 * (216 * t) / 36 = 37 * (6 * t) := by
    rw [show 37 * (216 * t) = 36 * (37 * (6 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 36)]
  have hkey : ∀ p, p.Prime → p ∣ 36 → p ∣ 6 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 2) (m := 9) hp (by simpa using hpd) with h2 | h3
    · rw [h2]; exact ⟨3 * t, by ring⟩
    · rw [prime_eq_three_of_dvd_nine hp h3]; exact ⟨2 * t, by ring⟩
  calc (37 * (216 * t) / 36).totient = (37 * (6 * t)).totient := by rw [hdiv]
    _ = (36 * (6 * t)).totient :=
        totient_of_multiplier (q := 37) (d := 36) (k := 6 * t) (by norm_num) (by norm_num) h37' hkey (by omega)
    _ = (216 * t).totient := by rw [show 36 * (6 * t) = 216 * t by ring]

/-- `216 ∣ n` and `37 ∤ n`: `m = 37 * n / 36` is a totient twin of `n`. -/
theorem twin_of_thirtyseven_not_dvd {n : ℕ} (hn : 0 < n) (h216 : 216 ∣ n) (h37 : ¬ 37 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h216
  have hdiv : 37 * (216 * t) / 36 = 37 * (6 * t) := by
    rw [show 37 * (216 * t) = 36 * (37 * (6 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 36)]
  refine ⟨37 * (216 * t) / 36, ?_, ?_,
    totient_thirtyseven_mul_div_thirtysix (n := 216 * t) (by omega) ⟨t, rfl⟩ h37⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `432 ∣ n` and `73 ∤ n` imply `φ (73 * n / 72) = φ n`. -/
theorem totient_seventythree_mul_div_seventytwo {n : ℕ} (hn : 0 < n) (h432 : 432 ∣ n)
    (h73 : ¬ 73 ∣ n) : (73 * n / 72).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h432
  have h73' : ¬ 73 ∣ 6 * t := by
    intro hcon
    exact h73 (by rw [show 432 * t = 72 * (6 * t) by ring]; exact dvd_mul_of_dvd_right hcon 72)
  have hdiv : 73 * (432 * t) / 72 = 73 * (6 * t) := by
    rw [show 73 * (432 * t) = 72 * (73 * (6 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 72)]
  have hkey : ∀ p, p.Prime → p ∣ 72 → p ∣ 6 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 3) (m := 9) hp (by simpa using hpd) with h2 | h3
    · rw [h2]; exact ⟨3 * t, by ring⟩
    · rw [prime_eq_three_of_dvd_nine hp h3]; exact ⟨2 * t, by ring⟩
  calc (73 * (432 * t) / 72).totient = (73 * (6 * t)).totient := by rw [hdiv]
    _ = (72 * (6 * t)).totient :=
        totient_of_multiplier (q := 73) (d := 72) (k := 6 * t) (by norm_num) (by norm_num) h73' hkey (by omega)
    _ = (432 * t).totient := by rw [show 72 * (6 * t) = 432 * t by ring]

/-- `432 ∣ n` and `73 ∤ n`: `m = 73 * n / 72` is a totient twin of `n`. -/
theorem twin_of_seventythree_not_dvd {n : ℕ} (hn : 0 < n) (h432 : 432 ∣ n) (h73 : ¬ 73 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h432
  have hdiv : 73 * (432 * t) / 72 = 73 * (6 * t) := by
    rw [show 73 * (432 * t) = 72 * (73 * (6 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 72)]
  refine ⟨73 * (432 * t) / 72, ?_, ?_,
    totient_seventythree_mul_div_seventytwo (n := 432 * t) (by omega) ⟨t, rfl⟩ h73⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `5292 ∣ n` and `127 ∤ n` imply `φ (127 * n / 126) = φ n`. -/
theorem totient_onehundredtwentyseven_mul_div_onehundredtwentysix {n : ℕ} (hn : 0 < n)
    (h5292 : 5292 ∣ n) (h127 : ¬ 127 ∣ n) : (127 * n / 126).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h5292
  have h127' : ¬ 127 ∣ 42 * t := by
    intro hcon
    have h : 5292 * t = 126 * (42 * t) := by ring
    exact h127 (h ▸ dvd_mul_of_dvd_right hcon 126)
  have hdiv : 127 * (5292 * t) / 126 = 127 * (42 * t) := by
    rw [show 127 * (5292 * t) = 126 * (127 * (42 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 126)]
  have hkey : ∀ p, p.Prime → p ∣ 126 → p ∣ 42 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 1) (m := 63) hp (by simpa using hpd) with h2 | h63
    · rw [h2]; exact ⟨21 * t, by ring⟩
    · have h1 : p ∣ 9 ∨ p ∣ 7 := by
        have h' : p ∣ 9 * 7 := by simpa using h63
        exact (hp.dvd_mul).1 h'
      rcases h1 with h3 | h7
      · rw [prime_eq_three_of_dvd_nine hp h3]; exact ⟨14 * t, by ring⟩
      · rw [prime_eq_seven_of_dvd_seven hp h7]; exact ⟨6 * t, by ring⟩
  calc (127 * (5292 * t) / 126).totient = (127 * (42 * t)).totient := by rw [hdiv]
    _ = (126 * (42 * t)).totient :=
        totient_of_multiplier (q := 127) (d := 126) (k := 42 * t) (by norm_num) (by norm_num) h127' hkey (by omega)
    _ = (5292 * t).totient := by rw [show 126 * (42 * t) = 5292 * t by ring]

/-- `5292 ∣ n` and `127 ∤ n`: `m = 127 * n / 126` is a totient twin of `n`. -/
theorem twin_of_onehundredtwentyseven_not_dvd {n : ℕ} (hn : 0 < n) (h5292 : 5292 ∣ n)
    (h127 : ¬ 127 ∣ n) : ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h5292
  have hdiv : 127 * (5292 * t) / 126 = 127 * (42 * t) := by
    rw [show 127 * (5292 * t) = 126 * (127 * (42 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 126)]
  refine ⟨127 * (5292 * t) / 126, ?_, ?_,
    totient_onehundredtwentyseven_mul_div_onehundredtwentysix (n := 5292 * t) (by omega)
      ⟨t, rfl⟩ h127⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `14792 ∣ n` and `173 ∤ n` imply `φ (173 * n / 172) = φ n`. -/
theorem totient_onehundredseventythree_mul_div_onehundredseventytwo {n : ℕ} (hn : 0 < n)
    (h14792 : 14792 ∣ n) (h173 : ¬ 173 ∣ n) : (173 * n / 172).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h14792
  have h173' : ¬ 173 ∣ 86 * t := by
    intro hcon
    have h : 14792 * t = 172 * (86 * t) := by ring
    exact h173 (h ▸ dvd_mul_of_dvd_right hcon 172)
  have hdiv : 173 * (14792 * t) / 172 = 173 * (86 * t) := by
    rw [show 173 * (14792 * t) = 172 * (173 * (86 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 172)]
  have hkey : ∀ p, p.Prime → p ∣ 172 → p ∣ 86 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 2) (m := 43) hp (by simpa using hpd) with h2 | h43
    · rw [h2]; exact ⟨43 * t, by ring⟩
    · rw [prime_eq_fortythree_of_dvd_fortythree hp h43]; exact ⟨2 * t, by ring⟩
  calc (173 * (14792 * t) / 172).totient = (173 * (86 * t)).totient := by rw [hdiv]
    _ = (172 * (86 * t)).totient :=
        totient_of_multiplier (q := 173) (d := 172) (k := 86 * t) (by norm_num) (by norm_num) h173' hkey (by omega)
    _ = (14792 * t).totient := by rw [show 172 * (86 * t) = 14792 * t by ring]

/-- `14792 ∣ n` and `173 ∤ n`: `m = 173 * n / 172` is a totient twin of `n`. -/
theorem twin_of_onehundredseventythree_not_dvd {n : ℕ} (hn : 0 < n) (h14792 : 14792 ∣ n)
    (h173 : ¬ 173 ∣ n) : ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h14792
  have hdiv : 173 * (14792 * t) / 172 = 173 * (86 * t) := by
    rw [show 173 * (14792 * t) = 172 * (173 * (86 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 172)]
  refine ⟨173 * (14792 * t) / 172, ?_, ?_,
    totient_onehundredseventythree_mul_div_onehundredseventytwo (n := 14792 * t) (by omega)
      ⟨t, rfl⟩ h173⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `2744 ∣ n` and `197 ∤ n` imply `φ (197 * n / 196) = φ n`. -/
theorem totient_onehundredninetyseven_mul_div_onehundredninetysix {n : ℕ} (hn : 0 < n)
    (h2744 : 2744 ∣ n) (h197 : ¬ 197 ∣ n) : (197 * n / 196).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h2744
  have h197' : ¬ 197 ∣ 14 * t := by
    intro hcon
    have h : 2744 * t = 196 * (14 * t) := by ring
    exact h197 (h ▸ dvd_mul_of_dvd_right hcon 196)
  have hdiv : 197 * (2744 * t) / 196 = 197 * (14 * t) := by
    rw [show 197 * (2744 * t) = 196 * (197 * (14 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 196)]
  have hkey : ∀ p, p.Prime → p ∣ 196 → p ∣ 14 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 2) (m := 49) hp (by simpa using hpd) with h2 | h49
    · rw [h2]; exact ⟨7 * t, by ring⟩
    · rw [prime_eq_seven_of_dvd_fortynine hp h49]; exact ⟨2 * t, by ring⟩
  calc (197 * (2744 * t) / 196).totient = (197 * (14 * t)).totient := by rw [hdiv]
    _ = (196 * (14 * t)).totient :=
        totient_of_multiplier (q := 197) (d := 196) (k := 14 * t) (by norm_num) (by norm_num) h197' hkey (by omega)
    _ = (2744 * t).totient := by rw [show 196 * (14 * t) = 2744 * t by ring]

/-- `2744 ∣ n` and `197 ∤ n`: `m = 197 * n / 196` is a totient twin of `n`. -/
theorem twin_of_onehundredninetyseven_not_dvd {n : ℕ} (hn : 0 < n) (h2744 : 2744 ∣ n)
    (h197 : ¬ 197 ∣ n) : ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h2744
  have hdiv : 197 * (2744 * t) / 196 = 197 * (14 * t) := by
    rw [show 197 * (2744 * t) = 196 * (197 * (14 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 196)]
  refine ⟨197 * (2744 * t) / 196, ?_, ?_,
    totient_onehundredninetyseven_mul_div_onehundredninetysix (n := 2744 * t) (by omega)
      ⟨t, rfl⟩ h197⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-! ### The hard pattern: `5² ∣ n` and `13² ∣ n`

In the remaining pattern of `H2` both `5` and `13` divide `n` (hence `25 ∣ n`, `169 ∣ n`),
so `5 / 4` and `13 / 12` are unavailable.  The next primes whose `q - 1` is supported on
`{2, 3, 5, 7, 13, 43}` with all exponents strictly below the ones forced by the hypotheses
(`v₂ ≥ 3`, `v₃ ≥ 2`, `v₅ ≥ 2`, `v₇ ≥ 2`, `v₁₃ ≥ 2`, `v₄₃ ≥ 2`) are

`q = 11, 53, 79, 131, 157, 211` (with `q - 1 = 10, 52, 78, 130, 156, 210`),

and each of them is usable whenever `q ∤ n`.  The divisibility hypotheses below are
`d * rad d` again, and they are all implied by `2^3 * 3^2 * 5^2 * 7^2 * 13^2 * 43^2 ∣ n`.
-/

/-- `100 ∣ n` and `11 ∤ n` imply `φ (11 * n / 10) = φ n`. -/
theorem totient_eleven_mul_div_ten {n : ℕ} (hn : 0 < n) (h100 : 100 ∣ n) (h11 : ¬ 11 ∣ n) :
    (11 * n / 10).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h100
  have h11' : ¬ 11 ∣ 10 * t := by
    intro hcon
    have h : 100 * t = 10 * (10 * t) := by ring
    exact h11 (h ▸ dvd_mul_of_dvd_right hcon 10)
  have hdiv : 11 * (100 * t) / 10 = 11 * (10 * t) := by
    rw [show 11 * (100 * t) = 10 * (11 * (10 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 10)]
  have hkey : ∀ p, p.Prime → p ∣ 10 → p ∣ 10 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 1) (m := 5) hp
      (by simpa using hpd) with h2 | h5
    · rw [h2]; exact ⟨5 * t, by ring⟩
    · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 5) h5]; exact ⟨2 * t, by ring⟩
  calc (11 * (100 * t) / 10).totient = (11 * (10 * t)).totient := by rw [hdiv]
    _ = (10 * (10 * t)).totient :=
        totient_of_multiplier (q := 11) (d := 10) (k := 10 * t) (by norm_num) (by norm_num)
          h11' hkey (by omega)
    _ = (100 * t).totient := by rw [show 10 * (10 * t) = 100 * t by ring]

/-- `100 ∣ n` and `11 ∤ n`: `m = 11 * n / 10` is a totient twin of `n`. -/
theorem twin_of_eleven_not_dvd {n : ℕ} (hn : 0 < n) (h100 : 100 ∣ n) (h11 : ¬ 11 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h100
  have hdiv : 11 * (100 * t) / 10 = 11 * (10 * t) := by
    rw [show 11 * (100 * t) = 10 * (11 * (10 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 10)]
  refine ⟨11 * (100 * t) / 10, ?_, ?_,
    totient_eleven_mul_div_ten (n := 100 * t) (by omega) ⟨t, rfl⟩ h11⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `1352 ∣ n` and `53 ∤ n` imply `φ (53 * n / 52) = φ n`. -/
theorem totient_fiftythree_mul_div_fiftytwo {n : ℕ} (hn : 0 < n) (h1352 : 1352 ∣ n)
    (h53 : ¬ 53 ∣ n) : (53 * n / 52).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h1352
  have h53' : ¬ 53 ∣ 26 * t := by
    intro hcon
    have h : 1352 * t = 52 * (26 * t) := by ring
    exact h53 (h ▸ dvd_mul_of_dvd_right hcon 52)
  have hdiv : 53 * (1352 * t) / 52 = 53 * (26 * t) := by
    rw [show 53 * (1352 * t) = 52 * (53 * (26 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 52)]
  have hkey : ∀ p, p.Prime → p ∣ 52 → p ∣ 26 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 2) (m := 13) hp
      (by simpa using hpd) with h2 | h13
    · rw [h2]; exact ⟨13 * t, by ring⟩
    · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 13) h13]; exact ⟨2 * t, by ring⟩
  calc (53 * (1352 * t) / 52).totient = (53 * (26 * t)).totient := by rw [hdiv]
    _ = (52 * (26 * t)).totient :=
        totient_of_multiplier (q := 53) (d := 52) (k := 26 * t) (by norm_num) (by norm_num)
          h53' hkey (by omega)
    _ = (1352 * t).totient := by rw [show 52 * (26 * t) = 1352 * t by ring]

/-- `1352 ∣ n` and `53 ∤ n`: `m = 53 * n / 52` is a totient twin of `n`. -/
theorem twin_of_fiftythree_not_dvd {n : ℕ} (hn : 0 < n) (h1352 : 1352 ∣ n) (h53 : ¬ 53 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h1352
  have hdiv : 53 * (1352 * t) / 52 = 53 * (26 * t) := by
    rw [show 53 * (1352 * t) = 52 * (53 * (26 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 52)]
  refine ⟨53 * (1352 * t) / 52, ?_, ?_,
    totient_fiftythree_mul_div_fiftytwo (n := 1352 * t) (by omega) ⟨t, rfl⟩ h53⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `6084 ∣ n` and `79 ∤ n` imply `φ (79 * n / 78) = φ n`. -/
theorem totient_seventynine_mul_div_seventyeight {n : ℕ} (hn : 0 < n) (h6084 : 6084 ∣ n)
    (h79 : ¬ 79 ∣ n) : (79 * n / 78).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h6084
  have h79' : ¬ 79 ∣ 78 * t := by
    intro hcon
    have h : 6084 * t = 78 * (78 * t) := by ring
    exact h79 (h ▸ dvd_mul_of_dvd_right hcon 78)
  have hdiv : 79 * (6084 * t) / 78 = 79 * (78 * t) := by
    rw [show 79 * (6084 * t) = 78 * (79 * (78 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 78)]
  have hkey : ∀ p, p.Prime → p ∣ 78 → p ∣ 78 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 1) (m := 39) hp
      (by simpa using hpd) with h2 | h39
    · rw [h2]; exact ⟨39 * t, by ring⟩
    · have h1 : p ∣ 3 ∨ p ∣ 13 := by
        have h' : p ∣ 3 * 13 := by simpa using h39
        exact (hp.dvd_mul).1 h'
      rcases h1 with h3 | h13
      · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 3) h3]; exact ⟨26 * t, by ring⟩
      · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 13) h13]; exact ⟨6 * t, by ring⟩
  calc (79 * (6084 * t) / 78).totient = (79 * (78 * t)).totient := by rw [hdiv]
    _ = (78 * (78 * t)).totient :=
        totient_of_multiplier (q := 79) (d := 78) (k := 78 * t) (by norm_num) (by norm_num)
          h79' hkey (by omega)
    _ = (6084 * t).totient := by rw [show 78 * (78 * t) = 6084 * t by ring]

/-- `6084 ∣ n` and `79 ∤ n`: `m = 79 * n / 78` is a totient twin of `n`. -/
theorem twin_of_seventynine_not_dvd {n : ℕ} (hn : 0 < n) (h6084 : 6084 ∣ n) (h79 : ¬ 79 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h6084
  have hdiv : 79 * (6084 * t) / 78 = 79 * (78 * t) := by
    rw [show 79 * (6084 * t) = 78 * (79 * (78 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 78)]
  refine ⟨79 * (6084 * t) / 78, ?_, ?_,
    totient_seventynine_mul_div_seventyeight (n := 6084 * t) (by omega) ⟨t, rfl⟩ h79⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `16900 ∣ n` and `131 ∤ n` imply `φ (131 * n / 130) = φ n`. -/
theorem totient_onehundredthirtyone_mul_div_onehundredthirty {n : ℕ} (hn : 0 < n)
    (h16900 : 16900 ∣ n) (h131 : ¬ 131 ∣ n) : (131 * n / 130).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h16900
  have h131' : ¬ 131 ∣ 130 * t := by
    intro hcon
    have h : 16900 * t = 130 * (130 * t) := by ring
    exact h131 (h ▸ dvd_mul_of_dvd_right hcon 130)
  have hdiv : 131 * (16900 * t) / 130 = 131 * (130 * t) := by
    rw [show 131 * (16900 * t) = 130 * (131 * (130 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 130)]
  have hkey : ∀ p, p.Prime → p ∣ 130 → p ∣ 130 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 1) (m := 65) hp
      (by simpa using hpd) with h2 | h65
    · rw [h2]; exact ⟨65 * t, by ring⟩
    · have h1 : p ∣ 5 ∨ p ∣ 13 := by
        have h' : p ∣ 5 * 13 := by simpa using h65
        exact (hp.dvd_mul).1 h'
      rcases h1 with h5 | h13
      · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 5) h5]; exact ⟨26 * t, by ring⟩
      · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 13) h13]; exact ⟨10 * t, by ring⟩
  calc (131 * (16900 * t) / 130).totient = (131 * (130 * t)).totient := by rw [hdiv]
    _ = (130 * (130 * t)).totient :=
        totient_of_multiplier (q := 131) (d := 130) (k := 130 * t) (by norm_num) (by norm_num)
          h131' hkey (by omega)
    _ = (16900 * t).totient := by rw [show 130 * (130 * t) = 16900 * t by ring]

/-- `16900 ∣ n` and `131 ∤ n`: `m = 131 * n / 130` is a totient twin of `n`. -/
theorem twin_of_onehundredthirtyone_not_dvd {n : ℕ} (hn : 0 < n) (h16900 : 16900 ∣ n)
    (h131 : ¬ 131 ∣ n) : ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h16900
  have hdiv : 131 * (16900 * t) / 130 = 131 * (130 * t) := by
    rw [show 131 * (16900 * t) = 130 * (131 * (130 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 130)]
  refine ⟨131 * (16900 * t) / 130, ?_, ?_,
    totient_onehundredthirtyone_mul_div_onehundredthirty (n := 16900 * t) (by omega)
      ⟨t, rfl⟩ h131⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `12168 ∣ n` and `157 ∤ n` imply `φ (157 * n / 156) = φ n`. -/
theorem totient_onehundredfiftyseven_mul_div_onehundredfiftysix {n : ℕ} (hn : 0 < n)
    (h12168 : 12168 ∣ n) (h157 : ¬ 157 ∣ n) : (157 * n / 156).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h12168
  have h157' : ¬ 157 ∣ 78 * t := by
    intro hcon
    have h : 12168 * t = 156 * (78 * t) := by ring
    exact h157 (h ▸ dvd_mul_of_dvd_right hcon 156)
  have hdiv : 157 * (12168 * t) / 156 = 157 * (78 * t) := by
    rw [show 157 * (12168 * t) = 156 * (157 * (78 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 156)]
  have hkey : ∀ p, p.Prime → p ∣ 156 → p ∣ 78 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 2) (m := 39) hp
      (by simpa using hpd) with h2 | h39
    · rw [h2]; exact ⟨39 * t, by ring⟩
    · have h1 : p ∣ 3 ∨ p ∣ 13 := by
        have h' : p ∣ 3 * 13 := by simpa using h39
        exact (hp.dvd_mul).1 h'
      rcases h1 with h3 | h13
      · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 3) h3]; exact ⟨26 * t, by ring⟩
      · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 13) h13]; exact ⟨6 * t, by ring⟩
  calc (157 * (12168 * t) / 156).totient = (157 * (78 * t)).totient := by rw [hdiv]
    _ = (156 * (78 * t)).totient :=
        totient_of_multiplier (q := 157) (d := 156) (k := 78 * t) (by norm_num) (by norm_num)
          h157' hkey (by omega)
    _ = (12168 * t).totient := by rw [show 156 * (78 * t) = 12168 * t by ring]

/-- `12168 ∣ n` and `157 ∤ n`: `m = 157 * n / 156` is a totient twin of `n`. -/
theorem twin_of_onehundredfiftyseven_not_dvd {n : ℕ} (hn : 0 < n) (h12168 : 12168 ∣ n)
    (h157 : ¬ 157 ∣ n) : ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h12168
  have hdiv : 157 * (12168 * t) / 156 = 157 * (78 * t) := by
    rw [show 157 * (12168 * t) = 156 * (157 * (78 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 156)]
  refine ⟨157 * (12168 * t) / 156, ?_, ?_,
    totient_onehundredfiftyseven_mul_div_onehundredfiftysix (n := 12168 * t) (by omega)
      ⟨t, rfl⟩ h157⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `44100 ∣ n` and `211 ∤ n` imply `φ (211 * n / 210) = φ n`. -/
theorem totient_twohundredeleven_mul_div_twohundredten {n : ℕ} (hn : 0 < n)
    (h44100 : 44100 ∣ n) (h211 : ¬ 211 ∣ n) : (211 * n / 210).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h44100
  have h211' : ¬ 211 ∣ 210 * t := by
    intro hcon
    have h : 44100 * t = 210 * (210 * t) := by ring
    exact h211 (h ▸ dvd_mul_of_dvd_right hcon 210)
  have hdiv : 211 * (44100 * t) / 210 = 211 * (210 * t) := by
    rw [show 211 * (44100 * t) = 210 * (211 * (210 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 210)]
  have hkey : ∀ p, p.Prime → p ∣ 210 → p ∣ 210 * t := by
    intro p hp hpd
    rcases prime_eq_two_or_dvd_of_dvd_two_pow_mul (p := p) (a := 1) (m := 105) hp
      (by simpa using hpd) with h2 | h105
    · rw [h2]; exact ⟨105 * t, by ring⟩
    · have h1 : p ∣ 3 ∨ p ∣ 35 := by
        have h' : p ∣ 3 * 35 := by simpa using h105
        exact (hp.dvd_mul).1 h'
      rcases h1 with h3 | h35
      · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 3) h3]; exact ⟨70 * t, by ring⟩
      · have h2' : p ∣ 5 ∨ p ∣ 7 := by
          have h' : p ∣ 5 * 7 := by simpa using h35
          exact (hp.dvd_mul).1 h'
        rcases h2' with h5 | h7
        · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 5) h5]; exact ⟨42 * t, by ring⟩
        · rw [prime_eq_of_dvd_prime hp (by norm_num : Nat.Prime 7) h7]; exact ⟨30 * t, by ring⟩
  calc (211 * (44100 * t) / 210).totient = (211 * (210 * t)).totient := by rw [hdiv]
    _ = (210 * (210 * t)).totient :=
        totient_of_multiplier (q := 211) (d := 210) (k := 210 * t) (by norm_num) (by norm_num)
          h211' hkey (by omega)
    _ = (44100 * t).totient := by rw [show 210 * (210 * t) = 44100 * t by ring]

/-- `44100 ∣ n` and `211 ∤ n`: `m = 211 * n / 210` is a totient twin of `n`. -/
theorem twin_of_twohundredeleven_not_dvd {n : ℕ} (hn : 0 < n) (h44100 : 44100 ∣ n)
    (h211 : ¬ 211 ∣ n) : ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h44100
  have hdiv : 211 * (44100 * t) / 210 = 211 * (210 * t) := by
    rw [show 211 * (44100 * t) = 210 * (211 * (210 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 210)]
  refine ⟨211 * (44100 * t) / 210, ?_, ?_,
    totient_twohundredeleven_mul_div_twohundredten (n := 44100 * t) (by omega)
      ⟨t, rfl⟩ h211⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-! ### Extension: `H2` reduces to the case "all eleven listed primes divide `n`"

Under `H2`'s hypotheses (`1806 ^ 2 ∣ n`, `8 ∣ n`, and `p ∣ n → p ^ 2 ∣ n` for the 16
listed primes) the only primes `q` of the harvest that are *not* always applicable are the
eight `5, 13, 11, 53, 79, 131, 157, 211`; every one of them is applicable as soon as it does
not divide `n`.  Hence `H2` follows from its remaining case "all eleven of `5, 13, 29, 173,
3613, 11, 53, 79, 131, 157, 211` divide `n`", which is in turn obtained below from the
thirteen-prime case by adding `59` and `347`.

Divisibility bookkeeping (all `S = (q - 1) * rad (q - 1)`):

| q | m | S | source of `S ∣ n` |
|---|---|---|---|
| 5  | 5n/4   | 8      | `h8` |
| 13 | 13n/12 | 72     | `8 ∣ n`, `9 ∣ n` (from `1806 ^ 2 = 2^2·3^2·7^2·43^2`) |
| 11 | 11n/10 | 100    | `4 ∣ n`, `25 ∣ n` (`hsq` at `5`, using `5 ∣ n`) |
| 53 | 53n/52 | 1352   | `8 ∣ n`, `169 ∣ n` (`hsq` at `13`) |
| 79 | 79n/78 | 6084   | `4 ∣ n`, `9 ∣ n`, `169 ∣ n` |
| 131 | 131n/130 | 16900 | `4 ∣ n`, `25 ∣ n`, `169 ∣ n` |
| 157 | 157n/156 | 12168 | `8 ∣ n`, `9 ∣ n`, `169 ∣ n` |
| 211 | 211n/210 | 44100 | `4 ∣ n`, `9 ∣ n`, `25 ∣ n`, `49 ∣ n` |
-/

/-- `9 ∣ n` follows from `1806 ^ 2 ∣ n`, since `1806 = 2 * 3 * 7 * 43`. -/
theorem nine_dvd_of_sq_1806 {n : ℕ} (h : 1806 ^ 2 ∣ n) : 9 ∣ n :=
  (by norm_num : (9 : ℕ) ∣ 1806 ^ 2).trans h

/-- `49 ∣ n` follows from `1806 ^ 2 ∣ n`. -/
theorem fortynine_dvd_of_sq_1806 {n : ℕ} (h : 1806 ^ 2 ∣ n) : 49 ∣ n :=
  (by norm_num : (49 : ℕ) ∣ 1806 ^ 2).trans h

/-- `4 ∣ n` follows from `8 ∣ n`. -/
theorem four_dvd_of_eight_dvd {n : ℕ} (h : 8 ∣ n) : 4 ∣ n :=
  (by norm_num : (4 : ℕ) ∣ 8).trans h

/-- `1849 = 43 ^ 2` divides `n` when `1806 ^ 2 ∣ n`. -/
theorem onethousandeighhundredfortynine_dvd_of_sq_1806 {n : ℕ} (h : 1806 ^ 2 ∣ n) : 1849 ∣ n :=
  (by norm_num : (1849 : ℕ) ∣ 1806 ^ 2).trans h


theorem md1849_dvd_of_sq_1806 {n : ℕ} (h : 1806 ^ 2 ∣ n) : 1849 ∣ n :=
  (by norm_num : (1849 : ℕ) ∣ 1806 ^ 2).trans h

/-- `6523272 = 8 * 9 * 49 * 1849` divides `n` under `H2`'s hypotheses. -/
theorem G_dvd (n : ℕ) (h1806 : 1806 ^ 2 ∣ n) (h8 : 8 ∣ n) : 6523272 ∣ n := by
  have h9 : 9 ∣ n := nine_dvd_of_sq_1806 h1806
  have h49 : 49 ∣ n := fortynine_dvd_of_sq_1806 h1806
  have h1849 : 1849 ∣ n := md1849_dvd_of_sq_1806 h1806
  have h72 : 72 ∣ n := by
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 8) (n := 9) (by decide) h8 h9
    simpa using this
  have h90601 : 90601 ∣ n := by
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 49) (n := 1849) (by decide) h49 h1849
    simpa using this
  have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 72) (n := 90601) (by decide) h72 h90601
  simpa using this

/-- `6523272 ∣ n` and `3613 ∤ n` imply `φ (3613 * n / 3612) = φ n`. -/
theorem totient_3613_mul_div_3612 {n : ℕ} (hn : 0 < n) (hG : 6523272 ∣ n) (h : ¬ 3613 ∣ n) :
    (3613 * n / 3612).totient = n.totient := by
  obtain ⟨t, rfl⟩ := hG
  have hdiv : 3613 * (6523272 * t) / 3612 = 3613 * (1806 * t) := by
    rw [show 3613 * (6523272 * t) = 3612 * (3613 * (1806 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 3612)]
  have hq : ¬ 3613 ∣ 1806 * t := by
    intro hcon
    refine h ?_
    rw [show (6523272 : ℕ) * t = 3612 * (1806 * t) by ring]
    exact dvd_mul_of_dvd_right hcon 3612
  have hkey : ∀ p, p.Prime → p ∣ 3612 → p ∣ 1806 * t := by
    intro p hp hpd
    have h2 : (3612 : ℕ) = 2 * 1806 := by norm_num
    rw [h2] at hpd
    have hp1806 : p ∣ 1806 := by
      rcases (Nat.Prime.dvd_mul hp).mp hpd with hh | hh
      · have hp2 : p = 2 := prime_eq_of_dvd_prime hp Nat.prime_two hh
        rw [hp2]; norm_num
      · exact hh
    exact dvd_mul_of_dvd_left hp1806 t
  calc (3613 * (6523272 * t) / 3612).totient = (3613 * (1806 * t)).totient := by rw [hdiv]
    _ = (3612 * (1806 * t)).totient :=
        totient_of_multiplier (q := 3613) (d := 3612) (k := 1806 * t) (by norm_num) (by norm_num) hq hkey (by omega)
    _ = (6523272 * t).totient := by rw [show 3612 * (1806 * t) = 6523272 * t by ring]

/-- `6523272 ∣ n` and `3613 ∤ n`: `m = 3613 * n / 3612` is a totient twin of `n`. -/
theorem twin_of_3613_not_dvd {n : ℕ} (hn : 0 < n) (hG : 6523272 ∣ n) (h3613 : ¬ 3613 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := hG
  have hdiv : 3613 * (6523272 * t) / 3612 = 3613 * (1806 * t) := by
    rw [show 3613 * (6523272 * t) = 3612 * (3613 * (1806 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 3612)]
  refine ⟨3613 * (6523272 * t) / 3612, ?_, ?_,
    totient_3613_mul_div_3612 (n := 6523272 * t) (by omega) ⟨t, rfl⟩ h3613⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `3364 = 58 ^ 2`; `3364 ∣ n` and `59 ∤ n` ⇒ `φ (59 * n / 58) = φ n`. -/
theorem totient_fiftynine_mul_div_fiftyeight {n : ℕ} (hn : 0 < n) (h3364 : 3364 ∣ n)
    (h : ¬ 59 ∣ n) : (59 * n / 58).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h3364
  have hdiv : 59 * (3364 * t) / 58 = 59 * (58 * t) := by
    rw [show 59 * (3364 * t) = 58 * (59 * (58 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 58)]
  have hq : ¬ 59 ∣ 58 * t := by
    intro hcon
    refine h ?_
    rw [show (3364 : ℕ) * t = 58 * (58 * t) by ring]
    exact dvd_mul_of_dvd_right hcon 58
  have hkey : ∀ p, p.Prime → p ∣ 58 → p ∣ 58 * t := fun p _ hp => dvd_mul_of_dvd_left hp t
  calc (59 * (3364 * t) / 58).totient = (59 * (58 * t)).totient := by rw [hdiv]
    _ = (58 * (58 * t)).totient :=
        totient_of_multiplier (q := 59) (d := 58) (k := 58 * t) (by norm_num) (by norm_num) hq hkey (by omega)
    _ = (3364 * t).totient := by rw [show 58 * (58 * t) = 3364 * t by ring]

/-- `3364 ∣ n` and `59 ∤ n`: `m = 59 * n / 58` is a totient twin of `n`. -/
theorem twin_of_fiftynine_not_dvd {n : ℕ} (hn : 0 < n) (h3364 : 3364 ∣ n) (h59 : ¬ 59 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h3364
  have hdiv : 59 * (3364 * t) / 58 = 59 * (58 * t) := by
    rw [show 59 * (3364 * t) = 58 * (59 * (58 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 58)]
  refine ⟨59 * (3364 * t) / 58, ?_, ?_,
    totient_fiftynine_mul_div_fiftyeight (n := 3364 * t) (by omega) ⟨t, rfl⟩ h59⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega

/-- `119716 = 346 ^ 2 ∣ n` and `347 ∤ n` ⇒ `φ (347 * n / 346) = φ n`. -/
theorem totient_threehundredfortyseven_mul_div_threehundredfortysix {n : ℕ} (hn : 0 < n)
    (h119716 : 119716 ∣ n) (h : ¬ 347 ∣ n) : (347 * n / 346).totient = n.totient := by
  obtain ⟨t, rfl⟩ := h119716
  have hdiv : 347 * (119716 * t) / 346 = 347 * (346 * t) := by
    rw [show 347 * (119716 * t) = 346 * (347 * (346 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 346)]
  have hq : ¬ 347 ∣ 346 * t := by
    intro hcon
    refine h ?_
    rw [show (119716 : ℕ) * t = 346 * (346 * t) by ring]
    exact dvd_mul_of_dvd_right hcon 346
  have hkey : ∀ p, p.Prime → p ∣ 346 → p ∣ 346 * t := fun p _ hp => dvd_mul_of_dvd_left hp t
  calc (347 * (119716 * t) / 346).totient = (347 * (346 * t)).totient := by rw [hdiv]
    _ = (346 * (346 * t)).totient :=
        totient_of_multiplier (q := 347) (d := 346) (k := 346 * t) (by norm_num) (by norm_num) hq hkey (by omega)
    _ = (119716 * t).totient := by rw [show 346 * (346 * t) = 119716 * t by ring]

/-- `119716 ∣ n` and `347 ∤ n`: `m = 347 * n / 346` is a totient twin of `n`. -/
theorem twin_of_threehundredfortyseven_not_dvd {n : ℕ} (hn : 0 < n) (h119716 : 119716 ∣ n)
    (h347 : ¬ 347 ∣ n) : ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  obtain ⟨t, rfl⟩ := h119716
  have hdiv : 347 * (119716 * t) / 346 = 347 * (346 * t) := by
    rw [show 347 * (119716 * t) = 346 * (347 * (346 * t)) by ring,
      Nat.mul_div_right _ (by norm_num : 0 < 346)]
  refine ⟨347 * (119716 * t) / 346, ?_, ?_,
    totient_threehundredfortyseven_mul_div_threehundredfortysix (n := 119716 * t) (by omega) ⟨t, rfl⟩ h347⟩
  · rw [hdiv]; ring_nf; omega
  · rw [hdiv]; ring_nf; omega


/-- Under `H2`'s hypotheses, if not all of `5, 13, 29, 173, 3613, 11, 53, 79, 131, 157, 211` divide `n`,
then `n` has a totient twin `m ≠ n` with `m ≤ 2 * n`.  In other words `H2` reduces to the
single case in which all eleven of those primes divide `n`. -/
theorem twin_of_some_prime_not_dvd (n : ℕ) (hn : 0 < n) (h1806 : 1806 ^ 2 ∣ n) (h8 : 8 ∣ n)
    (hsq : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] :
      List ℕ), p ∣ n → p ^ 2 ∣ n)
    (hnot : ¬ 5 ∣ n ∨ ¬ 13 ∣ n ∨ ¬ 29 ∣ n ∨ ¬ 173 ∣ n ∨ ¬ 3613 ∣ n ∨ ¬ 11 ∣ n ∨ ¬ 53 ∣ n ∨
      ¬ 79 ∣ n ∨ ¬ 131 ∣ n ∨ ¬ 157 ∣ n ∨ ¬ 211 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  have h4 : 4 ∣ n := four_dvd_of_eight_dvd h8
  have h9 : 9 ∣ n := nine_dvd_of_sq_1806 h1806
  have h49 : 49 ∣ n := fortynine_dvd_of_sq_1806 h1806
  have h1849 : 1849 ∣ n := md1849_dvd_of_sq_1806 h1806
  have hG : 6523272 ∣ n := G_dvd n h1806 h8
  have h392 : 392 ∣ n := by
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 8) (n := 49) (by decide) h8 h49
    simpa using this
  have h14792 : 14792 ∣ n := by
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 8) (n := 1849) (by decide) h8 h1849
    simpa using this
  -- `72 = 8 * 9`
  have h72 : 72 ∣ n := by
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 8) (n := 9) (by decide) h8 h9
    simpa using this
  by_cases h5 : 5 ∣ n
  · by_cases h13 : 13 ∣ n
    · -- the hard pattern: `5 ^ 2 ∣ n` and `13 ^ 2 ∣ n`, so all of the remaining primes apply
      have h25 : 25 ∣ n := by
        have := hsq 5 (by simp) h5
        simpa using this
      have h169 : 169 ∣ n := by
        have := hsq 13 (by simp) h13
        simpa using this
      have h36 : 36 ∣ n := by
        have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 4) (n := 9) (by decide) h4 h9
        simpa using this
      have h100 : 100 ∣ n := by
        have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 4) (n := 25) (by decide) h4 h25
        simpa using this
      have h1352 : 1352 ∣ n := by
        have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 8) (n := 169) (by decide) h8 h169
        simpa using this
      have h6084 : 6084 ∣ n := by
        have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 36) (n := 169) (by decide) h36 h169
        simpa using this
      have h16900 : 16900 ∣ n := by
        have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 100) (n := 169) (by decide) h100 h169
        simpa using this
      have h12168 : 12168 ∣ n := by
        have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 72) (n := 169) (by decide) h72 h169
        simpa using this
      have h900 : 900 ∣ n := by
        have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 36) (n := 25) (by decide) h36 h25
        simpa using this
      have h44100 : 44100 ∣ n := by
        have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 900) (n := 49) (by decide) h900 h49
        simpa using this
      rcases hnot with h | h | h | h | h | h | h | h | h | h | h
      · exact absurd h5 h
      · exact absurd h13 h
      · exact twin_of_twentynine_not_dvd hn h392 h
      · exact twin_of_onehundredseventythree_not_dvd hn h14792 h
      · exact twin_of_3613_not_dvd hn hG h
      · exact twin_of_eleven_not_dvd hn h100 h
      · exact twin_of_fiftythree_not_dvd hn h1352 h
      · exact twin_of_seventynine_not_dvd hn h6084 h
      · exact twin_of_onehundredthirtyone_not_dvd hn h16900 h
      · exact twin_of_onehundredfiftyseven_not_dvd hn h12168 h
      · exact twin_of_twohundredeleven_not_dvd hn h44100 h
    · -- `13 ∤ n`: only `72 ∣ n` is needed
      exact twin_of_thirteen_not_dvd hn h72 h13
  · -- `5 ∤ n`: only `8 ∣ n` is needed
    exact twin_of_five_not_dvd hn h8 h5

/-- `H2` (`oeis-a074987.R1.H1.R1.H2`) follows from its case "all eleven of
`5, 13, 29, 173, 3613, 11, 53, 79, 131, 157, 211` divide `n`": given that remaining case, `H2` holds. -/
theorem H2_of_all_eleven_dvd
    (h : ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
      (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] :
        List ℕ), p ∣ n → p ^ 2 ∣ n) →
      (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 11 ∣ n ∧ 53 ∣ n ∧ 79 ∣ n ∧
        131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n) →
      ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient) :
    ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
      (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] :
        List ℕ), p ∣ n → p ^ 2 ∣ n) →
      ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  intro n hn h1806 h8 hsq
  by_cases hall : (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 11 ∣ n ∧ 53 ∣ n ∧ 79 ∣ n ∧
      131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n)
  · exact h n hn h1806 h8 hsq hall
  · push_neg at hall
    exact twin_of_some_prime_not_dvd n hn h1806 h8 hsq (by tauto)

/-- Under `H2`'s hypotheses: if all eleven of `5, 13, 29, 173, 3613, 11, 53, 79, 131, 157, 211`
divide `n`, but `59 ∤ n` or `347 ∤ n`, then `n` has a totient twin. -/
theorem twin_of_thirteen_case (n : ℕ) (hn : 0 < n) (h1806 : 1806 ^ 2 ∣ n) (h8 : 8 ∣ n)
    (hsq : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] :
      List ℕ), p ∣ n → p ^ 2 ∣ n)
    (hall : 5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 11 ∣ n ∧ 53 ∣ n ∧ 79 ∣ n ∧
      131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n)
    (h : ¬ 59 ∣ n ∨ ¬ 347 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  have h4 : 4 ∣ n := four_dvd_of_eight_dvd h8
  have h841 : 841 ∣ n := by
    have := hsq 29 (by simp) hall.2.2.1
    simpa using this
  have h29929 : 29929 ∣ n := by
    have := hsq 173 (by simp) hall.2.2.2.1
    simpa using this
  have h3364 : 3364 ∣ n := by
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 4) (n := 841) (by decide) h4 h841
    simpa using this
  have h119716 : 119716 ∣ n := by
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 4) (n := 29929) (by decide) h4 h29929
    simpa using this
  rcases h with h59 | h347
  · exact twin_of_fiftynine_not_dvd hn h3364 h59
  · exact twin_of_threehundredfortyseven_not_dvd hn h119716 h347

/-- `H2` follows from its case "all thirteen of `5, 13, 29, 173, 3613, 59, 347, 11, 53, 79, 131,
157, 211` divide `n`": given that remaining case, `H2` holds. -/
theorem H2_of_all_thirteen_dvd
    (h : ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
      (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] :
        List ℕ), p ∣ n → p ^ 2 ∣ n) →
      (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 59 ∣ n ∧ 347 ∣ n ∧ 11 ∣ n ∧ 53 ∣ n ∧
        79 ∣ n ∧ 131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n) →
      ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient) :
    ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
      (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] :
        List ℕ), p ∣ n → p ^ 2 ∣ n) →
      ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ m.totient = n.totient := by
  intro n hn h1806 h8 hsq
  by_cases h11 : (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 11 ∣ n ∧ 53 ∣ n ∧ 79 ∣ n ∧
      131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n)
  · by_cases h59 : 59 ∣ n
    · by_cases h347 : 347 ∣ n
      · exact h n hn h1806 h8 hsq ⟨h11.1, h11.2.1, h11.2.2.1, h11.2.2.2.1, h11.2.2.2.2.1,
          h59, h347, h11.2.2.2.2.2.1, h11.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.1,
          h11.2.2.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.2.2.2⟩
      · exact twin_of_thirteen_case n hn h1806 h8 hsq h11 (Or.inr h347)
    · exact twin_of_thirteen_case n hn h1806 h8 hsq h11 (Or.inl h59)
  · have hnot : ¬ 5 ∣ n ∨ ¬ 13 ∣ n ∨ ¬ 29 ∣ n ∨ ¬ 173 ∣ n ∨ ¬ 3613 ∣ n ∨ ¬ 11 ∣ n ∨
        ¬ 53 ∣ n ∨ ¬ 79 ∣ n ∨ ¬ 131 ∣ n ∨ ¬ 157 ∣ n ∨ ¬ 211 ∣ n := by
      by_contra hc
      exact h11 (by tauto)
    exact twin_of_some_prime_not_dvd n hn h1806 h8 hsq hnot



/-- The complement of the thirteen-prime residual (an infinite case family): if not all of
`5, 13, 29, 173, 3613, 59, 347, 11, 53, 79, 131, 157, 211` divide `n`, then `n` has a twin. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ n → p ^ 2 ∣ n) →
    ¬ (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 59 ∣ n ∧ 347 ∣ n ∧ 11 ∣ n ∧
      53 ∣ n ∧ 79 ∣ n ∧ 131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n) →
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- The one remaining pattern of the step: all thirteen of
`5, 13, 29, 173, 3613, 59, 347, 11, 53, 79, 131, 157, 211` divide `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ n → p ^ 2 ∣ n) →
    (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 59 ∣ n ∧ 347 ∣ n ∧ 11 ∣ n ∧
      53 ∣ n ∧ 79 ∣ n ∧ 131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n) →
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- `H1` is proved in this file: the complement case is an infinite family of divisor patterns,
each handled by an explicit totient twin (see the lemmas above). -/
theorem H1_proved : H1 := by
  intro n hn h1806 h8 hsq hnot
  by_cases h11 : (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 11 ∣ n ∧ 53 ∣ n ∧ 79 ∣ n ∧
      131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n)
  · by_cases h59 : 59 ∣ n
    · by_cases h347 : 347 ∣ n
      · exact absurd ⟨h11.1, h11.2.1, h11.2.2.1, h11.2.2.2.1, h11.2.2.2.2.1, h59, h347,
          h11.2.2.2.2.2.1, h11.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.1,
          h11.2.2.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.2.2.1,
          h11.2.2.2.2.2.2.2.2.2.2⟩ hnot
      · exact twin_of_thirteen_case n hn h1806 h8 hsq h11 (Or.inr h347)
    · exact twin_of_thirteen_case n hn h1806 h8 hsq h11 (Or.inl h59)
  · push_neg at h11
    exact twin_of_some_prime_not_dvd n hn h1806 h8 hsq (by tauto)

theorem main : H1 → H2 → OMA.R_oeis_a074987_R1_H1_R1.H2 := by
  intro h1 h2 n hn h1806 h8 hsq
  by_cases h : (5 ∣ n ∧ 13 ∣ n ∧ 29 ∣ n ∧ 173 ∣ n ∧ 3613 ∣ n ∧ 59 ∣ n ∧ 347 ∣ n ∧ 11 ∣ n ∧
      53 ∣ n ∧ 79 ∣ n ∧ 131 ∣ n ∧ 157 ∣ n ∧ 211 ∣ n)
  · exact h2 n hn h1806 h8 hsq h
  · exact h1 n hn h1806 h8 hsq h

end OMA.R_oeis_a074987_R1_H1_R1_H2_R1
