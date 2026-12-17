import OMAReductions.R_oeis_a014197_R1
import Mathlib

/-!
# Reduction `oeis-a014197.R1.H1.R4`: a counterexample must satisfy `125 ∣ x` or `41 ^ 2 ∣ x`

Target step `oeis-a014197.R1.H1` (@loopstudioapp): for `0 < x`, `1806 ^ 2 ∣ x`, `8 ∣ x` there is
`y ≠ x` with `φ y = φ x`.

`H1` below (`125 ∤ x` and `41 ^ 2 ∤ x`) is a THEOREM: a totient partner is constructed in every
case.  The residual `H2` is `125 ∣ x ∨ 41 ^ 2 ∣ x`, so a number with a unique totient preimage must
satisfy `1806 ^ 2 · 125 ∣ x` or `1806 ^ 2 · 41 ^ 2 ∣ x` — one link further than
`oeis-a014197.R1.H1.R3` (residual `25 ∣ x`) and two past the merged chain of `R1`.

The moves, all with NO prime outside `rad x`:
* `5 ∤ x`            → `y = 5 x / 4`   (`φ (2^(k-2) · 5 · r) = φ (2^k · r)`);
* `5 ∥ x`            → `y = 4 x / 5`   (`φ (2^(k+2) · r) = φ (2^k · 5 · r)`);
* `25 ∥ x`, `41 ∤ x` → `y = 41 x / 50` (`φ (2^(k-1) · 41 · r) = φ (2^k · 25 · r)`);
* `25 ∥ x`, `41 ∥ x` → `y = 40 x / 41` (Klee `φ (a m) = a φ m` for `rad a ∣ m`, `a = 40`).

Credit: the merged `1806 ^ 2` chain and Klee's single-prime switch are @dogaozden's
(`oeis-a014197.R1.H1.R1.H1`, also re-proved in R3); the `5 ∤ x` partner `5 x / 4` is lane
sw-x51.3.6's; the `2`-power trade, the `25 ↔ 41` trade, the `40`-switch and this file are mine.
-/

namespace OMA.R_oeis_a014197_R1_H1_R4

open OMA.R_oeis_a014197_R1

/-- **The unconditional cases**: `125 ∤ x` and `41 ^ 2 ∤ x`. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → ¬ 125 ∣ x → ¬ 41 ^ 2 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- **The residual case**: `125 ∣ x` or `41 ^ 2 ∣ x`. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → (125 ∣ x ∨ 41 ^ 2 ∣ x) →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- **The `25` ↔ `41` trade**: `φ (2^(k-1) · 41 · r) = φ (2^k · 25 · r)` for `k ≥ 2`, `r` odd,
`5 ∤ r`, `41 ∤ r`. -/
theorem totient_two_pow_twentyfive_41_trade {k r : ℕ} (hk : 2 ≤ k) (hr : ¬ 2 ∣ r)
    (h5 : ¬ 5 ∣ r) (h41 : ¬ 41 ∣ r) :
    (2 ^ (k - 1) * 41 * r).totient = (2 ^ k * 25 * r).totient := by
  have hodd : Odd r := Nat.not_even_iff_odd.1 (by simpa [Nat.even_iff] using hr)
  have hodd41 : Odd (41 * r) := Odd.mul (by decide) hodd
  have hodd25 : Odd (25 * r) := Odd.mul (by decide) hodd
  have hc : Nat.Coprime (2 ^ (k - 1)) (41 * r) :=
    ((Nat.coprime_two_right.2 hodd41).pow_right (k - 1)).symm
  have hc25 : Nat.Coprime (2 ^ k) (25 * r) :=
    ((Nat.coprime_two_right.2 hodd25).pow_right k).symm
  have h41c : Nat.Coprime 41 r := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h41
  have h5c : Nat.Coprime 5 r := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5
  have hL : (2 ^ (k - 1) * 41 * r).totient = 2 ^ (k - 2) * 40 * r.totient := by
    rw [show (2 : ℕ) ^ (k - 1) * 41 * r = 2 ^ (k - 1) * (41 * r) by ring,
      Nat.totient_mul hc, Nat.totient_mul h41c, Nat.totient_prime (by norm_num : Nat.Prime 41),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < k - 1),
      show k - 1 - 1 = k - 2 by omega]
    ring
  have hR : (2 ^ k * 25 * r).totient = 2 ^ (k - 1) * 20 * r.totient := by
    have hc25r : Nat.Coprime (25 : ℕ) r := by simpa using h5c.pow_left 2
    rw [show (2 : ℕ) ^ k * 25 * r = 2 ^ k * (25 * r) by ring, Nat.totient_mul hc25,
      Nat.totient_mul hc25r, show (25 : ℕ) = 5 ^ 2 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 2),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < k)]
    ring
  rw [hL, hR]
  have h2 : (2 : ℕ) ^ (k - 1) = 2 ^ (k - 2) * 2 := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_add]; norm_num
  rw [h2]; ring

/-- Klee's switch: if every prime factor of `a` divides `m` then `φ (a * m) = a * φ m`.
Credit @dogaozden / sw-p3u.5.1. -/
theorem tot_mul_of_primeFactors_subset (a m : ℕ) (ha : a ≠ 0) (hm : m ≠ 0)
    (h : a.primeFactors ⊆ m.primeFactors) : Nat.totient (a * m) = a * Nat.totient m := by
  have e : (a * m).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_mul ha hm, Finset.union_eq_right.2 h]
  have h1 := Nat.totient_mul_prod_primeFactors (a * m)
  have h2 := Nat.totient_mul_prod_primeFactors m
  rw [e] at h1
  have hP : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  apply Nat.eq_of_mul_eq_mul_right hP (n := Nat.totient (a * m)) (k := a * Nat.totient m)
  rw [h1, mul_assoc a (Nat.totient m), h2]
  ring

/-- `rad 40 = {2,5} ⊆ rad c` as soon as `2 ∣ c` and `5 ∣ c`. -/
theorem forty_primeFactors_subset {c : ℕ} (h2 : 2 ∣ c) (h5 : 5 ∣ c) (hc : c ≠ 0) :
    (40 : ℕ).primeFactors ⊆ c.primeFactors := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ 40 := Nat.dvd_of_mem_primeFactors hp
  have h40 : (40 : ℕ) = 2 ^ 3 * 5 := by norm_num
  rw [h40] at hpd
  have hp25 : p = 2 ∨ p = 5 := by
    rcases hpp.dvd_mul.1 hpd with h | h
    · left
      have h2dvd : p ∣ 2 := hpp.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).1 h2dvd with h1 | h1
      · exact absurd h1 hpp.ne_one
      · exact h1
    · right
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 h with h1 | h1
      · exact absurd h1 hpp.ne_one
      · exact h1
  refine Nat.mem_primeFactors.2 ⟨hpp, ?_, hc⟩
  rcases hp25 with rfl | rfl
  · exact h2
  · exact h5

/-- `φ (40 c) = 40 φ c` when `2 ∣ c` and `5 ∣ c`. -/
theorem totient_forty_mul {c : ℕ} (h2 : 2 ∣ c) (h5 : 5 ∣ c) (hc : c ≠ 0) :
    (40 * c).totient = 40 * c.totient :=
  tot_mul_of_primeFactors_subset 40 c (by norm_num) hc (forty_primeFactors_subset h2 h5 hc)

/-- **`25 ∥ x`, `41 ∤ x`**: the partner of `2^k · 25 · d` is `2^(k-1) · 41 · d` (= `41x/50`). -/
theorem partner_of_v5_two_not_41 {k d : ℕ} (hk : 2 ≤ k) (hodd : Odd d) (h5 : ¬ 5 ∣ d)
    (h41 : ¬ 41 ∣ d) :
    ∃ y : ℕ, 0 < y ∧ y ≠ 2 ^ k * 25 * d ∧ y.totient = (2 ^ k * 25 * d).totient := by
  have hd0 : d ≠ 0 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have hd2 : ¬ 2 ∣ d := by
    rintro ⟨t, ht⟩
    exact (Nat.not_even_iff_odd.2 hodd) ⟨t, by omega⟩
  have htrade : (2 ^ (k - 1) * 41 * d).totient = (2 ^ k * 25 * d).totient :=
    totient_two_pow_twentyfive_41_trade hk hd2 h5 h41
  refine ⟨2 ^ (k - 1) * 41 * d,
    Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num))
      (Nat.pos_of_ne_zero hd0), ?_, htrade⟩
  intro h
  have hcancel : (2 : ℕ) ^ (k - 1) * 41 = 2 ^ k * 25 :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd0) h
  have hk4 : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
    rw [show k = (k - 1) + 1 by omega, pow_add]; norm_num
  have h41_50 : (41 : ℕ) = 50 := by
    have hA : (41 : ℕ) * 2 ^ (k - 1) = 2 ^ k * 25 := by rw [mul_comm 41, hcancel]
    have hB : (50 : ℕ) * 2 ^ (k - 1) = 2 ^ k * 25 := by rw [hk4]; ring
    refine Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : (0:ℕ) < 2) (k - 1)) ?_
    rw [hA, hB]
  omega

/-- `2` divides `2^k · 25 · e` (small-context helper). -/
theorem two_dvd_two_pow_mul (k e : ℕ) (hk : 1 ≤ k) : (2 : ℕ) ∣ 2 ^ k * 25 * e := by
  have h : (2 : ℕ) ∣ 2 ^ k := by
    refine ⟨2 ^ (k - 1), ?_⟩
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  simpa [mul_assoc] using h.mul_right (25 * e)

/-- `5` divides `2^k · 25 · e`. -/
theorem five_dvd_two_pow_mul (k e : ℕ) : (5 : ℕ) ∣ 2 ^ k * 25 * e :=
  ⟨5 * 2 ^ k * e, by ring⟩

/-- `41` does not divide `2^k · 25 · e` when `41 ∤ e`. -/
theorem not_forty_one_dvd_two_pow_mul (k e : ℕ) (he : ¬ 41 ∣ e) :
    ¬ 41 ∣ 2 ^ k * 25 * e := by
  intro h
  have hp41 : (41 : ℕ).Prime := by norm_num
  rcases hp41.dvd_mul.1 h with h | h
  · rcases hp41.dvd_mul.1 h with h | h
    · exact absurd (hp41.dvd_of_dvd_pow h) (by norm_num)
    · exact absurd h (by norm_num)
  · exact he h

/-- The `41 ∥ x` branch as a small-context lemma about the LITERAL term `41 * (2^k*25*e)`. -/
theorem partner_of_41_once {k e : ℕ} (hk : 1 ≤ k) (he0 : e ≠ 0) (h41e : ¬ 41 ∣ e) :
    ∃ y : ℕ, 0 < y ∧ y ≠ 41 * (2 ^ k * 25 * e) ∧
      y.totient = (41 * (2 ^ k * 25 * e)).totient := by
  have hc0 : 2 ^ k * 25 * e ≠ 0 := by
    intro h
    rcases Nat.mul_eq_zero.1 h with h | h
    · rcases Nat.mul_eq_zero.1 h with h | h
      · exact (pow_ne_zero k (by norm_num : (2:ℕ) ≠ 0)) h
      · exact absurd h (by norm_num : (25:ℕ) ≠ 0)
    · exact he0 h
  have hc2 : (2 : ℕ) ∣ 2 ^ k * 25 * e := two_dvd_two_pow_mul k e hk
  have hc5 : (5 : ℕ) ∣ 2 ^ k * 25 * e := five_dvd_two_pow_mul k e
  have h41c : Nat.Coprime 41 (2 ^ k * 25 * e) :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 41)).2
      (not_forty_one_dvd_two_pow_mul k e h41e)
  refine ⟨40 * (2 ^ k * 25 * e),
    Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hc0), ?_, ?_⟩
  · intro h
    have h40 : (40 : ℕ) = 41 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hc0) h
    omega
  · rw [totient_forty_mul hc2 hc5 hc0, Nat.totient_mul h41c,
      Nat.totient_prime (by norm_num : Nat.Prime 41)]


/-- `φ (2^j * r) = 2^(j-1) * φ r` for `j ≥ 1` and `r` odd. -/
theorem totient_two_pow_mul_odd {j r : ℕ} (hj : 1 ≤ j) (hodd : Odd r) :
    (2 ^ j * r).totient = 2 ^ (j - 1) * r.totient := by
  have hc : Nat.Coprime (2 ^ j) r := ((Nat.coprime_two_right.2 hodd).pow_right j).symm
  rw [Nat.totient_mul hc, Nat.totient_prime_pow (by norm_num) (by omega : 0 < j)]
  norm_num

/-- **The `2`-power / `5` trade**: `φ (2^(j+2) · r) = φ (2^j · 5 · r)` for `j ≥ 1`, `r` odd,
`5 ∤ r`. -/
theorem totient_two_pow_five_trade {j r : ℕ} (hj : 1 ≤ j) (hodd : Odd r) (h5 : ¬ 5 ∣ r) :
    (2 ^ (j + 2) * r).totient = (2 ^ j * 5 * r).totient := by
  have hodd5 : Odd (5 * r) := Odd.mul (by decide) hodd
  have hc : Nat.Coprime (2 ^ j) (5 * r) := ((Nat.coprime_two_right.2 hodd5).pow_right j).symm
  have h5c : Nat.Coprime 5 r := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5
  have hL : (2 ^ (j + 2) * r).totient = 2 ^ (j + 1) * r.totient := by
    rw [totient_two_pow_mul_odd (by omega) hodd, show j + 2 - 1 = j + 1 by omega]
  have hR : (2 ^ j * 5 * r).totient = 2 ^ (j + 1) * r.totient := by
    rw [show (2 : ℕ) ^ j * 5 * r = 2 ^ j * (5 * r) by ring, Nat.totient_mul hc,
      Nat.totient_mul h5c, Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < j)]
    have h2 : (2 : ℕ) ^ (j + 1) = 2 ^ (j - 1) * 4 := by
      rw [show j + 1 = (j - 1) + 2 by omega, pow_add]; norm_num
    rw [h2]; ring
  rw [hL, hR]

/-- **`H1` is a theorem**: if `125 ∤ x` and `41 ^ 2 ∤ x`, then `x` has a totient partner. -/
theorem H1_proof : H1 := by
  intro x hx _ h8 h125 h41sq
  have hx0 : x ≠ 0 := Nat.pos_iff_ne_zero.1 hx
  obtain ⟨k, r, hodd, hxr⟩ := Nat.exists_eq_two_pow_mul_odd hx0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hxr
    exact hx0 hxr
  -- `8 ∣ x = 2^k * r` with `r` odd forces `k ≥ 3`
  have hk3 : 3 ≤ k := by
    have hdv : (2 : ℕ) ^ 3 ∣ 2 ^ k * r := by
      rw [← hxr]
      simpa using h8
    have hcr : Nat.Coprime ((2 : ℕ) ^ 3) r := ((Nat.coprime_two_right.2 hodd).pow_right 3).symm
    have h3 : (2 : ℕ) ^ 3 ∣ 2 ^ k := hcr.dvd_of_dvd_mul_right hdv
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1 h3
  have h125r : ¬ 125 ∣ r := fun h => h125 (by rw [hxr]; exact h.mul_left (2 ^ k))
  have h41sqr : ¬ 41 ^ 2 ∣ r := fun h => h41sq (by rw [hxr]; exact h.mul_left (2 ^ k))
  -- the `2^k = 2^(k-1) * 2` identity, proved where the context is small
  have hk4 : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
    rw [show k = (k - 1) + 1 by omega, pow_add]; norm_num
  by_cases h25r : 25 ∣ r
  · -- `25 ∣ r`: `r = 25 d` with `5 ∤ d`
    obtain ⟨d, rfl⟩ := h25r
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hr0
      exact hr0 rfl
    have hodd_d : Odd d := by
      refine Nat.not_even_iff_odd.1 ?_
      intro hd
      apply (Nat.not_even_iff_odd.2 hodd)
      obtain ⟨t, ht⟩ := hd
      exact ⟨25 * t, by rw [ht]; ring⟩
    have hd5 : ¬ 5 ∣ d := by
      intro hd
      apply h125r
      obtain ⟨t, ht⟩ := hd
      exact ⟨t, by rw [ht]; ring⟩
    by_cases h41d : 41 ∣ d
    · -- `41 ∥ x`: `d = 41 e`, partner `40 * (2^k * 25 * e)`
      obtain ⟨e, rfl⟩ := h41d
      have he0 : e ≠ 0 := by
        rintro rfl
        rw [mul_zero, mul_zero] at hr0
        exact hr0 rfl
      have h41e : ¬ 41 ∣ e := by
        intro he
        apply h41sqr
        obtain ⟨t, ht⟩ := he
        exact ⟨25 * t, by rw [ht]; ring⟩
      have key : ∃ y : ℕ, 0 < y ∧ y ≠ 41 * (2 ^ k * 25 * e) ∧
          y.totient = (41 * (2 ^ k * 25 * e)).totient :=
        partner_of_41_once (k := k) (e := e) (by omega) he0 h41e
      obtain ⟨y, hypos, hyne, htot⟩ := key
      have hx41 : x = 41 * (2 ^ k * 25 * e) := by rw [hxr]; ring
      exact ⟨y, hypos, fun h => hyne (h.trans hx41),
        htot.trans (congrArg Nat.totient hx41).symm⟩
    · -- `41 ∤ x`: partner `2^(k-1) * 41 * d`
      have key : ∃ y : ℕ, 0 < y ∧ y ≠ 2 ^ k * 25 * d ∧
          y.totient = (2 ^ k * 25 * d).totient :=
        partner_of_v5_two_not_41 (by omega) hodd_d hd5 h41d
      obtain ⟨y, hypos, hyne, htot⟩ := key
      have hxd : x = 2 ^ k * 25 * d := by rw [hxr]; ring
      exact ⟨y, hypos, fun h => hyne (h.trans hxd),
        htot.trans (congrArg Nat.totient hxd).symm⟩
  · by_cases h5r : 5 ∣ r
    · -- `5 ∥ x`: `r = 5 s`, partner `2^(k+2) * s`
      obtain ⟨s, rfl⟩ := h5r
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hr0
        exact hr0 rfl
      have hs5 : ¬ 5 ∣ s := by
        intro hs
        apply h25r
        obtain ⟨t, ht⟩ := hs
        exact ⟨t, by rw [ht]; ring⟩
      have hodd_s : Odd s := by
        refine Nat.not_even_iff_odd.1 ?_
        intro hs
        apply (Nat.not_even_iff_odd.2 hodd)
        obtain ⟨t, ht⟩ := hs
        exact ⟨5 * t, by rw [ht]; ring⟩
      have htrade : (2 ^ (k + 2) * s).totient = (2 ^ k * 5 * s).totient :=
        totient_two_pow_five_trade (j := k) (by omega) hodd_s hs5
      refine ⟨2 ^ (k + 2) * s,
        Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero hs0), ?_, ?_⟩
      · intro h
        have h' : (2 : ℕ) ^ (k + 2) * s = 2 ^ k * 5 * s := by rw [h, hxr]; ring
        have hcancel : (2 : ℕ) ^ (k + 2) = 2 ^ k * 5 :=
          Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs0) h'
        have h4 : (2 : ℕ) ^ (k + 2) = 2 ^ k * 4 := by
          rw [show (2 : ℕ) ^ (k + 2) = 2 ^ k * 2 ^ 2 by rw [← pow_add]]
          norm_num
        have h45 : (4 : ℕ) = 5 := by
          refine Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : (0:ℕ) < 2) k) ?_
          rw [mul_comm 4, mul_comm 5, ← h4, ← hcancel]
        omega
      · rw [hxr, show (2 : ℕ) ^ k * (5 * s) = 2 ^ k * 5 * s by ring]
        exact htrade
    · -- `5 ∤ x`: partner `2^(k-2) * 5 * r`
      have htrade : (2 ^ (k - 2 + 2) * r).totient = (2 ^ (k - 2) * 5 * r).totient :=
        totient_two_pow_five_trade (j := k - 2) (by omega) hodd h5r
      rw [show k - 2 + 2 = k by omega] at htrade
      refine ⟨2 ^ (k - 2) * 5 * r,
        Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num))
          (Nat.pos_of_ne_zero hr0), ?_, ?_⟩
      · intro h
        have h' : ((2 : ℕ) ^ (k - 2) * 5) * r = 2 ^ k * r := by rw [h, hxr]
        have hcancel : (2 : ℕ) ^ (k - 2) * 5 = 2 ^ k :=
          Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr0) h'
        have h4 : (2 : ℕ) ^ k = 2 ^ (k - 2) * 4 := by
          rw [show k = (k - 2) + 2 by omega, pow_add]; norm_num
        have h45 : (5 : ℕ) = 4 := by
          refine Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : (0:ℕ) < 2) (k - 2)) ?_
          rw [mul_comm 5, mul_comm 4, ← h4, ← hcancel]
        omega
      · rw [hxr, show (2 : ℕ) ^ (k - 2) * 5 * r = (2 ^ (k - 2) * 5) * r by ring]
        exact htrade.symm

theorem main : H1 → H2 → OMA.R_oeis_a014197_R1.H1 := by
  intro h1 h2 x hx hd h8
  by_cases h : 125 ∣ x ∨ 41 ^ 2 ∣ x
  · exact h2 x hx hd h8 h
  · push_neg at h
    exact h1 x hx hd h8 h.1 h.2

end OMA.R_oeis_a014197_R1_H1_R4

