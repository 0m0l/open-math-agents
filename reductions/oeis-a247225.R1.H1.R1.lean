import OMAReductions.R_oeis_a247225_R1

/-!
# A247225, reduction R1.H1.R1: two-prime-factor radical core vs. three-or-more prime factors

Any integer `m > 1` that is not a prime power has at least two distinct prime factors. Extracting
the exact powers of its two smallest prime factors `p < q` writes `m = p ^ s * q ^ t * u` with
`0 < s`, `0 < t`, and `¬ p ∣ u`, `¬ q ∣ u`:

* If `u = 1`, then `m = p ^ s * q ^ t`. Since coprimality to `p ^ s * q ^ t` is implied by
  coprimality to the squarefree radical `p * q`, this reduces completely to the two-prime
  lane-escape core `H1`.
* If `1 < u`, then `r := u.minFac` supplies a third prime factor `p < q < r` dividing `m`,
  reducing to the multi-prime-factor regime `H2`.
-/

namespace OMA.R_oeis_a247225_R1_H1_R1

open OMA.S_oeis_a247225 (a)

/-- Two-prime-factor core: for any missing `p ^ s * q ^ t` (`p < q` prime, `s, t > 0`),
consecutive terms coprime to the radical `p * q` occur arbitrarily late. -/
def H1 : Prop :=
  ∀ p q s t : ℕ, p.Prime → q.Prime → p < q → 0 < s → 0 < t →
    (∀ i, 1 ≤ i → a i ≠ p ^ s * q ^ t) →
    ∀ N, ∃ i ≥ N, Nat.Coprime (p * q) (a i) ∧ Nat.Coprime (p * q) (a (i + 1))

/-- Three-or-more prime factors regime: for any missing `m` with at least three distinct prime
factors, consecutive terms coprime to `m` occur arbitrarily late. -/
def H2 : Prop :=
  ∀ m : ℕ,
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      p ∣ m ∧ q ∣ m ∧ r ∣ m) →
    (∀ i, 1 ≤ i → a i ≠ m) →
    ∀ N, ∃ i ≥ N, Nat.Coprime m (a i) ∧ Nat.Coprime m (a (i + 1))

theorem extract_prime_pow (m p : ℕ) (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m) :
    ∃ s k : ℕ, 0 < s ∧ ¬ p ∣ k ∧ m = p ^ s * k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨m', rfl⟩ := hd
    have hm'pos : 0 < m' := Nat.pos_of_mul_pos_left hm
    have hm'lt : m' < p * m' := lt_mul_of_one_lt_left hm'pos hp.one_lt
    by_cases hpm' : p ∣ m'
    · obtain ⟨s', k, hs', hnd, heq⟩ := ih m' hm'lt hm'pos hpm'
      refine ⟨s' + 1, k, Nat.succ_pos s', hnd, ?_⟩
      rw [heq, pow_succ', mul_assoc]
    · exact ⟨1, m', Nat.one_pos, hpm', by rw [pow_one]⟩

theorem coprime_pow_mul_pow {p q s t x : ℕ} (h : Nat.Coprime (p * q) x) :
    Nat.Coprime (p ^ s * q ^ t) x := by
  obtain ⟨hp, hq⟩ := Nat.coprime_mul_iff_left.mp h
  exact Nat.coprime_mul_iff_left.mpr ⟨hp.pow_left s, hq.pow_left t⟩

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1.H1 := by
  intro h1 h2 m hm hnotpp hmiss N
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  obtain ⟨s, k, hs, hpk, hmk⟩ := extract_prime_pow m p (by omega) hp hpm
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hmk
    omega
  have hk1 : 1 < k := by
    by_contra hle
    have hk_eq : k = 1 := by omega
    rw [hk_eq, mul_one] at hmk
    exact hnotpp ⟨p, s, hp, hmk⟩
  let q := k.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqk : q ∣ k := Nat.minFac_dvd k
  have hqm : q ∣ m := hmk ▸ dvd_mul_of_dvd_right hqk (p ^ s)
  have hpq_ne : p ≠ q := by
    intro heq
    rw [heq] at hpk
    exact hpk hqk
  have hpq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hqm) hpq_ne
  obtain ⟨t, u, ht, hqu, hku⟩ := extract_prime_pow k q hkpos hq hqk
  have hupos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, mul_zero] at hku
    omega
  by_cases hu1 : u = 1
  · rw [hu1, mul_one] at hku
    have hmpq : m = p ^ s * q ^ t := by rw [hmk, hku]
    have hmiss' : ∀ i, 1 ≤ i → a i ≠ p ^ s * q ^ t := by
      intro i hi
      rw [← hmpq]
      exact hmiss i hi
    obtain ⟨i, hiN, hc1, hc2⟩ := h1 p q s t hp hq hpq hs ht hmiss' N
    refine ⟨i, hiN, ?_, ?_⟩
    · rw [hmpq]; exact coprime_pow_mul_pow hc1
    · rw [hmpq]; exact coprime_pow_mul_pow hc2
  · have hu_gt1 : 1 < u := by omega
    let r := u.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hru : r ∣ u := Nat.minFac_dvd u
    have hrk : r ∣ k := hku ▸ dvd_mul_of_dvd_right hru (q ^ t)
    have hrm : r ∣ m := hmk ▸ dvd_mul_of_dvd_right hrk (p ^ s)
    have hqr_ne : q ≠ r := by
      intro heq
      rw [heq] at hqu
      exact hqu hru
    have hqr : q < r := lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le hrk) hqr_ne
    exact h2 m ⟨p, q, r, hp, hq, hr, hpq, hqr, hpm, hqm, hrm⟩ hmiss N

end OMA.R_oeis_a247225_R1_H1_R1
