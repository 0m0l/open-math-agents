-- Attribution: reductions/oeis-a074987.R1.H1.R1.H2.R1.lean (Credit: @MBimrose) is the source of the reused totient_mul_of_forall_prime_dvd and twin_of_prime_not_dvd proofs.
import OMAReductions.R_oeis_a074987_R1_H1_R2

/-!
# Composite-`r` branch of `oeis-a074987.R1.H1.R2.H1`: forced-prime split

Reduction `oeis-a074987.R1.H1.R2.H1.R1` of step
`oeis-a074987.R1.H1.R2.H1`; it imports the merged module
`OMAReductions.R_oeis_a074987_R1_H1_R2` and targets
`OMA.R_oeis_a074987_R1_H1_R2.H1` directly.  It proves the explicit switch
family `H1` and reduces the target to the strictly narrower residual `H2`:
all five universally forced primes `5, 13, 29, 173, 3613` occur squared in
`n`.

No `sorry`; see `compile.log`.
-/

namespace OMA.R_oeis_a074987_R1_H1_R2_H1_R1

-- Credit: @MBimrose

open Nat

/-- A totient twin `m ≠ n`, `m ≤ 2 n`. -/
private def Twin (n : ℕ) : Prop :=
  ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- The five primes `q` that are forced squared in every counterexample on the
composite-`r` branch (`q - 1 ∣ 6523272 = lcm(1806^2, 8)`). -/
private def forcedPrimes : List ℕ := [5, 13, 29, 173, 3613]

theorem mem_forced {q : ℕ} (hq : q ∈ forcedPrimes) :
    q = 5 ∨ q = 13 ∨ q = 29 ∨ q = 173 ∨ q = 3613 := by
  simp only [forcedPrimes, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hq
  exact hq

theorem G_dvd (n : ℕ) (h1806 : 1806 ^ 2 ∣ n) (h8 : 8 ∣ n) : 6523272 ∣ n := by
  have h := Nat.lcm_dvd h1806 h8
  norm_num at h ⊢
  exact h

theorem prime_dvd_3612 {p : ℕ} (hp : p.Prime) (h : p ∣ 3612) :
    p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 43 := by
  have h' : p ∣ ((2 ^ 2 * 3) * 7) * 43 := by norm_num at h ⊢; exact h
  rw [Nat.Prime.dvd_mul hp] at h'
  rcases h' with h' | h43
  · rw [Nat.Prime.dvd_mul hp] at h'
    rcases h' with h' | h7
    · rw [Nat.Prime.dvd_mul hp] at h'
      rcases h' with h2 | h3
      · left
        have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow h2
        exact ((Nat.dvd_prime Nat.prime_two).1 hp2).resolve_left hp.ne_one
      · right; left
        exact ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).1 h3).resolve_left hp.ne_one
    · right; right; left
      exact ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 h7).resolve_left hp.ne_one
  · right; right; right
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 43)).1 h43).resolve_left hp.ne_one

/-- For every forced prime `q` and every prime `p ∣ q - 1`, the product
`(q - 1) * p` still divides `lcm(1806^2, 8)`: the exponent of `p` in `n` is
strictly larger than its exponent in `q - 1`. -/
theorem forced_mul_prime_dvd_G {q p : ℕ} (hq : q ∈ forcedPrimes) (hp : p.Prime)
    (hpd : p ∣ q - 1) : (q - 1) * p ∣ 6523272 := by
  rcases mem_forced hq with rfl | rfl | rfl | rfl | rfl
  · have h' : p ∣ 3612 := dvd_trans hpd (by norm_num)
    rcases prime_dvd_3612 hp h' with rfl | rfl | rfl | rfl <;> first | (norm_num at hpd; done) | norm_num
  · have h' : p ∣ 3612 := dvd_trans hpd (by norm_num)
    rcases prime_dvd_3612 hp h' with rfl | rfl | rfl | rfl <;> first | (norm_num at hpd; done) | norm_num
  · have h' : p ∣ 3612 := dvd_trans hpd (by norm_num)
    rcases prime_dvd_3612 hp h' with rfl | rfl | rfl | rfl <;> first | (norm_num at hpd; done) | norm_num
  · have h' : p ∣ 3612 := dvd_trans hpd (by norm_num)
    rcases prime_dvd_3612 hp h' with rfl | rfl | rfl | rfl <;> first | (norm_num at hpd; done) | norm_num
  · have h' : p ∣ 3612 := dvd_trans hpd (by norm_num)
    rcases prime_dvd_3612 hp h' with rfl | rfl | rfl | rfl <;> first | (norm_num at hpd; done) | norm_num

/-- `φ (d * k) = d * φ k` when every prime of `d` divides `k`. -/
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

/-- Multiplier switch: if `q ∤ n`, `(q - 1) ∣ n`, and every prime of `q - 1`
divides `n / (q - 1)`, then `m = q * (n / (q - 1))` is a twin. -/
theorem twin_of_prime_not_dvd {q n : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hd : (q - 1) ∣ n) (hqn : ¬ q ∣ n)
    (hstrict : ∀ p, p.Prime → p ∣ q - 1 → p ∣ n / (q - 1)) : Twin n := by
  have hq2 : 0 < q - 1 := by have := hq.two_le; omega
  have hk : 0 < n / (q - 1) := Nat.div_pos (Nat.le_of_dvd hn hd) hq2
  have hqk : ¬ q ∣ n / (q - 1) := by
    intro hcon
    exact hqn (by rw [← Nat.mul_div_cancel' hd]; exact dvd_mul_of_dvd_right hcon (q - 1))
  refine ⟨q * (n / (q - 1)), ?_, ?_, ?_⟩
  · have hlt : (q - 1) * (n / (q - 1)) < q * (n / (q - 1)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hk
    have hne : n = (q - 1) * (n / (q - 1)) := (Nat.mul_div_cancel' hd).symm
    omega
  · have hle : q * (n / (q - 1)) ≤ (2 * (q - 1)) * (n / (q - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have heq : (2 * (q - 1)) * (n / (q - 1)) = 2 * n := by
      rw [Nat.mul_assoc, Nat.mul_div_cancel' hd]
    omega
  · calc (q * (n / (q - 1))).totient
        = (q - 1) * (n / (q - 1)).totient := Nat.totient_mul_of_prime_of_not_dvd hq hqk
      _ = ((q - 1) * (n / (q - 1))).totient :=
          (totient_mul_of_forall_prime_dvd hk hstrict).symm
      _ = n.totient := by rw [Nat.mul_div_cancel' hd]

/-- Dual switch: if `q ∣ n`, `q^2 ∤ n`, and every prime of `q - 1` divides
`n / q`, then `m = (q - 1) * (n / q) < n` is a twin. -/
theorem twin_of_prime_dvd_once {q n : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hqdn : q ∣ n) (hq2 : ¬ q ^ 2 ∣ n)
    (hstrict : ∀ p, p.Prime → p ∣ q - 1 → p ∣ n / q) : Twin n := by
  have hqge : 2 ≤ q := hq.two_le
  have hkpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hqdn) hq.pos
  have hqk : ¬ q ∣ n / q := by
    intro hcon
    apply hq2
    obtain ⟨t, ht⟩ := hcon
    refine ⟨t, ?_⟩
    have h2 : q * (n / q) = n := Nat.mul_div_cancel' hqdn
    calc n = q * (n / q) := h2.symm
      _ = q * (q * t) := by rw [ht]
      _ = q ^ 2 * t := by rw [pow_two]; ring
  have hphi1 : (q * (n / q)).totient = (q - 1) * (n / q).totient :=
    Nat.totient_mul_of_prime_of_not_dvd hq hqk
  have hphi2 : ((q - 1) * (n / q)).totient = (q - 1) * (n / q).totient :=
    totient_mul_of_forall_prime_dvd hkpos hstrict
  refine ⟨(q - 1) * (n / q), ?_, ?_, ?_⟩
  · intro heq
    have hlt : (q - 1) * (n / q) < q * (n / q) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hkpos
    have h2 : q * (n / q) = n := Nat.mul_div_cancel' hqdn
    omega
  · have hle : (q - 1) * (n / q) ≤ q * (n / q) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : q * (n / q) = n := Nat.mul_div_cancel' hqdn
    omega
  · calc ((q - 1) * (n / q)).totient
        = (q - 1) * (n / q).totient := hphi2
      _ = (q * (n / q)).totient := hphi1.symm
      _ = n.totient := by rw [Nat.mul_div_cancel' hqdn]

/-- For any forced prime `q` and admissible `n`, if `q^2 ∤ n` then `n` has a
totient twin. -/
theorem forced_switch {q n : ℕ} (hn : 0 < n) (h1806 : 1806 ^ 2 ∣ n) (h8 : 8 ∣ n)
    (hq : q ∈ forcedPrimes) (hnotsq : ¬ q ^ 2 ∣ n) : Twin n := by
  have hG : 6523272 ∣ n := G_dvd n h1806 h8
  have hqprime : q.Prime := by
    rcases mem_forced hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hq1G : q - 1 ∣ 6523272 := by
    rcases mem_forced hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hd : q - 1 ∣ n := dvd_trans hq1G hG
  have hqG : ¬ q ∣ 6523272 := by
    rcases mem_forced hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcop : q.Coprime 6523272 := hqprime.coprime_iff_not_dvd.mpr hqG
  by_cases hqdn : q ∣ n
  · have hmul : q * 6523272 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hqdn hG
    have hGq : 6523272 ∣ n / q := (Nat.dvd_div_iff_mul_dvd hqdn).2 hmul
    refine twin_of_prime_dvd_once hqprime hn hqdn hnotsq ?_
    intro p hp hpd
    have hpmul : (q - 1) * p ∣ 6523272 := forced_mul_prime_dvd_G hq hp hpd
    have hpG : p ∣ 6523272 :=
      dvd_trans (Nat.dvd_mul_left p (q - 1)) hpmul
    exact dvd_trans hpG hGq
  · refine twin_of_prime_not_dvd hqprime hn hd hqdn ?_
    intro p hp hpd
    have hpmul : (q - 1) * p ∣ 6523272 := forced_mul_prime_dvd_G hq hp hpd
    exact (Nat.dvd_div_iff_mul_dvd hd).2 (dvd_trans hpmul hG)

/-- **Proved family `H1`.**  Any admissible `n` for which at least one of the
five universally forced primes is not squared has a totient twin. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
  (∃ q ∈ forcedPrimes, ¬ q ^ 2 ∣ n) → Twin n

theorem H1_proved : H1 := by
  intro n hn h1806 h8 ⟨q, hq, hq2⟩
  exact forced_switch hn h1806 h8 hq hq2

/-- **Residual `H2`.**  The target residual `H1` of
`OMA.R_oeis_a074987_R1_H1_R2`, further restricted to the infinite subfamily
where all five forced primes occur squared (this contains the saturated
composite-`r` residual). -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 1806 ^ 2 ∣ n → 8 ∣ n →
  (∀ a e r : ℕ, 1 ≤ a → 1 ≤ e → 2 ^ a ∣ n → ¬ 2 ^ (a + 1) ∣ n → 3 ^ e ∣ n →
    ¬ 3 ^ (e + 1) ∣ n → r.Prime → r = 2 ^ a * 3 ^ (e - 1) + 1 → r ∣ n) →
  (∀ q ∈ forcedPrimes, q ^ 2 ∣ n) →
  ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- Honest split: the proved `H1` branch and the narrower residual `H2` imply
the target residual `OMA.R_oeis_a074987_R1_H1_R2.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a074987_R1_H1_R2.H1 := by
  intro h1 h2 n hn h1806 h8 hlong
  by_cases hQ : ∀ q ∈ forcedPrimes, q ^ 2 ∣ n
  · exact h2 n hn h1806 h8 hlong hQ
  · push_neg at hQ
    obtain ⟨q, hq, hq2⟩ := hQ
    exact h1 n hn h1806 h8 ⟨q, hq, hq2⟩


end OMA.R_oeis_a074987_R1_H1_R2_H1_R1
