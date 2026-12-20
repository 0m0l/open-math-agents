import OMAReductions.R_oeis_a114785_R1_H2_R1_H1_R1

-- Credit: @lettucrisp (Codex, gpt-6.2-sol).
-- The prefix length contains the smaller primes' Fermat periods and omits a
-- prime divisor of the multiplicative order at the suffix.

namespace OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a114785 (prefixed prime)

private theorem repunit_identity (q k p : ℕ) :
    (3 : ZMod q) * ((prefixed k p : ZMod q) - p) =
      ((10 : ZMod q)^k - 1) * (10 : ZMod q)^(Nat.digits 10 p).length := by
  have hp : 1 ≤ (10 : ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have hm : (10 : ℕ)^k % 9 = 1 := by
    have h : (10 : ℕ) ≡ 1 [MOD 9] := by decide
    simpa [Nat.ModEq] using h.pow k
  have hdiv : 9 ∣ (10 : ℕ)^k - 1 := ⟨10^k / 9, by
    have h := Nat.mod_add_div ((10 : ℕ)^k) 9
    omega⟩
  have hcast : (↑(((10 : ℕ)^k - 1) / 9) : ZMod q) * 9 =
      (10 : ZMod q)^k - 1 := by
    calc
      _ = (↑((((10 : ℕ)^k - 1) / 9) * 9) : ZMod q) := by push_cast; rfl
      _ = _ := by rw [Nat.div_mul_cancel hdiv, Nat.cast_sub hp]; push_cast; rfl
  unfold prefixed
  push_cast
  rw [add_sub_cancel_right, ← hcast]
  ring

private theorem separating_prime {p r : ℕ} (hp : p.Prime) (hp11 : 11 < p)
    (hr : r.Prime) (horder : r ∣ orderOf (10 : ZMod p))
    (hperiod : ∀ q, q.Prime → q < p → ¬ r ∣ q - 1) :
    ∃ k : ℕ, 0 < k ∧ k ≤ p.factorial ∧ (prefixed k p).Coprime p.factorial := by
  let s := (Finset.range p).filter (fun j => ¬ r ∣ j + 1)
  let k := ∏ j ∈ s, (j + 1)
  have hk : 0 < k := Finset.prod_pos (fun j _ => Nat.succ_pos j)
  have hkfac : k ∣ p.factorial := by
    rw [Nat.factorial_eq_prod_range_add_one]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hkr : ¬ r ∣ k :=
    hr.prime.not_dvd_finsetProd (fun j hj => (Finset.mem_filter.mp hj).2)
  refine ⟨k, hk, Nat.le_of_dvd (Nat.factorial_pos _) hkfac, ?_⟩
  by_contra hbad
  obtain ⟨q, hq, hqdiv, hqfac⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hqp := hq.dvd_factorial.mp hqfac
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (prefixed k p) q).mpr hqdiv
  have hidentity := repunit_identity q k p
  rw [hz] at hidentity
  by_cases hqeq : q = p
  · subst p
    have hzq : (q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff q q).mpr (dvd_refl q)
    have h10 : (10 : ZMod q) ≠ 0 := by
      intro h
      have hq10 := (ZMod.natCast_eq_zero_iff 10 q).mp (by exact_mod_cast h)
      have hle := Nat.le_of_dvd (by decide : 0 < 10) hq10
      omega
    rw [hzq, sub_zero, mul_zero, eq_comm] at hidentity
    have hpow := sub_eq_zero.mp ((mul_eq_zero.mp hidentity).resolve_right (pow_ne_zero _ h10))
    exact hkr (horder.trans (orderOf_dvd_of_pow_eq_one hpow))
  · have hlt := lt_of_le_of_ne hqp hqeq
    have hpz : (p : ZMod q) ≠ 0 := by
      intro h
      exact hqeq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
        ((ZMod.natCast_eq_zero_iff p q).mp h))
    by_cases h3 : (3 : ZMod q) = 0
    · apply hpz
      simpa [prefixed, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, h3] using hz
    have hterm : ((10 : ZMod q)^k - 1) * (10 : ZMod q)^(Nat.digits 10 p).length = 0 := by
      by_cases h10 : (10 : ZMod q) = 0
      · have hd : (Nat.digits 10 p).length ≠ 0 := by
          simpa [List.length_eq_zero_iff] using
            (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero)
        simp [h10, zero_pow hd]
      · have hmem : q - 2 ∈ s := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
          rw [show q - 2 + 1 = q - 1 by have := hq.two_le; omega]
          exact hperiod q hq hlt
        have hqk : q - 1 ∣ k := by
          have h := Finset.dvd_prod_of_mem (fun j => j + 1) hmem
          change q - 2 + 1 ∣ k at h
          have hq2 := hq.two_le
          rwa [show q - 2 + 1 = q - 1 by omega] at h
        obtain ⟨t, ht⟩ := hqk
        simp [ht, pow_mul, ZMod.pow_card_sub_one_eq_one h10]
    rw [hterm] at hidentity
    exact hpz (by simpa using (mul_eq_zero.mp hidentity).resolve_left h3)

private theorem safe_prime_separates {p r : ℕ} (hp : p.Prime) (hp11 : 11 < p)
    (hr : r.Prime) (heq : p = 2 * r + 1) :
    r ∣ orderOf (10 : ZMod p) ∧ (∀ q, q.Prime → q < p → ¬ r ∣ q - 1) := by
  have hr2 : 2 < r := by omega
  refine ⟨?_, ?_⟩
  · let : Fact p.Prime := ⟨hp⟩
    have h10 : (10 : ZMod p) ≠ 0 := by
      intro h
      have hn : ((10 : ℕ) : ZMod p) = 0 := by simpa using h
      have := Nat.le_of_dvd (by decide : 0 < 10) ((ZMod.natCast_eq_zero_iff 10 p).mp hn)
      omega
    have ho : orderOf (10 : ZMod p) ∣ 2 * r := by
      rw [← show p - 1 = 2 * r by omega]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h10)
    by_contra h
    have h2 : orderOf (10 : ZMod p) ∣ 2 :=
      (hr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right ho
    have h100 : (10 : ZMod p)^2 = 1 := by
      obtain ⟨a, ha⟩ := h2
      rw [ha, pow_mul, pow_orderOf_eq_one, one_pow]
    have h99 : ((99 : ℕ) : ZMod p) = 0 := by
      push_cast
      calc
        (99 : ZMod p) = 10^2 - 1 := by ring
        _ = 0 := by rw [h100, sub_self]
    have hdvd := (ZMod.natCast_eq_zero_iff 99 p).mp h99
    rcases hp.dvd_mul.mp (show p ∣ 9 * 11 from hdvd) with h9 | h11
    · have hle := Nat.le_of_dvd (by decide : 0 < 9) h9
      omega
    · have hle := Nat.le_of_dvd (by decide : 0 < 11) h11
      omega
  · intro q hq hqp hdvd
    have hq2 := hq.two_le
    obtain ⟨a, ha⟩ := hdvd
    have ha1 : a = 1 := by
      by_cases h0 : a = 0
      · simp [h0] at ha
        omega
      by_contra h1
      have hm := Nat.mul_le_mul_left r (show 2 ≤ a by omega)
      omega
    have hodd := hr.odd_of_ne_two (ne_of_gt hr2)
    have hqodd := hq.odd_of_ne_two (by simp [ha1] at ha; omega)
    obtain ⟨b, hb⟩ := hodd
    obtain ⟨c, hc⟩ := hqodd
    simp [ha1] at ha
    omega

/-- Uncovered suffix primes congruent to 1 modulo 4. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → prime 100 < p → p % 4 = 1 →
    (¬ ∃ r : ℕ, r.Prime ∧ r ∣ orderOf (10 : ZMod p) ∧
      (∀ q, q.Prime → q < p → ¬ r ∣ q - 1)) →
    ∃ k : ℕ, 0 < k ∧ k ≤ p.factorial ∧ (prefixed k p).Coprime p.factorial

/-- Uncovered suffix primes congruent to 3 modulo 4, excluding safe primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → prime 100 < p → p % 4 = 3 →
    ¬ ((p - 1) / 2).Prime →
    (¬ ∃ r : ℕ, r.Prime ∧ r ∣ orderOf (10 : ZMod p) ∧
      (∀ q, q.Prime → q < p → ¬ r ∣ q - 1)) →
    ∃ k : ℕ, 0 < k ∧ k ≤ p.factorial ∧ (prefixed k p).Coprime p.factorial

theorem main : H1 → H2 → OMA.R_oeis_a114785_R1_H2_R1_H1_R1.H1 := by
  intro first third p hp hlarge
  have h99 : 99 ≤ prime 100 :=
    Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime.not_finite hf).elim)
  have hp11 : 11 < p := by omega
  by_cases hsep : ∃ r : ℕ, r.Prime ∧ r ∣ orderOf (10 : ZMod p) ∧
      (∀ q, q.Prime → q < p → ¬ r ∣ q - 1)
  · obtain ⟨r, hr, ho, hq⟩ := hsep
    exact separating_prime hp hp11 hr ho hq
  · have hnotSafe : ¬ ((p - 1) / 2).Prime := by
      intro hr
      obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
      have heq : p = 2 * ((p - 1) / 2) + 1 := by omega
      obtain ⟨ho, hq⟩ := safe_prime_separates hp hp11 hr heq
      exact hsep ⟨_, hr, ho, hq⟩
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    by_cases hmod : p % 4 = 1
    · exact first p hp hlarge hmod hsep
    · exact third p hp hlarge (by omega) hnotSafe hsep

end OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H1_R1
