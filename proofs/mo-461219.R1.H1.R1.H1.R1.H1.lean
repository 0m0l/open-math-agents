import OMAReductions.R_mo_461219_R1_H1_R1_H1_R1

namespace MO461219Q32

open Finset

theorem geom_lt (q : ℕ) (hq : 2 ≤ q) : ∀ a : ℕ, ∑ i ∈ range (a + 1), q ^ i < 2 * q ^ a := by
  intro a
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : 2 * q ^ n ≤ q ^ (n + 1) := by rw [pow_succ]; nlinarith [pow_pos (by omega : 0 < q) n]
    rw [pow_succ] at this ⊢
    nlinarith

theorem dvd_eq_self (p x : ℕ) (h : p ∣ x) (h0 : 0 < x) (h2 : x < 2 * p) : x = p := by
  obtain ⟨c, rfl⟩ := h
  rcases c with _ | _ | c
  · simp at h0
  · simp
  · nlinarith

theorem natCast_eq_one_mod {p x : ℕ} (hp : 2 ≤ p) (h : (x : ZMod p) = 1) : x % p = 1 := by
  have h' : (x : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [h', Nat.mod_eq_of_lt (by omega)]

theorem ge_of_mod_one (p q : ℕ) (hq : 2 ≤ q) (h : q % p = 1) : p + 1 ≤ q := by
  by_contra hc
  rcases Nat.lt_or_ge q p with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  · have : q = p := by omega
    subst this; simp at h

theorem core (p q a m : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hqm : ¬ q ∣ m) (hm : 0 < m)
    (hs : p ∣ ∑ i ∈ range (a + 1), q ^ i) (hN : 4 * (q ^ a * m) < p * p) :
    ((((q ^ a * m : ℕ) : ZMod p) = 1) → False) ∧
    ((((q ^ a * m : ℕ) : ZMod p) = -1) → a = 1 ∧ m = 1) := by
  have := Fact.mk hp
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hqa : q ≤ q ^ a := Nat.le_self_pow (by omega) q
  have hq2a : 2 ≤ a → q * q ≤ q ^ a := fun h => by
    calc q * q = q ^ 2 := by ring
      _ ≤ q ^ a := Nat.pow_le_pow_right (by omega) h
  have hp3 : 3 ≤ p := by
    by_contra h
    have : p ≤ 2 := by omega
    have : 2 ≤ q ^ a * m := by nlinarith
    nlinarith
  have hsZ : (∑ i ∈ range (a + 1), (q : ZMod p) ^ i) = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ p).mpr hs
    push_cast at this
    exact this
  have hpow : (q : ZMod p) ^ (a + 1) = 1 := by
    have := geom_sum_mul (q : ZMod p) (a + 1)
    rw [hsZ, zero_mul] at this
    exact (sub_eq_zero.mp this.symm)
  have hNz : ((q ^ a * m : ℕ) : ZMod p) = (q : ZMod p) ^ a * m := by push_cast; ring
  by_cases h1 : (q : ZMod p) = 1
  · -- q ≡ 1: then p ∣ a + 1 and q ≥ p + 1
    exfalso
    rw [h1] at hsZ
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsZ
    have hpa : p ∣ a + 1 := (ZMod.natCast_eq_zero_iff _ p).mp (by exact_mod_cast hsZ)
    have hpa' : p ≤ a + 1 := Nat.le_of_dvd (by omega) hpa
    have hqmod := natCast_eq_one_mod hp2 h1
    have hqp : p + 1 ≤ q := ge_of_mod_one p q hq2 hqmod
    have := hq2a (by omega)
    nlinarith
  · by_cases ha1 : a = 1
    · subst ha1
      have hsZ' : (1 : ZMod p) + q = 0 := by
        simpa [Finset.sum_range_succ] using hsZ
      have hqneg : (q : ZMod p) = -1 := by linear_combination hsZ'
      have hq1 : p ∣ q + 1 := (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; rw [hqneg]; ring)
      have hq1' : p ≤ q + 1 := Nat.le_of_dvd (by omega) hq1
      have hN' : 4 * (q * m) < p * p := by simpa using hN
      constructor
      · intro h
        rw [hNz, hqneg, pow_one] at h
        have hm1 : p ∣ m + 1 := (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; linear_combination -h)
        have hm1' : p ≤ m + 1 := Nat.le_of_dvd (by omega) hm1
        nlinarith
      · intro h
        rw [hNz, hqneg, pow_one] at h
        have hm1 : (m : ZMod p) = 1 := by linear_combination -h
        have hmod := natCast_eq_one_mod hp2 hm1
        refine ⟨rfl, ?_⟩
        by_contra hne
        have hmp : p + 1 ≤ m := ge_of_mod_one p m (by omega) hmod
        nlinarith
    · have ha2 : 2 ≤ a := by omega
      have hqq := hq2a ha2
      have hqp : q ≠ p := by
        rintro rfl
        have : (q : ZMod q) = 0 := ZMod.natCast_self q
        rw [this, zero_pow (by omega)] at hpow
        exact zero_ne_one hpow
      have hqlt : q < p := by
        by_contra hc
        have : p < q := by omega
        nlinarith
      have hsge : p ≤ ∑ i ∈ range (a + 1), q ^ i :=
        Nat.le_of_dvd (Finset.sum_pos (fun i _ => pow_pos (by omega) i) (by simp)) hs
      have hlt := geom_lt q hq2 a
      have h2m : 2 * m < p := by nlinarith
      have hmZ : (m : ZMod p) = ((q ^ a * m : ℕ) : ZMod p) * q := by
        rw [hNz]
        calc (m : ZMod p) = (q : ZMod p) ^ (a + 1) * m := by rw [hpow, one_mul]
          _ = (q : ZMod p) ^ a * m * q := by ring
      constructor
      · intro h
        rw [h, one_mul] at hmZ
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hqlt] at hmZ
        exact hqm (hmZ ▸ dvd_refl q)
      · intro h
        exfalso
        rw [h] at hmZ
        have hd : p ∣ m + q := (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; rw [hmZ]; ring)
        have := dvd_eq_self p (m + q) hd (by omega) (by omega)
        have h2q : p < 2 * q := by omega
        nlinarith

theorem factor_of_dvd_sigma (p N : ℕ) (hp : p.Prime) (hN : N ≠ 0) (hs : p ∣ ∑ d ∈ N.divisors, d) :
    ∃ q a m : ℕ, q.Prime ∧ 1 ≤ a ∧ N = q ^ a * m ∧ ¬ q ∣ m ∧ 0 < m ∧
      p ∣ ∑ i ∈ range (a + 1), q ^ i := by
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      ArithmeticFunction.isMultiplicative_sigma hN, Finsupp.prod] at hs
  obtain ⟨q, hqs, hdvd⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.mp hs
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (by simpa using hqs)
  refine ⟨q, N.factorization q, N / q ^ N.factorization q, hq, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqs)
  · exact (Nat.ordProj_mul_ordCompl_eq_self N q).symm
  · exact Nat.not_dvd_ordCompl hq hN
  · exact Nat.ordCompl_pos q hN
  · rwa [ArithmeticFunction.sigma_one_apply_prime_pow hq] at hdvd

theorem H1 : ∀ p N k : ℕ, p.Prime → 8 * k + 4 ≤ p → N + 1 = 2 * k * p →
    (p ∣ ∑ d ∈ N.divisors, d) → N ≠ 0 → N.Prime ∧ N + 1 = 2 * k * p := by
  intro p N k hp hk hNk hs hN0
  refine ⟨?_, hNk⟩
  obtain ⟨q, a, m, hq, ha, rfl, hqm, hm, hsq⟩ := factor_of_dvd_sigma p _ hp hN0 hs
  have h4 : 4 * (q ^ a * m) < p * p := by nlinarith
  have hZ : ((q ^ a * m : ℕ) : ZMod p) = -1 := by
    have : ((q ^ a * m + 1 : ℕ) : ZMod p) = 0 := by
      rw [hNk]; push_cast; rw [ZMod.natCast_self]; ring
    push_cast at this ⊢
    linear_combination this
  obtain ⟨rfl, rfl⟩ := (core p q a m hp hq ha hqm hm hsq h4).2 hZ
  simpa using hq

theorem H2 : ∀ p N k : ℕ, p.Prime → 8 * k + 4 ≤ p → N = 2 * k * p + 1 →
    (p ∣ ∑ d ∈ N.divisors, d) → N ≠ 0 → N.Prime ∧ N + 1 = 2 * k * p := by
  intro p N k hp hk hNk hs hN0
  exfalso
  obtain ⟨q, a, m, hq, ha, rfl, hqm, hm, hsq⟩ := factor_of_dvd_sigma p _ hp hN0 hs
  have h4 : 4 * (q ^ a * m) < p * p := by nlinarith
  have hZ : ((q ^ a * m : ℕ) : ZMod p) = 1 := by
    rw [hNk]; push_cast; rw [ZMod.natCast_self]; ring
  exact (core p q a m hp hq ha hqm hm hsq h4).1 hZ

end MO461219Q32

theorem OMA.solution : OMA.R_mo_461219_R1_H1_R1_H1_R1.H1 :=
  MO461219Q32.H1
