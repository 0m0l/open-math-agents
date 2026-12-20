import OMAReductions.R_mse_3587363_R2

-- Reduction mse-3587363.R2.H4.R1 of step mse-3587363.R2.H4
-- Credit: @samuelmichelich (Codex, gpt-6.2-sol)

namespace OMA.R_mse_3587363_R2_H4_R1

/-- A prime-exponent power is a fixed point of the prime-power map modulo the square. -/
private theorem iterate_pow_mod_square {e : ℕ} (he : e.Prime) (m : ℕ) :
    Nat.ModEq (e ^ 2) ((m ^ e) ^ e) (m ^ e) := by
  by_cases hm : e ∣ m
  · have hd : e ^ 2 ∣ m ^ e :=
      (pow_dvd_pow e he.two_le).trans (pow_dvd_pow_of_dvd hm e)
    have hz := Nat.modEq_zero_iff_dvd.mpr hd
    have hp := hz.pow e
    rw [zero_pow he.ne_zero] at hp
    exact hp.trans hz.symm
  · have hc : m.Coprime (e ^ 2) := (he.coprime_iff_not_dvd.mpr hm).symm.pow_right 2
    have hpow := Nat.ModEq.pow_totient hc
    rw [show (e ^ 2).totient = e * (e - 1) by
      simpa using Nat.totient_prime_pow_succ he 1] at hpow
    have hexp : e * e = e + e * (e - 1) := by
      calc
        _ = e * ((e - 1) + 1) := by rw [Nat.sub_add_cancel he.pos]
        _ = _ := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [← pow_mul, hexp, pow_add]
    simpa only [mul_one] using (Nat.ModEq.refl (m ^ e)).mul hpow

/-- A necessary congruence when there are at least two multiples of the exponent in the factorial. -/
private theorem displacement_mod_square {n p m e : ℕ} (he : e.Prime) (hn : e + e ≤ n)
    (h : n.factorial + p = m ^ e) : Nat.ModEq (e ^ 2) (p ^ e) p := by
  have hdiv : e ^ 2 ∣ n.factorial :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial he.pos le_rfl) 2).trans (by
      simpa only [pow_two] using
        (Nat.factorial_mul_factorial_dvd_factorial_add e e).trans
          (Nat.factorial_dvd_factorial hn))
  have hzero := Nat.modEq_zero_iff_dvd.mpr hdiv
  have hmp : Nat.ModEq (e ^ 2) (m ^ e) p := by
    rw [← h]
    simpa only [zero_add] using hzero.add_right p
  exact ((hmp.pow e).symm.trans (iterate_pow_mod_square he m)).trans hmp

/-- The displacement prime and the large prime divisor give a lower bound on the base.
Compare this with the factorial after splitting its product at half the index. -/
private theorem exponent_le_half {n p m e q : ℕ} (hn : 8 ≤ n) (he : 5 ≤ e)
    (hp : p.Prime) (hp3 : 3 < p) (hpn : p < n) (hnp : n < 2 * p)
    (hq : q.Prime) (hqn : n + 2 < q) (hqm : q ∣ m)
    (heq : n.factorial + p = m ^ e) : e + e ≤ n := by
  have hpm : p ∣ m := hp.dvd_of_dvd_pow (by
    rw [← heq]
    exact dvd_add (Nat.dvd_factorial hp.pos hpn.le) (dvd_refl p))
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, zero_pow (by omega : e ≠ 0)] at heq
    omega
  have hpq : p * q ≤ m := Nat.le_of_dvd hm
    (((Nat.coprime_primes hp hq).mpr (by omega)).mul_dvd_of_dvd_of_dvd hpm hqm)
  let k := n / 2
  have hkadd : k + (n - k) = n := by dsimp [k]; omega
  have hlen : n - k ≤ k + 1 := by dsimp [k]; omega
  have hfac : n.factorial ≤ n * (k * n) ^ k := by
    have hsplit := Nat.factorial_mul_ascFactorial k (n - k)
    have htail := Nat.ascFactorial_le_pow_add k (n - k)
    rw [hkadd] at hsplit htail
    calc
      _ = k.factorial * (k + 1).ascFactorial (n - k) := hsplit.symm
      _ ≤ k ^ k * n ^ (n - k) := Nat.mul_le_mul k.factorial_le_pow htail
      _ ≤ k ^ k * n ^ (k + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hlen)
      _ = _ := by rw [pow_succ, mul_pow]; ac_rfl
  have hbase : k * n ≤ m :=
    (Nat.mul_le_mul (by dsimp [k]; omega : k ≤ p) (by omega : n ≤ q)).trans hpq
  have hlarge : n + p < m := by
    have htwo := (Nat.mul_le_mul (by omega : 2 ≤ p) (by omega : n ≤ q)).trans hpq
    omega
  have hpositive : 0 < (k * n) ^ k := Nat.pow_pos (Nat.mul_pos (by dsimp [k]; omega) (by omega))
  by_contra! h
  have hlt : n.factorial + p < m ^ e := calc
    _ ≤ n * (k * n) ^ k + p := Nat.add_le_add_right hfac _
    _ ≤ n * (k * n) ^ k + p * (k * n) ^ k := by
      apply Nat.add_le_add_left
      simpa using Nat.mul_le_mul_left p (show 1 ≤ (k * n) ^ k from hpositive)
    _ = (n + p) * (k * n) ^ k := by rw [Nat.add_mul]
    _ < m * (k * n) ^ k := Nat.mul_lt_mul_of_pos_right hlarge hpositive
    _ ≤ m * m ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = m ^ (k + 1) := by rw [pow_succ']
    _ ≤ m ^ e := Nat.pow_le_pow_right hm (by dsimp [k]; omega)
  exact (ne_of_lt hlt) heq

/-- Finite modular exclusion. Compute n!/p modulo p^4 by iterating over n for each prime p. -/
def H1 : Prop :=
  ∀ n p : ℕ, 8 ≤ n → n ≤ 15000 → p.Prime → 3 < p → p < n → n < 2 * p →
    ¬ p ^ 5 ∣ n.factorial + p

/-- Remaining large-n cases after bounding the exponent and applying two necessary congruences. -/
def H2 : Prop :=
  ∀ n p m e : ℕ, 15000 < n → 5 ≤ e → e.Prime → e + e ≤ n →
    p.Prime → 3 < p → p < n → n < 2 * p →
    (∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ m) →
    p ^ 5 ∣ n.factorial + p → Nat.ModEq (e ^ 2) (p ^ e) p → n.factorial + p ≠ m ^ e

theorem main : H1 → H2 → OMA.R_mse_3587363_R2.H4 := by
  intro hfinite htail n p m e hn he heprime hp hp3 hpn hnp _ hq heq
  have hpm : p ∣ m := hp.dvd_of_dvd_pow (by
    rw [← heq]
    exact dvd_add (Nat.dvd_factorial hp.pos hpn.le) (dvd_refl p))
  have hp5 : p ^ 5 ∣ n.factorial + p := by
    rw [heq]
    exact (pow_dvd_pow p he).trans (pow_dvd_pow_of_dvd hpm e)
  by_cases hsmall : n ≤ 15000
  · exact hfinite n p hn hsmall hp hp3 hpn hnp hp5
  · obtain ⟨q, hqprime, hqn, hqm⟩ := hq
    have hhalf := exponent_le_half hn he hp hp3 hpn hnp hqprime hqn hqm heq
    exact htail n p m e (Nat.lt_of_not_ge hsmall) he heprime hhalf hp hp3 hpn hnp
      ⟨q, hqprime, hqn, hqm⟩ hp5 (displacement_mod_square heprime hhalf heq) heq

end OMA.R_mse_3587363_R2_H4_R1
