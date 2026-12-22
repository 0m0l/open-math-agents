import OMAReductions.R_oeis_a000961_R4

/-! The congruence of the problem holds modulo `m` exactly when it holds modulo every
prime-power part `q ^ v_q(m)` of `m`. Modulo one such part the local Euler power-sum count
(the argument of the merged proof `proofs/oeis-a000961.R1.H1.lean`, repeated below) turns it
into `r ≡ φ(r) [MOD q]` for the cofactor `r = m / q ^ v_q(m)`, that is `q ∣ r - φ(r)`. -/

namespace OMA.P_oeis_a000961_R4_H1

/-- Indicator of not being divisible by `p`. -/
def g (p k : ℕ) : ℕ := if p ∣ k then 0 else 1

theorem sum_g_block (p : ℕ) (hp : p.Prime) (a : ℕ) :
    (∑ j ∈ Finset.range p, g p (p * a + j)) = p - 1 := by
  calc
    _ = ∑ j ∈ Finset.range p, if j = 0 then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [g, Nat.dvd_add_right (dvd_mul_right p a), Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
    _ = p - 1 := by simp [Finset.sum_ite, Finset.filter_ne', hp.pos]

theorem sum_g (p : ℕ) (hp : p.Prime) (s : ℕ) :
    (∑ k ∈ Finset.range (p * s), g p k) = (p - 1) * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, sum_g_block p hp s]
    ring

theorem pow_mod (p e t k : ℕ) (hp : p.Prime) (ht : 0 < t) (hc : p.Coprime t) :
    ((k ^ (p ^ (e + 1) * t).totient : ℕ) : ZMod (p ^ (e + 1))) = (g p k : ZMod (p ^ (e + 1))) := by
  have hq : (p ^ (e + 1)).Coprime t := Nat.Coprime.pow_left _ hc
  rw [Nat.totient_mul hq]
  by_cases hk : p ∣ k
  · simp only [g, hk, if_true, Nat.cast_zero]
    rw [ZMod.natCast_eq_zero_iff]
    have hφt : 0 < t.totient := Nat.totient_pos.mpr ht
    have hle : e + 1 ≤ (p ^ (e + 1)).totient * t.totient := by
      rw [Nat.totient_prime_pow_succ hp]
      have h1 : e < 2 ^ e := Nat.lt_two_pow_self
      have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have h3 : 1 ≤ p - 1 := by have := hp.two_le; omega
      calc e + 1 ≤ p ^ e := by omega
        _ = p ^ e * 1 * 1 := by ring
        _ ≤ p ^ e * (p - 1) * t.totient := by gcongr; omega
    exact (pow_dvd_pow_of_dvd hk (e + 1)).trans (pow_dvd_pow k hle)
  · simp only [g, hk, if_false, Nat.cast_one]
    have hkq : k.Coprime (p ^ (e + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk)))
    have := (Nat.ModEq.pow_totient hkq).pow t.totient
    rw [← pow_mul, one_pow] at this
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr this |>.trans (by simp)

/-- The congruence modulo the prime-power part `p ^ (e + 1)` of `p ^ (e + 1) * t`. -/
theorem local_iff (p e t : ℕ) (hp : p.Prime) (ht : 0 < t) (hc : p.Coprime t) :
    ((∑ k ∈ Finset.range (p ^ (e + 1) * t), k ^ (p ^ (e + 1) * t).totient) ≡
      (p ^ (e + 1) * t).totient [MOD p ^ (e + 1)]) ↔ t ≡ t.totient [MOD p] := by
  have hq : (p ^ (e + 1)).Coprime t := Nat.Coprime.pow_left _ hc
  -- The power sum is congruent to the number of non-multiples of p.
  have hsum : (∑ k ∈ Finset.range (p ^ (e + 1) * t), k ^ (p ^ (e + 1) * t).totient)
      ≡ p ^ e * ((p - 1) * t) [MOD p ^ (e + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum]
    rw [Finset.sum_congr rfl (fun k _ => pow_mod p e t k hp ht hc), ← Nat.cast_sum]
    congr 1
    rw [show p ^ (e + 1) * t = p * (p ^ e * t) by ring, sum_g p hp]
    ring
  have htot : (p ^ (e + 1) * t).totient = p ^ e * ((p - 1) * t.totient) := by
    rw [Nat.totient_mul hq, Nat.totient_prime_pow_succ hp]; ring
  have hp0 : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hcop : Nat.gcd p (p - 1) = 1 :=
    (Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)
  rw [htot] at hsum ⊢
  constructor
  · intro h
    have h2 := hsum.symm.trans h
    rw [pow_succ] at h2
    have h3 := Nat.ModEq.mul_left_cancel' hp0 h2
    exact Nat.ModEq.cancel_left_of_coprime hcop h3
  · intro h
    refine hsum.trans ?_
    rw [pow_succ]
    exact Nat.ModEq.mul_left' _ (Nat.ModEq.mul_left _ h)

/-- At a prime `q ∣ m`: the congruence modulo `q ^ v_q(m)` is the divisor condition on the cofactor. -/
theorem prime_part_iff (m q : ℕ) (hm0 : m ≠ 0) (hq : q.Prime) (hqm : q ∣ m) :
    ((∑ k ∈ Finset.range m, k ^ m.totient) ≡ m.totient [MOD q ^ m.factorization q]) ↔
      q ∣ m / q ^ m.factorization q - (m / q ^ m.factorization q).totient := by
  have hv : 0 < m.factorization q := hq.factorization_pos_of_dvd hm0 hqm
  have hrpos : 0 < m / q ^ m.factorization q := Nat.ordCompl_pos q hm0
  have hcop : q.Coprime (m / q ^ m.factorization q) := Nat.coprime_ordCompl hq hm0
  have hmr : q ^ m.factorization q * (m / q ^ m.factorization q) = m :=
    Nat.ordProj_mul_ordCompl_eq_self m q
  generalize m / q ^ m.factorization q = r at hrpos hcop hmr ⊢
  obtain ⟨e, he⟩ : ∃ e, m.factorization q = e + 1 := ⟨m.factorization q - 1, by omega⟩
  rw [he] at hmr ⊢
  have key := local_iff q e r hq hrpos hcop
  rw [hmr] at key
  rw [key, Nat.ModEq.comm]
  exact Nat.modEq_iff_dvd' (Nat.totient_le r)

/-- A congruence modulo `m ≠ 0` is the same as the congruences modulo its prime-power parts. -/
theorem modEq_iff_prime_parts (m a b : ℕ) (hm0 : m ≠ 0) :
    a ≡ b [MOD m] ↔ ∀ q : ℕ, q.Prime → q ∣ m → a ≡ b [MOD q ^ m.factorization q] := by
  constructor
  · intro h q _ _
    exact h.of_dvd (Nat.ordProj_dvd m q)
  · intro h
    rw [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    have hpm : p ∣ m := (dvd_pow_self p hk.ne').trans hpk
    have hle : k ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm0).mp hpk
    have hloc := Nat.modEq_iff_dvd.mp (h p hp hpm)
    rw [Int.natCast_dvd] at hloc
    exact (pow_dvd_pow p hle).trans hloc

end OMA.P_oeis_a000961_R4_H1

open OMA.P_oeis_a000961_R4_H1 in
theorem OMA.solution : OMA.R_oeis_a000961_R4.H1 := by
  intro m hm
  have hm0 : m ≠ 0 := hm.ne'
  change (∑ k ∈ Finset.range m, k ^ m.totient) ≡ m.totient [MOD m] ↔ _
  rw [modEq_iff_prime_parts _ _ _ hm0]
  exact forall_congr' fun q => imp_congr_right fun hq =>
    imp_congr_right fun hqm => prime_part_iff m q hm0 hq hqm
