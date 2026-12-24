import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1

-- Credit: @JinhyeokYun
/-! A quantitative version of the odd prime-power case of the primitive
divisor theorem. The contribution of *all* the old prime powers divides
q (A + 1), by lifting the exponent. This also works for an arbitrary even
base and with an arbitrary power of two in the index. -/

namespace OrderTower1052

/-- If D pays for the new prime powers, the old part costs at most q (A + 1). -/
theorem old_part {A q D : ℕ} (he : 2 ∣ A) (ho : Odd q) (hD : 0 < D)
    (cover : ∀ p : ℕ, p.Prime → p ∣ A ^ q + 1 → ¬p ∣ A + 1 →
      (A ^ q + 1).factorization p ≤ D.factorization p) :
    A ^ q + 1 ∣ (A + 1) * q * D := by
  have hq := ho.pos
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ A ^ q + 1
    · rw [Nat.factorization_mul (by positivity) hD.ne', Finsupp.add_apply]
      by_cases hb : p ∣ A + 1
      · have ne : ¬p ∣ A := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hb)
        have po := hp.odd_of_ne_two (by rintro rfl; exact ne he)
        let _ : Fact p.Prime := ⟨hp⟩
        have eq := padicValNat.pow_add_pow po hb ne ho
        rw [one_pow] at eq
        rw [Nat.factorization_mul (Nat.succ_ne_zero _) hq.ne', Finsupp.add_apply,
          Nat.factorization_def _ hp, Nat.factorization_def _ hp,
          Nat.factorization_def _ hp]
        exact eq.le.trans (Nat.le_add_right _ _)
      · exact (cover p hp hd hb).trans (Nat.le_add_left _ _)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private theorem growth {A q : ℕ} (hA : 3 ≤ A) (hq : 3 ≤ q) :
    (A + 1) * q ≤ A ^ q := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h := Nat.pow_le_pow_left hA 2
    nlinarith only [hA, Nat.mul_le_mul_right A h]
  | succ q hq ih =>
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right A ih)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left (A + 1) (show q + 1 ≤ q * A by nlinarith)

theorem fresh {A q : ℕ} (he : 2 ∣ A) (ho : Odd q) (hA : 3 ≤ A) (hq : 3 ≤ q) :
    ∃ p : ℕ, p.Prime ∧ p ∣ A ^ q + 1 ∧ ¬p ∣ A + 1 := by
  by_contra! bad
  have h := old_part (D := 1) he ho Nat.one_pos
    (fun p hp hd hb => (hb (bad p hp hd)).elim)
  rw [mul_one] at h
  have small := Nat.le_of_dvd (by have := ho.pos; positivity) h
  have := growth hA hq
  omega

/-- An index of the form 2^t q^(j+1). It suffices that the previous
power is at least three, so the order-six exception cannot intervene. -/
theorem tower {x q t j : ℕ} (hx : 2 ∣ x) (hp : q.Prime) (hne : q ≠ 2)
    (large : 3 ≤ x ^ (2 ^ t * q ^ j)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ x ^ (2 ^ t * q ^ (j+1)) + 1 ∧
      orderOf (x : ZMod p) = 2 * (2 ^ t * q ^ (j+1)) := by
  have hq := hp.two_le
  have ho := hp.odd_of_ne_two hne
  let m := 2 ^ t * q ^ j
  have hm : 0 < m := by unfold m; positivity
  have he : 2 ∣ x ^ m := hx.trans (dvd_pow_self x hm.ne')
  obtain ⟨p, pp, hd, old⟩ := fresh he ho large (by omega)
  rw [← pow_mul] at hd
  have pn : p ≠ 2 := by
    rintro rfl
    have dv := hx.trans (dvd_pow_self x (Nat.mul_pos hm hp.pos).ne')
    omega
  rw [pow_succ q, ← mul_assoc]
  refine ⟨p, pp, pn, hd, ?_⟩
  have hneg : (x : ZMod p) ^ (m * q) + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h1 : (x : ZMod p) ^ (m * q) = -1 := eq_neg_of_add_eq_zero_left hneg
  change orderOf (x : ZMod p) = 2 * (m * q)
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
  · rw [mul_comm, pow_mul, h1]
    norm_num
  intro r hr dr
  have alt : r = 2 ∨ r = q := by
    rcases hr.dvd_mul.mp dr with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    rcases hr.dvd_mul.mp h with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
          (hr.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
  rcases alt with rfl | rfl
  · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    intro h
    rw [h] at hneg
    have d2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at hneg ⊢; exact hneg)
    exact pn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d2)
  · rw [← mul_assoc, Nat.mul_div_cancel _ hp.pos, mul_comm, pow_mul]
    intro sq
    apply old
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    obtain ⟨k, hk⟩ := ho
    rw [pow_mul, hk, pow_succ, pow_mul, sq, one_pow, one_mul] at hneg
    exact hneg

end OrderTower1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1.H1 := by
  intro n hn ha q j hq hnq hj div
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hi : 1 ≤ i := by omega
  have large : 3 ≤ 2 ^ (2 ^ 0 * q ^ i) := by
    rw [pow_zero, one_mul]
    have hqi : 2 ≤ q ^ i :=
      hq.two_le.trans (by simpa using Nat.pow_le_pow_right hq.pos hi)
    exact le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hqi)
  obtain ⟨p, pp, pn, hd, hor⟩ := OrderTower1052.tower (dvd_refl 2) hq hnq large
  rw [pow_zero, one_mul] at hd hor
  obtain ⟨k, hk⟩ := div
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha : Odd (q ^ (i+1) * k))).2
  have h2 : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.2.ne'⟩
    by_contra h
    exact ha.pos.ne' (Nat.factorization_eq_zero_of_not_dvd h)
  have dl : p ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun l => 1 + l ^ n.factorization l) h2)
    rw [hk, pow_mul, add_comm]
    apply hd.trans
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2 ^ (q ^ (i+1))) 1
  have dn := (pp.dvd_mul.mp dl).resolve_left
    (fun h => pn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨pp, dn, hn.2.ne'⟩, hor⟩
