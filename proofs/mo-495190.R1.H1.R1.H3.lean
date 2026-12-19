import OMAReductions.R_mo_495190_R1_H1_R1
import Mathlib

-- Step mo-495190.R1.H1.R1.H3
-- Credit: @shingokmg
-- Method: let d be the order of q modulo p^k. It divides φ(p^k) = p^(k-1)(p-1); reducing to
-- p^2 shows p(p-1) divides d; and q^(p-1) = 1 + p a with p not dividing a (else the order mod p^2
-- would divide p-1), so by ZMod.orderOf_one_add_mul_prime the power q^(p-1) has order p^(k-1),
-- which divides d. Coprimality of p^(k-1) and p-1 finishes.

theorem OMA.solution : OMA.R_mo_495190_R1_H1_R1.H3 := by
  intro p q k hp hodd hk h2
  have hp2 : p ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) even_two
  have := Fact.mk hp
  have hpos2 : 0 < (p ^ 2).totient := Nat.totient_pos.mpr (pow_pos hp.pos 2)
  have hfin : IsOfFinOrder (q : ZMod (p ^ 2)) := orderOf_pos_iff.mp (by rw [h2]; exact hpos2)
  have hcop2 : q.Coprime (p ^ 2) := (ZMod.isUnit_iff_coprime q (p ^ 2)).mp hfin.isUnit
  have hcop : q.Coprime p := Nat.Coprime.coprime_dvd_right (dvd_pow_self p two_ne_zero) hcop2
  have hcopk : q.Coprime (p ^ k) := Nat.Coprime.pow_right k hcop
  -- (A) the order divides φ(p^k)
  have hA : orderOf (q : ZMod (p ^ k)) ∣ (p ^ k).totient := by
    apply orderOf_dvd_of_pow_eq_one
    have := Nat.ModEq.pow_totient hcopk
    rw [← Nat.cast_pow, (ZMod.natCast_eq_natCast_iff _ _ _).mpr this, Nat.cast_one]
  -- (B) φ(p^2) divides the order
  have hdvd2 : p ^ 2 ∣ p ^ k := pow_dvd_pow p hk
  have hB : (p ^ 2).totient ∣ orderOf (q : ZMod (p ^ k)) := by
    rw [← h2]
    have := orderOf_map_dvd (ZMod.castHom hdvd2 (ZMod (p ^ 2))).toMonoidHom (q : ZMod (p ^ k))
    simpa [map_natCast] using this
  -- (C) p^(k-1) divides the order
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hferm : (q : ℤ) ^ (p - 1) ≡ 1 [ZMOD p] :=
    Int.ModEq.pow_card_sub_one_eq_one hp
      ((Int.isCoprime_iff_gcd_eq_one).mpr (by rw [Int.gcd_natCast_natCast]; exact hcop))
  obtain ⟨a, ha⟩ := Int.ModEq.dvd hferm.symm
  have ha' : (q : ℤ) ^ (p - 1) = 1 + p * a := by linarith
  have hna : ¬ (p : ℤ) ∣ a := by
    rintro ⟨b, rfl⟩
    have hq1 : (q : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
      have e := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) ha'
      push_cast at e
      rw [e]
      have hz : ((p : ZMod (p ^ 2))) * (p * b) = (((p ^ 2 : ℕ) : ZMod (p ^ 2))) * b := by
        push_cast; ring
      rw [hz, ZMod.natCast_self, zero_mul, add_zero]
    have hle := orderOf_le_of_pow_eq_one (by have := hp.two_le; omega) hq1
    rw [h2, Nat.totient_prime_pow hp (by norm_num), show 2 - 1 = 1 from rfl, pow_one] at hle
    have h3 := hp.two_le
    have h4 := Nat.le_of_mul_le_mul_right (by rwa [one_mul] : p * (p - 1) ≤ 1 * (p - 1))
      (by omega : 0 < p - 1)
    omega
  have hC : p ^ n ∣ orderOf (q : ZMod (p ^ (n + 1))) := by
    have hord : orderOf ((q : ZMod (p ^ (n + 1))) ^ (p - 1)) = p ^ n := by
      have e := congrArg (Int.cast : ℤ → ZMod (p ^ (n + 1))) ha'
      push_cast at e
      rw [e]
      exact ZMod.orderOf_one_add_mul_prime hp hp2 a hna n
    rw [← hord]
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  rw [Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel] at hA ⊢
  rw [Nat.totient_prime_pow hp (by norm_num)] at hB
  have hpm : p - 1 ∣ orderOf (q : ZMod (p ^ (n + 1))) := (dvd_mul_left _ _).trans hB
  have hcp : Nat.Coprime (p ^ n) (p - 1) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_self_sub_right hp.one_lt.le]
    simp
  exact Nat.dvd_antisymm hA (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp hC hpm)
