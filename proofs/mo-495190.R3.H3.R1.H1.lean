import OMAReductions.R_mo_495190_R3_H3_R1

/-!
# Safe primes

When p = 2r + 1 with r an odd prime, p - 4 is the negative of a
nonzero square modulo p. Its r-th power is -1, so some prime factor
also has r-th power different from 1. This factor lies strictly
between 1 and p - 1, ruling out order two as well.
-/

namespace OMA.SafePrimeFactor

theorem detect {p r a : ℕ} (ha : 0 < a) (h : (a : ZMod p)^r ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ (q : ZMod p)^r ≠ 1 := by
  induction a using induction_on_primes with
  | zero => omega
  | one => simp at h
  | prime_mul q a hq ih =>
    by_cases he : (q : ZMod p)^r = 1
    · rw [Nat.cast_mul, mul_pow, he, one_mul] at h
      obtain ⟨u,hu,hd,hh⟩ := ih (Nat.pos_of_mul_pos_left ha) h
      exact ⟨u, hu, dvd_mul_of_dvd_right hd _, hh⟩
    · exact ⟨q, hq, dvd_mul_right _ _, he⟩

theorem small_factor {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (ho : Odd r) (he : p = 2*r+1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ p-4 ∧ orderOf (q : ZMod p) = p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hr2 := hr.two_le
  have hp4 : 4 < p := by omega
  have hpr : p-1 = 2*r := by omega
  have hnz {a : ℕ} (ha : 0 < a) (hb : a < p) : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hb.not_ge (Nat.le_of_dvd ha hd)
  have htwo : (2 : ZMod p) ≠ 0 := by
    simpa using hnz (a := 2) (by decide) (by omega)
  have hneg : ((↑(p-4) : ZMod p))^r ≠ 1 := by
    have heq : (↑(p-4) : ZMod p) = -(2^2) := by
      rw [Nat.cast_sub hp4.le, ZMod.natCast_self]
      norm_num
    rw [heq, ho.neg_pow, ← pow_mul, ← hpr, ZMod.pow_card_sub_one_eq_one htwo]
    intro hh
    apply htwo
    linear_combination -hh
  obtain ⟨q,hq,hd,hh⟩ := detect (Nat.sub_pos_of_lt hp4) hneg
  have hq1 := hq.one_lt
  have hq4 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp4) hd
  have hsq : (q : ZMod p)^2 ≠ 1 := by
    rw [sq_ne_one_iff]
    constructor
    · intro h
      have h' : (q : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : q < p),
        Nat.mod_eq_of_lt hp.one_lt] at h'
      omega
    · intro h
      apply hnz (a := q+1) (by omega) (by omega)
      simp [h]
  refine ⟨q,hq,hd,orderOf_eq_of_pow_and_pow_div_prime (by omega)
    (ZMod.pow_card_sub_one_eq_one (hnz hq.pos (by omega))) ?_⟩
  intro d hd' hdiv
  rw [hpr] at hdiv ⊢
  rcases hd'.dvd_mul.mp hdiv with ht | ht
  · have := (Nat.prime_dvd_prime_iff_eq hd' Nat.prime_two).mp ht
    subst d
    simpa using hh
  · have := (Nat.prime_dvd_prime_iff_eq hd' hr).mp ht
    subst d
    rw [Nat.mul_div_cancel _ hr.pos]
    exact hsq

end OMA.SafePrimeFactor

theorem OMA.solution : OMA.R_mo_495190_R3_H3_R1.H1 := by
  intro p r hp hr ho he
  exact OMA.SafePrimeFactor.small_factor hp hr ho he

