import OMAStatements.S_mo_495190
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith

/-! The four base cases retain the exact prime and size requirements. For
exponents at least two the same witness lifts from the square, including
for twice an odd prime power. -/

namespace OMA.R_mo_495190_R2

private theorem order_dvd_totient {q n : ℕ} [NeZero n] (hq : q.Coprime n) :
    orderOf (q : ZMod n) ∣ n.totient := by
  rw [← ZMod.coe_unitOfCoprime q hq, orderOf_units, ← ZMod.card_units_eq_totient,
    ← Nat.card_eq_fintype_card]
  exact orderOf_dvd_natCard _

private theorem order_cast_dvd {m n : ℕ} (h : m ∣ n) (q : ℕ) :
    orderOf (q : ZMod m) ∣ orderOf (q : ZMod n) := by
  simpa using orderOf_map_dvd (ZMod.castHom h (ZMod m)).toMonoidHom (q : ZMod n)

private theorem coprime_of_full_order {q n : ℕ} (hn : 0 < n)
    (h : orderOf (q : ZMod n) = n.totient) : q.Coprime n := by
  apply (ZMod.isUnit_iff_coprime q n).mp
  apply IsUnit.of_pow_eq_one (pow_orderOf_eq_one _)
  rw [h]
  exact (Nat.totient_pos.mpr hn).ne'

/-- The same integer witness has full order at every higher power. -/
private theorem lift_from_square {p q k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hsq : orderOf (q : ZMod (p ^ 2)) = (p ^ 2).totient) (hk : 2 ≤ k) :
    orderOf (q : ZMod (p ^ k)) = (p ^ k).totient := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hφ : (p ^ 2).totient = p * (p - 1) := by
    rw [show 2 = 1 + 1 by decide, Nat.totient_prime_pow_succ hp, pow_one]
  have hqp : q.Coprime p := (coprime_of_full_order (pow_pos hp.pos 2) hsq).coprime_dvd_right
    (dvd_pow_self _ (by decide))
  have hnot : (q : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hsq, hφ] at hd
    have hh := Nat.le_of_dvd hp1 hd
    have hlt := Nat.mul_lt_mul_of_pos_right hp.one_lt hp1
    simp only [one_mul] at hlt
    omega
  have hqnz : (q : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime _ _).mpr hqp).ne_zero
  have hz : (((q : ℤ) ^ (p - 1) - 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one hqnz)
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hae : (q : ℤ) ^ (p - 1) = 1 + p * a := by linarith
  have hcast (n : ℕ) : (q : ZMod n) ^ (p - 1) = 1 + p * (a : ZMod n) := by
    simpa only [Int.cast_pow, Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_mul]
      using congrArg (fun t : ℤ => (t : ZMod n)) hae
  have han : ¬ (p : ℤ) ∣ a := by
    rintro ⟨b, hb⟩
    apply hnot
    rw [hcast, hb, Int.cast_mul, Int.cast_natCast, ← mul_assoc, ← pow_two,
      ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]
  have hd₁ := order_cast_dvd (pow_dvd_pow p hk) q
  rw [hsq, hφ] at hd₁
  have hd₂ : p ^ j ∣ orderOf (q : ZMod (p ^ (j + 1))) := by
    rw [← ZMod.orderOf_one_add_mul_prime hp hp2 a han j, ← hcast]
    exact orderOf_pow_dvd _
  have hc : (p ^ j).Coprime (p - 1) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_self_sub_right hp.pos]
    simp
  apply Nat.dvd_antisymm (order_dvd_totient (hqp.pow_right _))
  rw [Nat.totient_prime_pow_succ hp]
  exact hc.mul_dvd_of_dvd_of_dvd hd₂ (dvd_trans (dvd_mul_left _ _) hd₁)

private theorem totient_twice_of_odd {m : ℕ} (hm : Odd m) :
    (2 * m).totient = m.totient := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]

private theorem order_twice_eq {q m : ℕ} (hq : Odd q) (hm : Odd m) :
    orderOf (q : ZMod (2 * m)) = orderOf (q : ZMod m) := by
  apply Nat.dvd_antisymm _ (order_cast_dvd (dvd_mul_left _ _) q)
  apply orderOf_dvd_of_pow_eq_one
  have hq1 : (q : ZMod 2) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    simpa [Nat.ModEq] using Nat.odd_iff.mp hq
  let crt := ZMod.chineseRemainder (Nat.coprime_two_left.mpr hm)
  apply crt.injective
  rw [map_pow, map_natCast, map_one]
  exact Prod.ext (by change (q : ZMod 2) ^ _ = 1; simp [hq1]) (pow_orderOf_eq_one _)

private theorem witness_of_modulus_eq {m n : ℕ} (h : m = n)
    (hw : ∃ q : ℕ, q.Prime ∧ q < m ∧ orderOf (q : ZMod m) = m.totient) :
    ∃ q : ℕ, q.Prime ∧ q < n ∧ orderOf (q : ZMod n) = n.totient := by
  cases h
  exact hw

def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p.totient

def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  ∃ q : ℕ, q.Prime ∧ q < 2 * p ∧ orderOf (q : ZMod (2 * p)) = (2 * p).totient

def H3 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  ∃ q : ℕ, q.Prime ∧ q < p ^ 2 ∧ orderOf (q : ZMod (p ^ 2)) = (p ^ 2).totient

def H4 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  ∃ q : ℕ, q.Prime ∧ q < 2 * p ^ 2 ∧
    orderOf (q : ZMod (2 * p ^ 2)) = (2 * p ^ 2).totient

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_495190.main := by
  rintro h₁ h₂ h₃ h₄ n (rfl | ⟨p, k, hp, hodd, hk, rfl | rfl⟩)
  · refine ⟨3, by decide, by decide, ?_⟩
    change orderOf (3 : ZMod 4) = Nat.totient 4
    rw [show Nat.totient 4 = 2 by decide]
    apply orderOf_eq_prime_pow (p := 2) (n := 0) <;> decide
  · by_cases hk₁ : k = 1
    · exact witness_of_modulus_eq (by rw [hk₁, pow_one]) (h₁ p hp hodd)
    · obtain ⟨q, hq, hlt, horder⟩ := h₃ p hp hodd
      have hk₂ : 2 ≤ k := by omega
      have hp₂ : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hodd
      exact ⟨q, hq, hlt.trans_le (Nat.pow_le_pow_right hp.pos hk₂),
        lift_from_square hp hp₂ horder hk₂⟩
  · by_cases hk₁ : k = 1
    · exact witness_of_modulus_eq (by rw [hk₁, pow_one]) (h₂ p hp hodd)
    · obtain ⟨q, hq, hlt, horder⟩ := h₄ p hp hodd
      have hk₂ : 2 ≤ k := by omega
      have hp₂ : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hodd
      have hcop := coprime_of_full_order (Nat.mul_pos (by decide) (pow_pos hp.pos 2)) horder
      have hqo : Odd q := Nat.coprime_two_left.mp
        (hcop.coprime_dvd_right (dvd_mul_right 2 (p ^ 2))).symm
      rw [order_twice_eq hqo hodd.pow, totient_twice_of_odd hodd.pow] at horder
      refine ⟨q, hq, hlt.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos hk₂)), ?_⟩
      rw [order_twice_eq hqo hodd.pow, totient_twice_of_odd hodd.pow]
      exact lift_from_square hp hp₂ horder hk₂

end OMA.R_mo_495190_R2
