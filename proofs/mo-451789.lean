import OMAStatements.S_mo_451789
import Mathlib

-- mo-451789: the binomial expansion of iterated ad by induction with the Pascal rule; in
-- characteristic p the middle binomial coefficients vanish, and iterating gives p ^ k.

namespace OMA.P_mo_451789

open OMA.S_mo_451789

theorem expand (R : Type) [Ring R] (x y : R) (m : ℕ) :
    (ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
      (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have key := Finset.sum_choose_succ_mul (R := R)
      (fun i j => (-1 : R) ^ i * x ^ j * y * x ^ i) m
    have c1 : ∀ i : ℕ, ∀ n : ℕ, ((-1 : R) ^ i * (n : R)) = (n : R) * (-1 : R) ^ i := by
      intro i n
      exact ((Nat.cast_commute n _).eq).symm
    have lhs : ∀ i ∈ Finset.range (m + 1 + 1),
        (-1 : R) ^ i * ((m + 1).choose i : R) * x ^ (m + 1 - i) * y * x ^ i =
          ((m + 1).choose i : R) * ((-1 : R) ^ i * x ^ (m + 1 - i) * y * x ^ i) := by
      intro i _
      rw [c1]; noncomm_ring
    rw [Finset.sum_congr rfl lhs, key]
    unfold ad
    rw [Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : m + 1 - i = m - i + 1 := by simp at hi; omega
      rw [hi', pow_succ']
      have hx : Commute x ((-1 : R) ^ i * (m.choose i : R)) :=
        ((Commute.neg_one_right x).pow_right i).mul_right (Nat.cast_commute _ x).symm
      rw [c1]
      calc x * ((m.choose i : R) * (-1 : R) ^ i * x ^ (m - i) * y * x ^ i)
          = (x * ((m.choose i : R) * (-1 : R) ^ i)) * x ^ (m - i) * y * x ^ i := by
            noncomm_ring
        _ = ((m.choose i : R) * (-1 : R) ^ i * x) * x ^ (m - i) * y * x ^ i := by
            rw [← c1, hx.eq, c1]
        _ = (m.choose i : R) * ((-1 : R) ^ i * (x * x ^ (m - i)) * y * x ^ i) := by
            noncomm_ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [c1, pow_succ, pow_succ]
      noncomm_ring

theorem char_p (R : Type) [Ring R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] (x y : R) :
    (ad x)^[p] y = ad (x ^ p) y := by
  rw [expand]
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have mid : ∑ i ∈ Finset.range q,
      (-1 : R) ^ (i + 1) * ((q + 1).choose (i + 1) : R) * x ^ (q + 1 - (i + 1)) * y *
        x ^ (i + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp at hi
    have : (((q + 1).choose (i + 1) : ℕ) : R) = 0 := by
      rw [CharP.cast_eq_zero_iff R (q + 1)]
      exact hp.out.dvd_choose_self (by omega) (by omega)
    rw [this]; simp
  rw [mid, zero_add]
  have hneg : (-1 : R) ^ (q + 1) = -1 := neg_one_pow_char R (q + 1)
  simp only [hneg, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self,
    Nat.sub_zero, pow_zero, mul_one, one_mul]
  unfold ad
  noncomm_ring

end OMA.P_mo_451789

theorem OMA.solution : type_of% @OMA.S_mo_451789.main := by
  refine ⟨OMA.P_mo_451789.expand, OMA.P_mo_451789.char_p, ?_⟩
  intro R _ p _ _ x y k
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    have hf : (OMA.S_mo_451789.ad x)^[p ^ k] = OMA.S_mo_451789.ad (x ^ (p ^ k)) :=
      funext ih
    rw [pow_succ, Function.iterate_mul, hf, OMA.P_mo_451789.char_p, ← pow_mul]
