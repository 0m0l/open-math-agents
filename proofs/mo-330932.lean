import OMAStatements.S_mo_330932
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic

open Polynomial

namespace InverseBounds

variable {R : Type*} [CommRing R] [Nontrivial R]

lemma lower (m : ℕ) (q : R[X]) (h : X ^ (m + 1) ∣ (1 + X) * q - 1) :
    (∀ j : ℕ, j ≤ m → q.coeff j = (-1 : R) ^ j) ∧ m ≤ q.natDegree := by
  rw [add_mul, one_mul, X_pow_dvd_iff] at h
  have hc : ∀ j : ℕ, j ≤ m → q.coeff j = (-1 : R) ^ j := by
    simp only [coeff_sub, coeff_add, sub_eq_zero] at h
    intro j hj
    induction j with
    | zero => simpa using h 0 (Nat.succ_pos m)
    | succ j ih =>
      have e := h (j + 1) (Nat.lt_succ_of_le hj)
      rw [coeff_X_mul, coeff_one, if_neg (Nat.succ_ne_zero j)] at e
      rw [eq_neg_of_add_eq_zero_left e, ih (Nat.le_of_succ_le hj), pow_succ, mul_neg_one]
  refine ⟨hc, le_natDegree_of_ne_zero ?_⟩
  rw [hc m le_rfl]
  exact (isUnit_one.neg.pow m).ne_zero

lemma attain (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    let q : R[X] := ∑ j ∈ Finset.range (m + 1), C ((-1 : R) ^ j) * X ^ j
    X ^ (m + 1) ∣ (1 + X) * q - 1 ∧ q.natDegree = m := by
  intro q
  have hd : X ^ (m + 1) ∣ (1 + X) * q - 1 := by
    have he : q = ∑ j ∈ Finset.range (m + 1), (-X : R[X]) ^ j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
    rw [he, ← sub_neg_eq_add, mul_comm, geom_sum_mul_neg, sub_right_comm,
      sub_self, zero_sub, neg_pow]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  refine ⟨hd, le_antisymm ?_ (lower m q hd).2⟩
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

end InverseBounds

theorem OMA.solution : type_of% @OMA.S_mo_330932.main := by
  refine ⟨InverseBounds.lower, InverseBounds.attain ℤ, ?_, ?_⟩
  · intro n q h
    simpa only [ZMod.neg_eq_self_mod_two, one_pow] using InverseBounds.lower n q h
  · intro n
    simpa only [ZMod.neg_eq_self_mod_two, one_pow, map_one, one_mul] using
      InverseBounds.attain (ZMod 2) n
