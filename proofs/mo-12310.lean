import OMAStatements.S_mo_12310
import Mathlib

open Finset Polynomial

theorem OMA.key2 {R : Type} [Fintype R] [DecidableEq R] (d : R → ℕ) (k : ℕ) :
    2 * ((((univ : Finset R).powersetCard k).filter fun T => (∑ j ∈ T, d j) % 2 = 1).card : ℤ) =
    (Nat.choose (Fintype.card R) k : ℤ) - ∑ T ∈ (univ : Finset R).powersetCard k, ∏ j ∈ T, ((-1 : ℤ) ^ (d j)) := by
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  have hc : (Nat.choose (Fintype.card R) k : ℤ) = ∑ T ∈ (univ : Finset R).powersetCard k, (1 : ℤ) := by
    simp [Finset.card_powersetCard]
  rw [hc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  split_ifs with h
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr h)]; norm_num
  · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega))]; norm_num

theorem OMA.key4 {R : Type} [Fintype R] [DecidableEq R] (d : R → ℕ) (k : ℕ) :
    coeff (∏ j, (1 + C ((-1 : ℤ) ^ (d j)) * X)) k =
    ∑ T ∈ (univ : Finset R).powersetCard k, ∏ j ∈ T, ((-1 : ℤ) ^ (d j)) := by
  rw [Finset.prod_one_add, finset_sum_coeff]
  have : ∀ t : Finset R, (∏ i ∈ t, (C ((-1 : ℤ) ^ (d i)) * X)) = C (∏ i ∈ t, (-1 : ℤ) ^ (d i)) * X ^ t.card := by
    intro t
    rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  simp_rw [this, coeff_C_mul_X_pow]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp_all [eq_comm]

theorem OMA.key3 {R : Type} [Fintype R] [DecidableEq R] (d : R → ℕ) :
    ∏ j, (1 + C ((-1 : ℤ) ^ (d j)) * X) =
    ((1 - X) ^ ((univ.filter fun j => d j % 2 = 1).card) * (1 + X) ^ (Fintype.card R - (univ.filter fun j => d j % 2 = 1).card) : ℤ[X]) := by
  have : ∀ j, (1 + C ((-1 : ℤ) ^ (d j)) * X) = if d j % 2 = 1 then (1 - X) else (1 + X) := by
    intro j
    split_ifs with h
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr h)]; simp; ring
    · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega))]; simp
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset R)) (fun j => d j % 2 = 1)
  rw [Finset.card_univ] at this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [OMA.S_mo_12310.oddCount, OMA.S_mo_12310.oddColumns]
  rw [OMA.key2 (OMA.S_mo_12310.degreeInto adj S), ← OMA.key3, OMA.key4]
