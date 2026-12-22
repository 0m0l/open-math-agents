import OMAStatements.S_oeis_a392002
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset PowerSeries
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_oeis_a392002.main := fun n => by
  let size (m : Fin n → Fin 2 → Fin (n + 1)) := ∑ j : Fin n, ∑ c : Fin 2, (j.1 + 1) * (m j c).1
  let colour (m : Fin n → Fin 2 → Fin (n + 1)) := ∑ j : Fin n, ∑ c : Fin 2, c.1 * (m j c).1
  let base (q : ℚ) (j : ℕ) (c : Fin 2) : PowerSeries ℚ := C (q ^ c.1) * X ^ (j + 1)
  let weighted (q : ℚ) : PowerSeries ℚ := ∏ j : Fin n, ∏ c : Fin 2, ∑ k : Fin (n + 1), base q j.1 c ^ k.1
  have cw (q : ℚ) : coeff n (weighted q) =
      ∑ m : Fin n → Fin 2 → Fin (n + 1), if size m = n then q ^ colour m else 0 := by
    dsimp [weighted]
    simp_rw [Fintype.prod_sum, map_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [base, mul_pow, ← map_pow C, ← pow_mul, prod_mul_distrib, ← map_prod C,
      prod_pow_eq_pow_sum, coeff_C_mul, coeff_X_pow]
    change q ^ colour m * (if n = size m then 1 else 0) = _
    by_cases h : size m = n
    · rw [if_pos h.symm, if_pos h, mul_one]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  have cc : coeff n (weighted 1) - coeff n (weighted (-1)) = 2 * (OMA.S_oeis_a392002.a n : ℚ) := by
    rw [cw, cw, ← sum_sub_distrib, OMA.S_oeis_a392002.a, Finset.card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    change (if size m = n then (1 : ℚ) ^ colour m else 0) - (if size m = n then (-1 : ℚ) ^ colour m else 0) =
      2 * ((if size m = n ∧ colour m % 2 = 1 then 1 else 0 : ℕ) : ℚ)
    by_cases h : size m = n
    · simp only [h, if_true, one_pow, true_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rcases Nat.mod_two_eq_zero_or_one (colour m) with hm | hm
      · rw [← Nat.div_add_mod (colour m) 2, hm, pow_add, pow_mul]; norm_num
      · rw [← Nat.div_add_mod (colour m) 2, hm, pow_add, pow_mul]; norm_num
    · simp [h]
  have tpc : ∀ {ι : Type} (s : Finset ι) (f g : ι → PowerSeries ℚ),
      (∀ i ∈ s, trunc (n + 1) (f i) = trunc (n + 1) (g i)) →
      trunc (n + 1) (∏ i ∈ s, f i) = trunc (n + 1) (∏ i ∈ s, g i) := by
    classical
    intro ι s f g h
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, ← trunc_trunc_mul_trunc, h i (mem_insert_self i s),
        ih fun j hj => h j (mem_insert_of_mem hj), trunc_trunc_mul_trunc]
  have cg (q : ℚ) : coeff n (weighted q) = coeff n (∏ j : Fin n, ∏ c : Fin 2, (1 - base q j.1 c)⁻¹) := by
    have ht : trunc (n + 1) (weighted q) = trunc (n + 1) (∏ j : Fin n, ∏ c : Fin 2, (1 - base q j.1 c)⁻¹) := by
      refine tpc _ _ _ fun j _ => tpc _ _ _ fun c _ => ?_
      let y := base q j.1 c
      change trunc (n + 1) (∑ k : Fin (n + 1), y ^ k.1) = trunc (n + 1) ((1 - y)⁻¹)
      have hy : constantCoeff (1 - y) ≠ 0 := by simp [y, base, map_pow, zero_pow (Nat.succ_ne_zero j.1)]
      have hg : (∑ k : Fin (n + 1), y ^ k.1) = (1 - y ^ (n + 1)) * (1 - y)⁻¹ := by
        rw [Fin.sum_univ_eq_sum_range, eq_mul_inv_iff_mul_eq hy]; exact geom_sum_mul_neg y (n + 1)
      have hp : y ^ (n + 1) = (X : PowerSeries ℚ) ^ (n + 1) * (C (q ^ c.1) ^ (n + 1) * X ^ (j.1 * (n + 1))) := by
        change (C (q ^ c.1) * X ^ (j.1 + 1) : PowerSeries ℚ) ^ (n + 1) = _
        rw [mul_pow, ← pow_mul (X : PowerSeries ℚ), show (j.1 + 1) * (n + 1) = (n + 1) + j.1 * (n + 1) by ring, pow_add]; ring
      rw [hg, sub_mul, one_mul, map_sub, hp, mul_assoc, trunc_X_pow_self_mul, sub_zero]
    simpa only [coeff_trunc, if_pos (Nat.lt_succ_self n)] using congrArg (fun p : Polynomial ℚ => p.coeff n) ht
  have uf (j : ℕ) : (∏ c : Fin 2, (1 - base 1 j c)⁻¹) = ((1 - (X : PowerSeries ℚ) ^ (j + 1))⁻¹) ^ 2 := by simp [base]
  have sf (j : ℕ) : (∏ c : Fin 2, (1 - base (-1) j c)⁻¹) = (1 - (X : PowerSeries ℚ) ^ (2 * (j + 1)))⁻¹ := by
    let y := (X : PowerSeries ℚ) ^ (j + 1)
    rw [Fin.prod_univ_two]
    simp only [base, Fin.val_zero, Fin.val_one, pow_zero, pow_one, map_one, one_mul, map_neg, neg_mul, sub_neg_eq_add]
    rw [← PowerSeries.mul_inv_rev, show (1 + y) * (1 - y) = 1 - y ^ 2 by ring,
      show y ^ 2 = (X : PowerSeries ℚ) ^ (2 * (j + 1)) by dsimp [y]; rw [← pow_mul, mul_comm (j + 1) 2]]
  rw [cg, cg] at cc
  simp_rw [uf, sf] at cc
  rw [Fin.prod_univ_eq_prod_range (fun j => ((1 - (X : PowerSeries ℚ) ^ (j + 1))⁻¹) ^ 2) n,
    Fin.prod_univ_eq_prod_range (fun j => (1 - (X : PowerSeries ℚ) ^ (2 * (j + 1)))⁻¹) n] at cc
  rw [map_sub]
  linarith
