import OMAStatements.S_mo_479067
import Mathlib

-- Problem: mo-479067
-- Upstream: https://mathoverflow.net/questions/479067
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_479067
open Finset Real

lemma monoP : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma rearr (N : ℕ) (h : 1 ≤ N) :
    (∏ k ∈ range N.primeFactors.card, Nat.nth Nat.Prime k) ≤ N ∧
    ∑ p ∈ N.primeFactors, (1 : ℝ) / p ≤
      ∑ k ∈ range N.primeFactors.card, (1 : ℝ) / Nat.nth Nat.Prime k := by
  let e := N.primeFactors.orderIsoOfFin rfl
  have hp (i : Fin N.primeFactors.card) := Nat.prime_of_mem_primeFactors (e i).property
  have hc : StrictMono (fun i => Nat.count Nat.Prime (e i).val) := by
    intro i j hij
    apply monoP.lt_iff_lt.mp
    dsimp
    rw [Nat.nth_count (hp i), Nat.nth_count (hp j)]
    exact e.strictMono hij
  have hl (i : Fin N.primeFactors.card) : Nat.nth Nat.Prime i.val ≤ (e i).val := by
    have hi : i.val ≤ Nat.count Nat.Prime (e i).val := by
      obtain ⟨i, hi⟩ := i
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        exact (ih (by omega)).trans_lt (hc (show (⟨i, by omega⟩ : Fin N.primeFactors.card) <
          ⟨i+1, hi⟩ from Fin.mk_lt_mk.mpr (by omega)))
    exact (monoP.monotone hi).trans_eq (Nat.nth_count (hp i))
  constructor
  · apply le_trans _ (Nat.le_of_dvd h (Nat.prod_primeFactors_dvd N))
    rw [prod_range, ← prod_finset_coe (fun p : ℕ => p)]
    refine LE.le.trans_eq ?_ (e.toEquiv.prod_comp (fun i => i.val))
    exact prod_le_prod' fun i _ => hl i
  · rw [sum_range, ← sum_finset_coe (fun p : ℕ => (1 : ℝ) / p)]
    refine (e.toEquiv.sum_comp (fun i => (1 : ℝ) / i.val)).symm.trans_le ?_
    apply sum_le_sum
    intro i _
    exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.prime_nth_prime i.val).pos)
      (by exact_mod_cast hl i)

lemma gap (k : ℕ) : 2 * (k+1) + 1 ≤ Nat.nth Nat.Prime (k+1) := by
  induction k with
  | zero =>
    exact Nat.nth_prime_one_eq_three.ge
  | succ k ih =>
    have ht := monoP (show k+1 < k+1+1 by omega)
    obtain ⟨a, ha⟩ := (Nat.prime_nth_prime (k+1)).odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := (Nat.prime_nth_prime (k+1+1)).odd_of_ne_two (by omega)
    omega

lemma harmonic (m : ℕ) :
    ∑ k ∈ range (m+1+1), (1 : ℝ) / Nat.nth Nat.Prime k ≤
      1 + log (m+1 : ℝ) / 2 := by
  induction m with
  | zero =>
    norm_num [sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    have hm : 0 < (m : ℝ) + 1 := by positivity
    have hn : 0 < (m : ℝ) + 1 + 1 := by positivity
    have hp : 2 * ((m : ℝ) + 1 + 1) ≤ Nat.nth Nat.Prime (m+1+1) := by
      exact_mod_cast (show 2 * (m+1+1) ≤ Nat.nth Nat.Prime (m+1+1) by have := gap (m+1); omega)
    have ht := Real.log_le_sub_one_of_pos (div_pos hm hn)
    rw [log_div hm.ne' hn.ne'] at ht
    have he : ((m : ℝ)+1)/(m+1+1) - 1 = -2 * (1 / (2 * (m+1+1))) := by
      field_simp
      ring
    rw [he] at ht
    linarith [one_div_le_one_div_of_le (by positivity) hp]

lemma bound (N : ℕ) (h : 8 ≤ N) :
    ∑ p ∈ N.primeFactors, (1 : ℝ) / p ≤
      log (log N) + 1 / log (log N) := by
  obtain ⟨prodH, sumH⟩ := rearr N (by omega)
  apply sumH.trans
  have hn : (2 : ℝ)^3 ≤ N := by exact_mod_cast h
  have hx := Real.log_le_log (by positivity) hn
  rw [log_pow] at hx
  norm_num at hx
  have hy : 1 < log N := by linarith [Real.log_two_gt_d9]
  have hz := Real.log_pos hy
  have aux : 5/4 + log (log N) / 2 ≤ log (log N) + 1 / log (log N) := by
    field_simp
    nlinarith [sq_nonneg (4 * log (log N) - 5)]
  apply le_trans _ aux
  generalize N.primeFactors.card = m at prodH ⊢
  match m with
  | 0 => simp only [range_zero, sum_empty]; linarith
  | 1 => norm_num [Nat.nth_prime_zero_eq_two]; linarith
  | m+2 =>
    apply (harmonic m).trans
    have hh : 2^(m+2) ≤ N := by
      apply le_trans _ prodH
      simpa using (prod_le_prod' (s := range (m+2)) (f := fun _ => 2)
        (g := Nat.nth Nat.Prime) fun i _ => (Nat.prime_nth_prime i).two_le)
    have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ)^(m+2))
      (show (2 : ℝ)^(m+2) ≤ N by exact_mod_cast hh)
    rw [log_pow] at hl
    push_cast at hl
    have hm : (m : ℝ)+1 ≤ 3/2 * log N := by
      nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) m]
    have ht := Real.log_le_log (by positivity) hm
    rw [log_mul (by norm_num) (by linarith)] at ht
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)]

end OMA.Aux_mo_479067

theorem OMA.solution : type_of% @OMA.S_mo_479067.main := by
  refine ⟨?_, OMA.Aux_mo_479067.rearr, OMA.Aux_mo_479067.bound⟩
  intro N f g h
  have hs (p : ℕ) (hp : p ∈ N.primeFactors) : f p ^ 2 ≤ 4 := by
    nlinarith [abs_le.mp (h p hp).1]
  constructor
  · rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro p hp
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p), ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    obtain ⟨hl, hu⟩ := abs_le.mp (h p hp).2
    exact abs_le.mpr ⟨by linarith [hs p hp], by nlinarith [sq_nonneg (f p)]⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hs p hp) (Nat.cast_nonneg p)
