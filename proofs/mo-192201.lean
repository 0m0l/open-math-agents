import OMAStatements.S_mo_192201
import Mathlib

open Polynomial Finset

lemma OMA.prod_eq_desc (n : ℕ) :
    (∏ i ∈ range n, (X - C (i : ℚ))) = descPochhammer ℚ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, descPochhammer_succ_right]; simp

lemma OMA.binom_eval (n m : ℕ) :
    (OMA.S_mo_192201.binomPoly n).eval (m : ℚ) = (m.choose n : ℚ) := by
  unfold OMA.S_mo_192201.binomPoly
  rw [eval_mul, eval_C, OMA.prod_eq_desc, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

lemma OMA.coeff_eq (f : ℚ[X]) (n : ℕ) :
    OMA.S_mo_192201.newtonCoeff f n = (fwdDiff (1 : ℚ))^[n] f.eval 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold OMA.S_mo_192201.newtonCoeff
  refine sum_congr rfl fun k hk => ?_
  simp [zsmul_eq_mul]

lemma OMA.hockey (m n : ℕ) :
    ∑ k ∈ range (m + 1), k.choose n = (m + 1).choose (n + 1) := by
  induction m with
  | zero => simp [Nat.choose_succ_succ]
  | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ (m + 1) n]; ring

lemma OMA.newton (f : ℚ[X]) (k N : ℕ) (hN : f.natDegree ≤ N) :
    f.eval (k : ℚ) = ∑ n ∈ range (N + 1), (k.choose n : ℚ) * (fwdDiff (1 : ℚ))^[n] f.eval 0 := by
  have h := shift_eq_sum_fwdDiff_iter (h := (1 : ℚ)) f.eval k 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at h
  rw [h]
  have h1 : ∑ n ∈ range (k + 1), (k.choose n : ℚ) * (fwdDiff (1 : ℚ))^[n] f.eval 0
      = ∑ n ∈ range (k + N + 1), (k.choose n : ℚ) * (fwdDiff (1 : ℚ))^[n] f.eval 0 := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx
      simp only [mem_range, not_lt] at hx
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h2 : ∑ n ∈ range (N + 1), (k.choose n : ℚ) * (fwdDiff (1 : ℚ))^[n] f.eval 0
      = ∑ n ∈ range (k + N + 1), (k.choose n : ℚ) * (fwdDiff (1 : ℚ))^[n] f.eval 0 := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx
      simp only [mem_range, not_lt] at hx
      rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)]; simp
  rw [h1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_192201.main := by
  intro f m
  have hR : ∑ k ∈ range (m + 1), f.eval (k : ℚ) = ∑ n ∈ range (f.natDegree + 1),
      ((m + 1).choose (n + 1) : ℚ) * (fwdDiff (1 : ℚ))^[n] f.eval 0 := by
    rw [sum_congr rfl fun k _ => OMA.newton f k f.natDegree le_rfl, sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [← sum_mul, ← OMA.hockey m n]
    push_cast
    rfl
  rw [hR]
  unfold OMA.S_mo_192201.newtonDivide
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [eval_mul, eval_C, OMA.binom_eval, OMA.coeff_eq]
  have key : ((m + 1 : ℕ) : ℚ) * (m.choose n : ℚ) = ((m + 1).choose (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m n
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination (fwdDiff (1 : ℚ))^[n] f.eval 0 * key
