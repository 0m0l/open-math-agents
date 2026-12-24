import OMAReductions.R_mo_168131_R1_H4_R1

open Finset Polynomial

private theorem stepC (j k : ℕ) :
    ((j+1).choose k : ℝ) * ((j+1+k).choose k : ℝ) * (j+1-(k : ℝ)) =
    (j.choose k : ℝ) * ((j+k).choose k : ℝ) * (j+1+(k : ℝ)) := by
  by_cases h : k ≤ j+1
  · have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq j k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at a
    push_cast at a
    have b := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq (j+k) k)
    rw [show j+k+1-k = j+1 by omega,show j+k+1 = j+1+k by omega] at b
    push_cast at b
    linear_combination - ((j+1+k).choose k : ℝ) * a - (j.choose k : ℝ) * b
  simp [Nat.choose_eq_zero_of_lt (show j+1 < k by omega),Nat.choose_eq_zero_of_lt (show j < k by omega)]

private theorem baseFactor (i : ℕ) :
    (∏ h ∈ range i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) =
      (-1 : ℝ)^i * ((i+1+i).choose i : ℝ) := by
  have top : (∏ h ∈ range i, ((h : ℝ)+1+(i+1))) =
      (i.factorial : ℝ) * ((i+1+i).choose i : ℝ) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.ascFactorial_eq_factorial_mul_choose (i+1) i)
    rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod,Nat.cast_mul] at e
    rw [← e]
    refine prod_congr rfl fun h _ => ?_
    push_cast
    ring
  have bot : (∏ h ∈ range i, ((h : ℝ)-i)) = (-1 : ℝ)^i * i.factorial := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.ascFactorial_eq_factorial_mul_choose 0 i)
    rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod,zero_add i,Nat.choose_self,mul_one] at e
    rw [← prod_range_reflect (fun h => (h : ℝ)-i), ← e]
    have cc : (-1 : ℝ)^i = ∏ _ ∈ range i, (-1 : ℝ) := by simp
    rw [cc,← prod_mul_distrib]
    refine prod_congr rfl fun h hh => ?_
    have lt := mem_range.mp hh
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [prod_div_distrib,top,bot]
  have z : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  rw [div_eq_iff (mul_ne_zero (by exact pow_ne_zero i (by norm_num)) z)]
  have e : (-1 : ℝ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  linear_combination - (i.factorial : ℝ) * ((i+1+i).choose i : ℝ) * e

theorem OMA.solution : OMA.R_mo_168131_R1_H4_R1.H1 := by
  unfold OMA.R_mo_168131_R1_H4_R1.H1
  intro c l i hi
  change i+1 ≤ l at hi
  induction l, hi using Nat.le_induction with
  | base =>
    rw [range_add_one,erase_insert (notMem_range_self),baseFactor]
    have a := Nat.choose_symm (show i ≤ i+1+i by omega)
    rw [show i+1+i-i = i+1 by omega] at a
    unfold c
    rw [Nat.choose_self, Nat.cast_one,one_mul,show i+1+(i+1) = i+1+i+1 by omega,
      Nat.choose_succ_succ,a]
    push_cast
    ring
  | succ l hl ih =>
    rw [range_add_one,erase_insert_of_ne (by omega),prod_insert (by simp),ih]
    have h : (l : ℝ)-i ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast (show i < l from hl)))
    have e : c (l+1) (i+1) * (l+1-((i+1 : ℕ) : ℝ)) =
        c l (i+1) * (l+1+((i+1 : ℕ) : ℝ)) := stepC l (i+1)
    rw [Nat.cast_add,Nat.cast_one] at e
    field_simp
    linear_combination -e
