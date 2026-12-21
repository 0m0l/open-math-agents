import OMAReductions.R_Irrational_irrational_e_plus_pi_R1_H2_R1
open Finset

private lemma tail_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 < ((n : ℝ)+1) * ((n.factorial : ℝ) * Real.exp 1 -
      (n.factorial : ℝ) * ∑ i ∈ range (n+1), (1 : ℝ) / i.factorial) ∧
    ((n : ℝ)+1) * ((n.factorial : ℝ) * Real.exp 1 -
      (n.factorial : ℝ) * ∑ i ∈ range (n+1), (1 : ℝ) / i.factorial) < 2 := by
  let S : ℝ := ∑ i ∈ range (n+1), (1 : ℝ) / i.factorial
  have hp : (0 : ℝ) < n.factorial := by positivity
  have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp1 : (0 : ℝ) < (n+1).factorial := by positivity
  have hp2 : (0 : ℝ) < (n+1+1).factorial := by positivity
  have hl : S + 1 / ((n+1).factorial : ℝ) + 1 / ((n+1+1).factorial : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) (n+1+1+1)
    rw [sum_range_succ, sum_range_succ] at h
    simpa only [one_pow, S] using h
  have hu : Real.exp 1 ≤ S + ((n+1 : ℕ) + 1 : ℝ) / ((n+1).factorial * (n+1) : ℝ) := by
    have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
      (show 0 < n+1 by omega)
    simpa only [one_pow, one_mul, S, Nat.cast_add, Nat.cast_one] using h
  change 1 < ((n : ℝ)+1) * ((n.factorial : ℝ) * Real.exp 1 - (n.factorial : ℝ) * S) ∧
    ((n : ℝ)+1) * ((n.factorial : ℝ) * Real.exp 1 - (n.factorial : ℝ) * S) < 2
  have hp1' : ((n+1).factorial : ℝ) = ((n : ℝ)+1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hp2' : ((n+1+1).factorial : ℝ) = (((n : ℝ)+1)+1) * ((n : ℝ)+1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; rw [hp1']; ring
  rw [hp1', hp2'] at hl
  rw [hp1'] at hu
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hl' : 1 / (((n : ℝ)+1) * n.factorial) +
      1 / ((((n : ℝ)+1)+1) * ((n : ℝ)+1) * n.factorial) ≤ Real.exp 1 - S := by
    linarith
  have hu' : Real.exp 1 - S ≤ (((n : ℝ)+1)+1) / (((n : ℝ)+1) * n.factorial * ((n : ℝ)+1)) := by
    push_cast at hu
    linarith
  have hmul : 0 ≤ (((n : ℝ)+1) * n.factorial) := by positivity
  constructor
  · calc
      1 < 1 + 1 / ((n : ℝ)+2) := by
        have : (0 : ℝ) < 1 / ((n : ℝ)+2) := by positivity
        linarith
      _ = (((n : ℝ)+1) * n.factorial) *
          (1 / (((n : ℝ)+1) * n.factorial) +
            1 / ((((n : ℝ)+1)+1) * ((n : ℝ)+1) * n.factorial)) := by
              field_simp
              ; ring
      _ ≤ (((n : ℝ)+1) * n.factorial) * (Real.exp 1 - S) := mul_le_mul_of_nonneg_left hl' hmul
      _ = _ := by ring
  · calc
      _ = (((n : ℝ)+1) * n.factorial) * (Real.exp 1 - S) := by ring
      _ ≤ (((n : ℝ)+1) * n.factorial) *
          ((((n : ℝ)+1)+1) / (((n : ℝ)+1) * n.factorial * ((n : ℝ)+1))) :=
        mul_le_mul_of_nonneg_left hu' hmul
      _ = ((n : ℝ)+2) / ((n : ℝ)+1) := by field_simp; ring
      _ < 2 := (div_lt_iff₀ hn').mpr (by
        have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        linarith)

private lemma scaled_sum (n : ℕ) :
    ∃ z : ℤ, (z : ℝ) = (n.factorial : ℝ) * ∑ i ∈ range (n+1), (1 : ℝ) / i.factorial := by
  refine ⟨(∑ i ∈ range (n+1), n.factorial / i.factorial : ℕ), ?_⟩
  change ((↑(∑ i ∈ range (n+1), n.factorial / i.factorial : ℕ) : ℝ)) = _
  rw [Nat.cast_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hd := Nat.factorial_dvd_factorial (show i ≤ n by simpa using hi)
  rw [Nat.cast_div hd (by exact_mod_cast (Nat.factorial_ne_zero i))]
  ring


private theorem factorial_fract :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      let t := ((n : ℝ) + 1) * Int.fract ((n.factorial : ℝ) * Real.exp 1)
      1 < t ∧ t < 2 := by
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨hl, hu⟩ := tail_bounds n hn
  obtain ⟨z, hz⟩ := scaled_sum n
  let s : ℝ := (n.factorial : ℝ) * Real.exp 1 - (z : ℝ)
  have hlow : 0 < s := by
    dsimp [s]
    rw [hz]
    have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hn'.le h
    linarith
  have hhi : s < 1 := by
    dsimp [s] at *
    rw [hz]
    have hn' : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 ≤ n + 1 by omega)
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    linarith
  have hf : Int.fract ((n.factorial : ℝ) * Real.exp 1) = s := by
    apply Int.fract_eq_iff.mpr
    refine ⟨hlow.le, hhi, z, ?_⟩
    dsimp [s]
    ring
  dsimp
  rw [hf]
  dsimp [s]
  rw [hz]
  exact ⟨hl, hu⟩

theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1_H2_R1.H1 := factorial_fract
