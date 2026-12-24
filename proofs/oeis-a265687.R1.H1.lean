import OMAReductions.R_oeis_a265687_R1

-- Step oeis-a265687.R1.H1: hypothesis H1 of reduction oeis-a265687.R1
-- Credit: @Stewasev
-- H1 := {k : ℕ | OMA.S_oeis_a265687.P k ∧ k % 4 = 1}.Finite

private lemma le_two_mul_T (n : ℕ) : n ≤ 2 * OMA.S_oeis_a265687.T n := by
  unfold OMA.S_oeis_a265687.T
  split_ifs <;> omega

private lemma le_two_pow_mul_T_iter (j : ℕ) : ∀ n : ℕ, n ≤ 2 ^ j * OMA.S_oeis_a265687.T^[j] n := by
  induction j with
  | zero =>
    intro n
    simp
  | succ j ih =>
    intro n
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
    calc
      n ≤ 2 * OMA.S_oeis_a265687.T n := le_two_mul_T n
      _ ≤ 2 * (2 ^ j * OMA.S_oeis_a265687.T^[j] (OMA.S_oeis_a265687.T n)) :=
        Nat.mul_le_mul_left 2 (ih (OMA.S_oeis_a265687.T n))

private lemma T_iter_three_mod_four (m : ℕ) :
    OMA.S_oeis_a265687.T^[3] (4 * m + 1) = 3 * m + 1 := by
  have h1 : OMA.S_oeis_a265687.T (4 * m + 1) = 12 * m + 4 := by
    unfold OMA.S_oeis_a265687.T
    rw [if_neg (by omega)]
    omega
  have h2 : OMA.S_oeis_a265687.T (12 * m + 4) = 6 * m + 2 := by
    unfold OMA.S_oeis_a265687.T
    rw [if_pos (by omega)]
    omega
  have h3 : OMA.S_oeis_a265687.T (6 * m + 2) = 3 * m + 1 := by
    unfold OMA.S_oeis_a265687.T
    rw [if_pos (by omega)]
    omega
  change OMA.S_oeis_a265687.T (OMA.S_oeis_a265687.T (OMA.S_oeis_a265687.T (4 * m + 1))) = 3 * m + 1
  rw [h1, h2, h3]

theorem OMA.solution : OMA.R_oeis_a265687_R1.H1 := by
  unfold OMA.R_oeis_a265687_R1.H1
  refine (Set.finite_Iio 4096).subset ?_
  intro k hk
  simp only [Set.mem_setOf_eq] at hk
  obtain ⟨⟨h3, hex, hall⟩, hmod⟩ := hk
  have hrk : OMA.S_oeis_a265687.T^[OMA.S_oeis_a265687.steps k] k = 1 :=
    Nat.sInf_mem hex
  set r := OMA.S_oeis_a265687.steps k with hr_def
  have hr_lt : r < 12 := by
    by_cases hle : r ≤ 3
    · omega
    · have h3lt : 3 < r := by omega
      have hcond := hall 3 (by omega) h3lt
      obtain ⟨m, hm⟩ : ∃ m, k = 4 * m + 1 := ⟨k / 4, by omega⟩
      have hm1 : 1 ≤ m := by omega
      rw [hm, T_iter_three_mod_four] at hcond
      push_cast at hcond
      have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
      have hr' : (r : ℤ) < 12 := by nlinarith
      exact_mod_cast hr'
  have hk_le : k ≤ 2 ^ r * 1 := by
    simpa [hrk] using le_two_pow_mul_T_iter r k
  have hpow : 2 ^ r < 4096 := by
    have : 2 ^ r < 2 ^ 12 := Nat.pow_lt_pow_right (by omega) hr_lt
    omega
  simp only [Set.mem_Iio]
  omega
