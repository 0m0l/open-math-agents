import OMAReductions.R_oeis_a258945_R1

open OMA.S_oeis_a258945

private lemma even_zeta : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
  have h := hasSum_zeta_two.mul_left (1 / 4 : ℝ)
  have he : (fun k : ℕ => (1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2)) =
      fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 := by
    funext k; push_cast; field_simp; ring
  rw [he, show (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 by ring] at h
  exact h

private lemma odd_zeta : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
  have hinj : Function.Injective (fun k : ℕ => (2 * k + 1 : ℕ)) := by
    intro a b h
    have h' : 2 * a = 2 * b := Nat.succ.inj h
    omega
  have hsm : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    (hasSum_zeta_two.summable).comp_injective hinj
  have h := tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) even_zeta.summable hsm
  rw [even_zeta.tsum_eq, hasSum_zeta_two.tsum_eq] at h
  have h2 := hsm.hasSum
  rw [show (∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 8 by linarith] at h2
  exact h2

private lemma alt_zeta : HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (n : ℝ) ^ 2) (-(Real.pi ^ 2 / 12)) := by
  have he : HasSum (fun k : ℕ => (-1 : ℝ) ^ (2 * k) / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have key : (fun k : ℕ => (-1 : ℝ) ^ (2 * k) / ((2 * k : ℕ) : ℝ) ^ 2) =
        fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 := by
      funext k; rw [pow_mul, neg_one_sq, one_pow, one_div]
    rw [key]; exact even_zeta
  have ho : HasSum (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (-(Real.pi ^ 2 / 8)) := by
    have key : (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
        fun k : ℕ => -((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
      funext k; rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_div]
    rw [key]; exact odd_zeta.neg
  have h := HasSum.even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n / (n : ℝ) ^ 2) he ho
  rwa [show Real.pi ^ 2 / 24 + -(Real.pi ^ 2 / 8) = -(Real.pi ^ 2 / 12) by ring] at h

private lemma shifted : HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (-(Real.pi ^ 2 / 12)) := by
  have h := (hasSum_nat_add_iff' 1).mpr alt_zeta
  simpa using h

private lemma norm_summable :
    Summable (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2‖) := by
  have h := (summable_nat_add_iff 1).mpr (hasSum_zeta_two.summable)
  simpa [norm_div, norm_pow, norm_neg, norm_one, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2)] using h

theorem OMA.solution : OMA.R_oeis_a258945_R1.H2 := by
  show doubleSum = Real.pi ^ 4 / 1440
  unfold doubleSum
  have hm := tsum_mul_tsum_of_summable_norm norm_summable norm_summable
  rw [shifted.tsum_eq] at hm
  have hfactor : (fun p : ℕ × ℕ => (-1 : ℝ) ^ ((p.1 + 1) + (p.2 + 1)) /
      ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ 2)) =
      fun z : ℕ × ℕ => ((-1 : ℝ) ^ (z.1 + 1) / ((z.1 : ℝ) + 1) ^ 2) *
        ((-1 : ℝ) ^ (z.2 + 1) / ((z.2 : ℝ) + 1) ^ 2) := by
    funext z; rw [pow_add, mul_pow, mul_div_mul_comm]
  rw [hfactor, ← hm]
  ring
