import OMAReductions.R_oeis_a120561_R1

/-!
# Proper divisors of eight Lucas numbers at power-of-two indices

Source problem: https://oeis.org/A120561
Divisor data: Blair Kelly, https://mersennus.net/fibonacci/lucas.txt
Credit: @kimihiro64, building on the merged R1 reduction.

The integral trace proof reduces indices up to 4096 to at most eleven
squarings. A divisor certificate needs neither a full factorization nor
primality of the divisor.
-/

namespace OMA.R_oeis_a120561_R1_H2_R1

open OMA.S_oeis_a120561

private def Q : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

private lemma sq_Q : Q ^ 2 = Q + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private lemma det_Q : Q.det = -1 := by
  norm_num [Q, Matrix.det_fin_two]

private lemma trace_lucas (n : ℕ) : Matrix.trace (Q ^ n) = (lucas n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.one_apply]
  | one => norm_num [lucas, Q, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  | more n hn hn1 =>
    have h : Q ^ (n + 2) = Q ^ (n + 1) + Q ^ n := by
      rw [pow_add, sq_Q, mul_add, mul_one, pow_succ]
    rw [h, Matrix.trace_add, hn1, hn]
    simp only [lucas, Nat.cast_add]

private lemma trace_square (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.trace (A * A) = Matrix.trace A ^ 2 - 2 * A.det := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private def vals : ℕ → ℤ
  | 0 => 3
  | a + 1 => vals a ^ 2 - 2

private lemma val_lucas (k : ℕ) : (lucas (2 ^ (k + 1)) : ℤ) = vals k := by
  induction k with
  | zero => norm_num [lucas, vals]
  | succ k hk =>
    have he : (2 : ℕ) ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [pow_succ, Nat.mul_two]
    have hd : (Q ^ ((2 : ℕ) ^ (k + 1))).det = 1 := by
      rw [Matrix.det_pow, det_Q, pow_succ', pow_mul]
      norm_num
    rw [he, ← trace_lucas, pow_add, trace_square, hd, trace_lucas, hk]
    norm_num [vals]

private lemma proper (k d : ℕ) (hk : 0 < k) (hd : 1 < d)
    (hdiv : (d : ℤ) ∣ vals (k - 1)) (hlt : (d : ℤ) < vals (k - 1)) :
    ¬ (lucas (2^k)).Prime := by
  have he := val_lucas (k - 1)
  rw [show k - 1 + 1 = k by omega] at he
  rw [← he] at hdiv hlt
  have hdn : d ∣ lucas (2^k) := Int.natCast_dvd_natCast.mp hdiv
  have hln : d < lucas (2^k) := by exact_mod_cast hlt
  intro h
  rcases h.eq_one_or_self_of_dvd d hdn with u | u <;> omega

set_option maxHeartbeats 8000000 in
/-- The published proper divisors for exponents 5 through 12. -/
theorem lucas_prefix (k : ℕ) (hl : 5 ≤ k) (hu : k ≤ 12) :
    ¬ (lucas (2^k)).Prime := by
  interval_cases k
  · exact proper 5 1087 (by decide) (by decide) (by norm_num [vals]) (by norm_num [vals])
  · exact proper 6 127 (by decide) (by decide) (by norm_num [vals]) (by norm_num [vals])
  · exact proper 7 119809 (by decide) (by decide) (by norm_num [vals]) (by norm_num [vals])
  · exact proper 8 34303 (by decide) (by decide) (by norm_num [vals]) (by norm_num [vals])
  · exact proper 9 21503 (by decide) (by decide) (by norm_num [vals]) (by norm_num [vals])
  · exact proper 10 85386449571091580927 (by decide) (by decide) (by norm_num [vals]) (by norm_num [vals])
  · exact proper 11 234602220005904383 (by decide) (by decide) (by norm_num [vals]) (by norm_num [vals])
  · exact proper 12 65241089 (by decide) (by decide) (by norm_num [vals]) (by norm_num [vals])

/-- The remaining odd exponents. -/
def H1 : Prop := ∀ k : ℕ, 13 ≤ k → Odd k → ¬ (lucas (2^k)).Prime

/-- The remaining even exponents. -/
def H2 : Prop := ∀ k : ℕ, 14 ≤ k → Even k → ¬ (lucas (2^k)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a120561_R1.H2 := by
  intro h₁ h₂ k hk
  by_cases h : k ≤ 12
  · exact lucas_prefix k hk h
  rcases Nat.even_or_odd k with he | ho
  · have h14 : 14 ≤ k := by obtain ⟨t, ht⟩ := he; omega
    exact h₂ k h14 he
  · exact h₁ k (by omega) ho

end OMA.R_oeis_a120561_R1_H2_R1

