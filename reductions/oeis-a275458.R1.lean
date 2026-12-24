import OMAStatements.S_oeis_a275458

namespace OMA.R_oeis_a275458_R1

def H1 : Prop :=
  ∀ b : ℕ → ℚ, b 0 = 1 →
    (∀ n : ℕ, ((3 * n + 2 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 * b (n + 1) =
      3 * ((9 * n + 4 : ℕ) : ℚ) * ((9 * n + 5 : ℕ) : ℚ) * ((9 * n + 7 : ℕ) : ℚ) * b n) →
    ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = b n

def H2 : Prop :=
  (∀ b : ℕ → ℚ, b 0 = 1 →
    (∀ n : ℕ, ((3 * n + 2 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 * b (n + 1) =
      3 * ((9 * n + 4 : ℕ) : ℚ) * ((9 * n + 5 : ℕ) : ℚ) * ((9 * n + 7 : ℕ) : ℚ) * b n) →
    ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = b n) →
  ∃ (d : ℕ) (P Q : MvPolynomial (Fin d) ℚ), MvPolynomial.constantCoeff Q = 1 ∧
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => 0)
      ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) = 1 ∧
    ∀ n : ℕ,
      ((3 * n + 2 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n + 1)
          ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) =
      3 * ((9 * n + 4 : ℕ) : ℚ) * ((9 * n + 5 : ℕ) : ℚ) * ((9 * n + 7 : ℕ) : ℚ) *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
          ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹)

section Helpers

private theorem ascPochhammer_eval_pos {c : ℚ} (hc : 0 < c) (n : ℕ) :
    0 < (ascPochhammer ℚ n).eval c := by
  induction n with
  | zero => simp [ascPochhammer_zero]
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private theorem a_zero : OMA.S_oeis_a275458.a 0 = 1 := by
  unfold OMA.S_oeis_a275458.a
  simp

private theorem a_recurrence (n : ℕ) :
    ((3 * n + 2 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 * OMA.S_oeis_a275458.a (n + 1) =
      3 * ((9 * n + 4 : ℕ) : ℚ) * ((9 * n + 5 : ℕ) : ℚ) * ((9 * n + 7 : ℕ) : ℚ) *
        OMA.S_oeis_a275458.a n := by
  unfold OMA.S_oeis_a275458.a
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      Nat.factorial_succ, pow_succ (729 : ℚ) n]
  have hden1 : (ascPochhammer ℚ n).eval (2 / 3 : ℚ) ≠ 0 :=
    (ascPochhammer_eval_pos (by norm_num : (0 : ℚ) < 2 / 3) n).ne'
  have hden2 : (n.factorial : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos n).ne'
  have hden3 : (2 / 3 : ℚ) + (n : ℚ) ≠ 0 := by positivity
  have hden4 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hden1, hden2, hden3, hden4]
  ring

private theorem eq_a_of_recurrence {b : ℕ → ℚ} (hb0 : b 0 = 1)
    (hbrec : ∀ n : ℕ, ((3 * n + 2 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ 2 * b (n + 1) =
      3 * ((9 * n + 4 : ℕ) : ℚ) * ((9 * n + 5 : ℕ) : ℚ) * ((9 * n + 7 : ℕ) : ℚ) * b n) :
    ∀ n : ℕ, b n = OMA.S_oeis_a275458.a n := by
  intro n
  induction n with
  | zero => rw [hb0, a_zero]
  | succ m ih =>
    have hcoeff_ne : ((3 * m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hcoeff_ne
    rw [hbrec m, a_recurrence m, ih]

private theorem a_one : OMA.S_oeis_a275458.a 1 = 210 := by
  have h := a_recurrence 0
  rw [a_zero] at h
  norm_num at h
  linarith

private theorem a_two : OMA.S_oeis_a275458.a 2 = 91728 := by
  have h := a_recurrence 1
  rw [a_one] at h
  norm_num at h
  linarith

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275458.main := by
  intro h1 h2
  rcases h2 h1 with ⟨d, P, Q, hQ1, h0, hrec⟩
  exact ⟨d, P, Q, by rw [hQ1]; norm_num, eq_a_of_recurrence h0 hrec⟩

end OMA.R_oeis_a275458_R1
