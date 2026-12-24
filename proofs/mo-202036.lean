import OMAStatements.S_mo_202036

open OMA.S_mo_202036 Polynomial

private lemma p_one : P 1 = X + 2 := by
  simp [P, walks]
  ring

/-- Subtracting the second walk polynomial from the first gives the previous first polynomial. -/
private lemma walks_diff (n : ℕ) : P (n + 1) - (walks (n + 1)).2 = P n := by
  simp only [P, walks]
  ring

private lemma p_recurrence (n : ℕ) : P (n + 2) = P 1 * P (n + 1) - P n := by
  change (1 + X) * P (n + 1) + (walks (n + 1)).2 = _
  rw [p_one, ← walks_diff n]
  ring

private lemma walks_eval_zero (n : ℕ) :
    (P n).eval 0 = (n : ℤ) + 1 ∧ (walks n).2.eval 0 = 1 := by
  induction n with
  | zero => simp [P, walks]
  | succ n ih =>
      change ((1 + X) * P n + (walks n).2).eval 0 = ((n + 1 : ℕ) : ℤ) + 1 ∧
        (X * P n + (walks n).2).eval 0 = 1
      simp [ih.1, ih.2]

private lemma p_cassini (n : ℕ) : P n * P (n + 2) = P (n + 1)^2 - 1 := by
  induction n with
  | zero =>
      rw [p_recurrence 0]
      change (1 : R) * (P 1 * P 1 - 1) = P 1 ^ 2 - 1
      ring
  | succ n ih =>
      linear_combination ih + P (n + 1) * (p_recurrence (n + 1)) -
        P (n + 2) * (p_recurrence n)

theorem OMA.solution : type_of% @OMA.S_mo_202036.main := by
  refine ⟨rfl, p_one, ?_, ?_⟩
  · intro n
    refine ⟨?_, ⟨(P n).comp (X - 2), ?_⟩, p_cassini n⟩
    · intro h
      have he := (walks_eval_zero n).1
      rw [h, eval_zero] at he
      omega
    · simp [comp_assoc, sub_comp, p_one]
  · rintro ⟨q, hq⟩
    have h := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℤ))) hq
    simp at h
