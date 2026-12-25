import OMAStatements.S_mo_419830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419830.main := by
  have mul_rule : ∀ (K : Type) [Field K] (d : K → K), (∀ a b : K, d (a * b) = a * d b + d a * b) →
      ∀ a b : K, a ≠ 0 → b ≠ 0 → d (a * b) / (a * b) = d a / a + d b / b := by
    intro K _ d h a b ha hb
    rw [h]
    field_simp
    ring
  have one_rule : ∀ (K : Type) [Field K] (d : K → K), (∀ a b : K, d (a * b) = a * d b + d a * b) → d 1 = 0 := by
    intro K _ d h
    have := h 1 1
    simp at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ d h
    have h1 := one_rule K d h
    refine ⟨h1, mul_rule K d h, ?_, ?_⟩
    · intro a ha n
      induction n with
      | zero => simp [h1]
      | succ n ih =>
        rw [pow_succ, mul_rule K d h _ _ (pow_ne_zero n ha) ha, ih]
        push_cast
        ring
    · intro a b ha hb
      have := mul_rule K d h (a / b) b (div_ne_zero ha hb) hb
      rw [div_mul_cancel₀ a hb] at this
      rw [this]
      ring
  · intro f x hf h0
    exact deriv.log hf h0
  · intro K _ m r x hx P
    have hP : P.eval x ≠ 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hx i)
    refine ⟨hP, ?_⟩
    have key : ∀ s : Finset (Fin m),
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).derivative.eval x /
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).eval x = ∑ i ∈ s, (x - r i)⁻¹ := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        have h1 : x - r a ≠ 0 := sub_ne_zero.2 (hx a)
        have h2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).eval x ≠ 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using sub_ne_zero.2 (hx i)
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih, Polynomial.derivative_mul,
          Polynomial.derivative_X_sub_C]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, one_mul]
        field_simp
    exact key Finset.univ
  · intro K _ d h c a hc ha hdc
    rw [mul_rule K d h c a hc ha, hdc]
    simp
