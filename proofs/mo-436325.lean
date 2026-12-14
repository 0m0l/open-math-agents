import OMAStatements.S_mo_436325

open OMA.S_mo_436325

theorem OMA.solution : type_of% @OMA.S_mo_436325.main := by
  intro n G _ _ ρ P Q x
  constructor
  · intro h y hy
    have h0 := h (fun _ => 0) hy
    have h1 := h (fun _ => 1) hy
    change ∀ i, MvPolynomial.eval y (P i) = 0 * MvPolynomial.eval y (Q i) at h0
    change ∀ i, MvPolynomial.eval y (P i) = 1 * MvPolynomial.eval y (Q i) at h1
    change ∀ i, MvPolynomial.eval y (P i) = 0 ∧ MvPolynomial.eval y (Q i) = 0
    intro i
    have hp := h0 i
    have hq := h1 i
    rw [zero_mul] at hp
    rw [one_mul] at hq
    exact ⟨hp, hq.symm.trans hp⟩
  · intro h a y hy
    have hb := h hy
    change ∀ i, MvPolynomial.eval y (P i) = 0 ∧ MvPolynomial.eval y (Q i) = 0 at hb
    change ∀ i, MvPolynomial.eval y (P i) = a i * MvPolynomial.eval y (Q i)
    intro i
    rw [(hb i).1, (hb i).2, mul_zero]
