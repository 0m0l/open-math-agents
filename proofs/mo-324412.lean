import OMAStatements.S_mo_324412

/-!
Source: https://mathoverflow.net/questions/324412
Credit: @Kay0k1

Conditional algebraic criterion for a cyclic characteristic polynomial over the integers: if its constant coefficient is prime to p, no positive power of p divides the polynomial, so its p-content exponent is zero. No claim that a CM Selmer characteristic series satisfies this hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324412.main := by
  intro f p h n
  constructor
  · intro hd
    by_contra hn
    obtain ⟨g, hg⟩ := (dvd_pow_self (Polynomial.C p) hn).trans hd
    apply h
    refine ⟨g.coeff 0, ?_⟩
    rw [hg, Polynomial.coeff_C_mul]
  · rintro rfl
    simp
