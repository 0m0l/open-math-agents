import OMAStatements.S_arxiv_2302_13175

theorem OMA.int_isJacobsonRing : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    apply le_antisymm _ Ideal.le_jacobson
    intro x hx
    rw [Ideal.mem_jacobson_bot] at hx
    have h1 := hx 1
    have h2 := hx (-1)
    rw [Int.isUnit_iff] at h1 h2
    simp only [Ideal.mem_bot]
    omega
  · have := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  intro k J _
  have : IsJacobsonRing ℤ := OMA.int_isJacobsonRing
  let K := MvPolynomial (Fin k) ℤ ⧸ J
  let _ : Field K := Ideal.Quotient.field J
  have : Algebra.FiniteType ℤ K := inferInstance
  have : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have : Algebra.IsIntegral ℤ K := inferInstance
  obtain ⟨p, hp⟩ := CharP.exists K
  have hp0 : p ≠ 0 := by
    rintro rfl
    have : CharZero K := CharP.charP_to_charZero K
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int (⊥ : Ideal K) rfl
  have : NeZero p := ⟨hp0⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have : Module.Finite (ZMod p) K := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) K
  exact Module.finite_of_finite (ZMod p)
