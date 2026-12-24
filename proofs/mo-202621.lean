import OMAStatements.S_mo_202621

open OMA.S_mo_202621 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  have hxp : Prime x := MvPolynomial.X_prime
  have hyp : Prime y := MvPolynomial.X_prime
  have hx0 : x ≠ 0 := hxp.ne_zero
  have hy0 : y ≠ 0 := hyp.ne_zero
  have hxy : ¬ y ∣ x := by
    rintro ⟨c, hc⟩
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) hc
    simp [x, y] at this
  have hyx2 : ¬ y ∣ x ^ 2 := fun h => hxy (hyp.dvd_of_dvd_pow h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    constructor
    · intro h
      have h1 : x * (p * x + q * y) = 0 := by linear_combination h
      have h2 : p * x + q * y = 0 := (mul_eq_zero.mp h1).resolve_left hx0
      have h3 : y ∣ p * x := ⟨-q, by linear_combination h2⟩
      have h4 : y ∣ p := (hyp.dvd_or_dvd h3).resolve_right hxy
      obtain ⟨r, rfl⟩ := h4
      refine ⟨r, mul_comm _ _, ?_⟩
      have : y * (r * x + q) = 0 := by linear_combination h2
      have := (mul_eq_zero.mp this).resolve_left hy0
      linear_combination this
    · rintro ⟨r, rfl, rfl⟩
      ring
  · intro p q
    constructor
    · intro h
      have h3 : y ^ 2 ∣ p * x ^ 2 := ⟨-q, by linear_combination h⟩
      have h4 : y ^ 2 ∣ p := hyp.pow_dvd_of_dvd_mul_right 2 hyx2 h3
      obtain ⟨r, rfl⟩ := h4
      refine ⟨r, by ring, ?_⟩
      have : y ^ 2 * (r * x ^ 2 + q) = 0 := by linear_combination h
      have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hy0)
      linear_combination this
    · rintro ⟨r, rfl, rfl⟩
      ring
  · refine ⟨y, -x, hy0, ?_, ?_, by ring⟩
    · simp [y]
    · simp [x]
  · intro p q hp h
    have h3 : y ^ 2 ∣ p * x ^ 2 := ⟨-q, by linear_combination h⟩
    obtain ⟨r, rfl⟩ := hyp.pow_dvd_of_dvd_mul_right 2 hyx2 h3
    have hr : r ≠ 0 := by
      rintro rfl
      simp at hp
    rw [totalDegree_mul_of_isDomain (pow_ne_zero 2 hy0) hr]
    have : (y ^ 2).totalDegree = 2 := by simp [y]
    omega
