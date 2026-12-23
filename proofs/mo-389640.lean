import OMAStatements.S_mo_389640
theorem OMA.solution : type_of% @OMA.S_mo_389640.main := by
  intro p p'
  by_cases hg : Int.gcd p p' = 0
  · have hp : p = 0 := Int.gcd_eq_zero_iff.mp hg |>.1
    have hp' : p' = 0 := Int.gcd_eq_zero_iff.mp hg |>.2
    refine ⟨1, ?_⟩
    subst hp hp'
    rw [hg]
    ext i; fin_cases i <;> simp
  · obtain ⟨u, hu⟩ := Int.gcd_dvd_left (a := p) (b := p')
    obtain ⟨v, hv⟩ := Int.gcd_dvd_right (a := p) (b := p')
    set g : ℤ := (Int.gcd p p' : ℤ) with hgdef
    have hg0 : g ≠ 0 := by simp [hgdef, hg]
    have hb : g = p * Int.gcdA p p' + p' * Int.gcdB p p' := Int.gcd_eq_gcd_ab p p'
    set a := Int.gcdA p p'
    set b := Int.gcdB p p'
    have hdet : a * u + b * v = 1 := by
      apply mul_left_cancel₀ hg0
      rw [mul_one]
      calc g * (a * u + b * v) = a * (g * u) + b * (g * v) := by ring
        _ = g := by rw [← hu, ← hv]; linarith
    refine ⟨⟨!![a, b; -v, u], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of]; linarith
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu, hv]; ring
