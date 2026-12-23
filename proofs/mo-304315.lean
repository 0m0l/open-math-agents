import OMAStatements.S_mo_304315

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_304315.main := by
  classical
  intro k σ _ q₁ q₂ hq₁ hq₂ hp a b u v hu hv hu₀ hv₀ heq
  have coeff_mul_eq_zero (p q : MvPolynomial σ k) (hq : q.IsHomogeneous 2)
      (d : σ →₀ ℕ) (hd : d.degree = 1) : coeff d (p * q) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro e he
    have hdeg := congrArg (fun m : σ →₀ ℕ => m.degree)
      (Finset.HasAntidiagonal.mem_antidiagonal.mp he)
    rw [map_add, hd] at hdeg
    rw [hq.coeff_eq_zero (by omega : e.2.degree ≠ 2), mul_zero]
  have eq_zero_of_mem (w : MvPolynomial σ k) (hw : w.IsHomogeneous 1)
      (hmem : w ∈ Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k))) : w = 0 := by
    obtain ⟨p₁, p₂, rfl⟩ := Ideal.mem_span_pair.mp hmem
    apply MvPolynomial.ext
    intro d
    by_cases hd : d.degree = 1
    · simp [coeff_add, coeff_mul_eq_zero p₁ q₁ hq₁ d hd, coeff_mul_eq_zero p₂ q₂ hq₂ d hd]
    · simpa using hw.coeff_eq_zero hd
  have hmem : u * v ∈ Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k)) :=
    Ideal.mem_span_pair.mpr ⟨C a, C b, heq⟩
  rcases hp.mem_or_mem hmem with h | h
  · exact hu₀ (eq_zero_of_mem u hu h)
  · exact hv₀ (eq_zero_of_mem v hv h)
