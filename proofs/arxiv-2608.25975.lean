import OMAStatements.S_arxiv_2608_25975

open OMA.S_arxiv_2608_25975 in
theorem aff_aux (a b c d e f : ℤ) (hdet : (!![2 * a, b, d; b, 2 * c, e; d, e, 2 * f]).det ≠ 0)
    (x0 y0 : ℚ) (hne : (x0, y0) ≠ (0, 0))
    (h0 : (a:ℚ) * x0 ^ 2 + b * x0 * y0 + c * y0 ^ 2 = 0) :
    ∃ x y : ℚ, conic a b c d e f x y = 0 := by
  have hdq : ((2*a)*(2*c)*(2*f) + b*e*d + d*b*e - d*(2*c)*d - (2*a)*e*e - b*b*(2*f) : ℚ) ≠ 0 := by
    intro h
    apply hdet
    rw [Matrix.det_fin_three]
    simp
    have : (((2*a)*(2*c)*(2*f) + b*e*d + d*b*e - d*(2*c)*d - (2*a)*e*e - b*b*(2*f) : ℤ) : ℚ) = 0 := by
      push_cast; exact h
    have := Int.cast_eq_zero.mp this
    linarith
  set w1 : ℚ := 2*a*x0 + b*y0 with hw1
  set w2 : ℚ := b*x0 + 2*c*y0 with hw2
  set w3 : ℚ := d*x0 + e*y0 with hw3
  have key : ¬ (w1 = 0 ∧ w2 = 0 ∧ w3 = 0) := by
    rintro ⟨h1, h2, h3⟩
    apply hne
    have hx : ((2*a)*(2*c)*(2*f) + b*e*d + d*b*e - d*(2*c)*d - (2*a)*e*e - b*b*(2*f) : ℚ) * x0 = 0 := by
      linear_combination ((2*c)*(2*f) - e^2 : ℚ) * h1 - ((b*(2*f) - d*e : ℚ)) * h2 + ((b*e - 2*c*d : ℚ)) * h3
    have hy : ((2*a)*(2*c)*(2*f) + b*e*d + d*b*e - d*(2*c)*d - (2*a)*e*e - b*b*(2*f) : ℚ) * y0 = 0 := by
      linear_combination (-(b*(2*f) - e*d : ℚ)) * h1 + ((2*a)*(2*f) - d^2 : ℚ) * h2 - ((2*a*e - b*d : ℚ)) * h3
    have := (mul_eq_zero.mp hx).resolve_left hdq
    have := (mul_eq_zero.mp hy).resolve_left hdq
    simp_all
  have hQ : ∃ p q : ℚ, w1 * p + w2 * q + w3 ≠ 0 := by
    by_contra hc
    push_neg at hc
    have h1 := hc 0 0
    have h2 := hc 1 0
    have h3 := hc 0 1
    apply key
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨p, q, hB⟩ := hQ
  refine ⟨(-(a*p^2 + b*p*q + c*q^2 + d*p + e*q + f) / (w1*p+w2*q+w3)) * x0 + p,
    (-(a*p^2 + b*p*q + c*q^2 + d*p + e*q + f) / (w1*p+w2*q+w3)) * y0 + q, ?_⟩
  simp only [conic]
  generalize hl : (-(a*p^2 + b*p*q + c*q^2 + d*p + e*q + f) / (w1*p+w2*q+w3)) = l
  have hl' : l * (w1*p+w2*q+w3) = -(a*p^2 + b*p*q + c*q^2 + d*p + e*q + f) := by
    rw [← hl, div_mul_cancel₀ _ hB]
  rw [hw1, hw2, hw3] at hl'
  linear_combination l^2 * h0 + hl'

open OMA.S_arxiv_2608_25975 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975.main := by
  intro a b c d e f hne hdet
  have h1 : (∃ x y : ℚ, conic a b c d e f x y = 0) →
      ∃ x y u : ℤ, u ≠ 0 ∧ hom a b c d e f x y u = 0 := by
    rintro ⟨x, y, h⟩
    have hu : (x.den * y.den : ℤ) ≠ 0 := by positivity
    refine ⟨x.num * y.den, y.num * x.den, x.den * y.den, hu, ?_⟩
    have hx : (x:ℚ) = x.num / x.den := (Rat.num_div_den x).symm
    have hy : (y:ℚ) = y.num / y.den := (Rat.num_div_den y).symm
    have hxd : (x.den : ℚ) ≠ 0 := by positivity
    have hyd : (y.den : ℚ) ≠ 0 := by positivity
    have : ((hom a b c d e f (x.num * y.den) (y.num * x.den) (x.den * y.den) : ℤ) : ℚ) = 0 := by
      simp only [hom, conic] at h ⊢
      push_cast
      rw [hx, hy] at h
      field_simp at h
      linear_combination h
    exact_mod_cast this
  have h2 : (∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) →
      ∃ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0 := by
    rintro ⟨x, y, u, hn, h⟩
    refine ⟨x, y, u, ?_, ?_⟩
    · intro hc
      apply hn
      simp only [Prod.mk.injEq] at hc ⊢
      exact_mod_cast hc
    · have := congrArg (Int.cast : ℤ → ℚ) h
      simp only [hom] at this ⊢
      push_cast at this
      exact this
  have h3 : (∃ x y u : ℚ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) →
      ∃ x y : ℚ, conic a b c d e f x y = 0 := by
    rintro ⟨x, y, u, hn, h⟩
    by_cases hu : u = 0
    · subst hu
      simp only [hom] at h
      refine aff_aux a b c d e f hdet x y ?_ (by simpa using h)
      intro hc
      apply hn
      simp only [Prod.mk.injEq] at hc ⊢
      exact ⟨hc.1, hc.2, trivial⟩
    · refine ⟨x/u, y/u, ?_⟩
      simp only [hom, conic] at h ⊢
      field_simp
      linear_combination h
  have h4 : (∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0) →
      ∃ x y : ℚ, conic a b c d e f x y = 0 := fun h => h3 (h2 h)
  have h5 : (∃ x y : ℚ, conic a b c d e f x y = 0) →
      ∃ x y u : ℤ, (x, y, u) ≠ (0, 0, 0) ∧ hom a b c d e f x y u = 0 := by
    intro h
    obtain ⟨x, y, u, hu, hh⟩ := h1 h
    exact ⟨x, y, u, fun hc => hu (by simpa using congrArg (fun t => t.2.2) hc), hh⟩
  exact ⟨⟨h5, h4⟩, ⟨h2, fun h => h5 (h3 h)⟩, h1⟩
