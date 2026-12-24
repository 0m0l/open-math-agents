import OMAReductions.R_mo_488066_R1_H2_R1
import Mathlib

private lemma quad_mem {K : Subfield ℝ} (hsqrt : ∀ x : ℝ, x ∈ K → Real.sqrt x ∈ K)
    {P Q R t : ℝ} (hP : P ∈ K) (hQ : Q ∈ K) (hR : R ∈ K) (hP0 : P ≠ 0)
    (ht : P * t ^ 2 + Q * t + R = 0) : t ∈ K := by
  have hdisc : (2 * P * t + Q) ^ 2 = Q ^ 2 - 4 * P * R := by
    linear_combination 4 * P * ht
  have hnn : 0 ≤ Q ^ 2 - 4 * P * R := by
    nlinarith [sq_nonneg (2 * P * t + Q)]
  have hsq : (2 * P * t + Q) ^ 2 = (Real.sqrt (Q ^ 2 - 4 * P * R)) ^ 2 := by
    rw [hdisc, Real.sq_sqrt hnn]
  have h4 : (4 : ℝ) ∈ K := by simp
  have hdiscK : Q ^ 2 - 4 * P * R ∈ K :=
    K.sub_mem (K.pow_mem hQ 2) (K.mul_mem (K.mul_mem h4 hP) hR)
  have hsK : Real.sqrt (Q ^ 2 - 4 * P * R) ∈ K := hsqrt _ hdiscK
  have hlin : 2 * P * t + Q ∈ K := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rwa [h]
    · rw [h]
      exact K.neg_mem hsK
  have h2 : (2 : ℝ) ∈ K := by simp
  have ht_eq : t = ((2 * P * t + Q) - Q) / (2 * P) := by
    field_simp [hP0]
    ring
  rw [ht_eq]
  exact K.div_mem (K.sub_mem hlin hQ) (K.mul_mem h2 hP)

private lemma same_locus_of_scale {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ lam : ℝ} (hlam : lam ≠ 0)
    (hA : A₂ = lam * A₁) (hB : B₂ = lam * B₁) (hC : C₂ = lam * C₁) (hD : D₂ = lam * D₁) :
    {z : ℂ | A₁ * (z.re ^ 2 + z.im ^ 2) + B₁ * z.re + C₁ * z.im + D₁ = 0} =
    {z : ℂ | A₂ * (z.re ^ 2 + z.im ^ 2) + B₂ * z.re + C₂ * z.im + D₂ = 0} := by
  ext z
  simp only [Set.mem_ofPred_eq, hA, hB, hC, hD]
  have hfac :
      lam * A₁ * (z.re ^ 2 + z.im ^ 2) + lam * B₁ * z.re + lam * C₁ * z.im + lam * D₁ =
      lam * (A₁ * (z.re ^ 2 + z.im ^ 2) + B₁ * z.re + C₁ * z.im + D₁) := by
    ring
  rw [hfac, mul_eq_zero]
  simp [hlam]

private lemma circle_line_inter_aux {K : Subfield ℝ} (hsqrt : ∀ x : ℝ, x ∈ K → Real.sqrt x ∈ K)
    {A B C D L₁ L₂ L₃ x y : ℝ}
    (hA : A ∈ K) (hB : B ∈ K) (hC : C ∈ K) (hD : D ∈ K)
    (hL₁ : L₁ ∈ K) (hL₂ : L₂ ∈ K) (hL₃ : L₃ ∈ K)
    (hA0 : A ≠ 0) (hL₁0 : L₁ ≠ 0)
    (hcirc : A * (x ^ 2 + y ^ 2) + B * x + C * y + D = 0)
    (hline : L₁ * x + L₂ * y + L₃ = 0) :
    x ∈ K ∧ y ∈ K := by
  have hx_eq : x = -(L₂ * y + L₃) / L₁ := by
    field_simp [hL₁0]
    linarith
  have hquad :
      (A * (L₂ ^ 2 + L₁ ^ 2)) * y ^ 2 +
      (2 * A * L₂ * L₃ - B * L₁ * L₂ + C * L₁ ^ 2) * y +
      (A * L₃ ^ 2 - B * L₁ * L₃ + D * L₁ ^ 2) = 0 := by
    linear_combination L₁ ^ 2 * hcirc - (A * L₁ * x - A * L₂ * y - A * L₃ + B * L₁) * hline
  have h2 : (2 : ℝ) ∈ K := by simp
  have hP : A * (L₂ ^ 2 + L₁ ^ 2) ∈ K :=
    K.mul_mem hA (K.add_mem (K.pow_mem hL₂ 2) (K.pow_mem hL₁ 2))
  have hQ : 2 * A * L₂ * L₃ - B * L₁ * L₂ + C * L₁ ^ 2 ∈ K :=
    K.add_mem
      (K.sub_mem (K.mul_mem (K.mul_mem (K.mul_mem h2 hA) hL₂) hL₃)
        (K.mul_mem (K.mul_mem hB hL₁) hL₂))
      (K.mul_mem hC (K.pow_mem hL₁ 2))
  have hR : A * L₃ ^ 2 - B * L₁ * L₃ + D * L₁ ^ 2 ∈ K :=
    K.add_mem
      (K.sub_mem (K.mul_mem hA (K.pow_mem hL₃ 2)) (K.mul_mem (K.mul_mem hB hL₁) hL₃))
      (K.mul_mem hD (K.pow_mem hL₁ 2))
  have hP0 : A * (L₂ ^ 2 + L₁ ^ 2) ≠ 0 := by
    have hpos : 0 < L₂ ^ 2 + L₁ ^ 2 := by positivity
    exact mul_ne_zero hA0 (ne_of_gt hpos)
  have hy : y ∈ K := quad_mem hsqrt hP hQ hR hP0 hquad
  refine ⟨?_, hy⟩
  rw [hx_eq]
  exact K.div_mem (K.neg_mem (K.add_mem (K.mul_mem hL₂ hy) hL₃)) hL₁

private lemma circle_line_inter {K : Subfield ℝ} (hsqrt : ∀ x : ℝ, x ∈ K → Real.sqrt x ∈ K)
    {A B C D L₁ L₂ L₃ x y : ℝ}
    (hA : A ∈ K) (hB : B ∈ K) (hC : C ∈ K) (hD : D ∈ K)
    (hL₁ : L₁ ∈ K) (hL₂ : L₂ ∈ K) (hL₃ : L₃ ∈ K)
    (hA0 : A ≠ 0) (hL : L₁ ≠ 0 ∨ L₂ ≠ 0)
    (hcirc : A * (x ^ 2 + y ^ 2) + B * x + C * y + D = 0)
    (hline : L₁ * x + L₂ * y + L₃ = 0) :
    x ∈ K ∧ y ∈ K := by
  rcases hL with hL₁0 | hL₂0
  · exact circle_line_inter_aux hsqrt hA hB hC hD hL₁ hL₂ hL₃ hA0 hL₁0 hcirc hline
  · have hcirc' : A * (y ^ 2 + x ^ 2) + C * y + B * x + D = 0 := by linarith
    have hline' : L₂ * y + L₁ * x + L₃ = 0 := by linarith
    exact (circle_line_inter_aux hsqrt hA hC hB hD hL₂ hL₁ hL₃ hA0 hL₂0 hcirc' hline').symm

private lemma circle_any_inter {K : Subfield ℝ} (hsqrt : ∀ x : ℝ, x ∈ K → Real.sqrt x ∈ K)
    {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℝ} {z : ℂ}
    (hA₁ : A₁ ∈ K) (hB₁ : B₁ ∈ K) (hC₁ : C₁ ∈ K) (hD₁ : D₁ ∈ K)
    (hA₂ : A₂ ∈ K) (hB₂ : B₂ ∈ K) (hC₂ : C₂ ∈ K) (hD₂ : D₂ ∈ K)
    (hA₁0 : A₁ ≠ 0) (hne₂ : A₂ ≠ 0 ∨ B₂ ≠ 0 ∨ C₂ ≠ 0)
    (hST : {w : ℂ | A₁ * (w.re ^ 2 + w.im ^ 2) + B₁ * w.re + C₁ * w.im + D₁ = 0} ≠
           {w : ℂ | A₂ * (w.re ^ 2 + w.im ^ 2) + B₂ * w.re + C₂ * w.im + D₂ = 0})
    (h1 : A₁ * (z.re ^ 2 + z.im ^ 2) + B₁ * z.re + C₁ * z.im + D₁ = 0)
    (h2 : A₂ * (z.re ^ 2 + z.im ^ 2) + B₂ * z.re + C₂ * z.im + D₂ = 0) :
    z.re ∈ K ∧ z.im ∈ K := by
  set L₁ := A₂ * B₁ - A₁ * B₂
  set L₂ := A₂ * C₁ - A₁ * C₂
  set L₃ := A₂ * D₁ - A₁ * D₂
  have hline : L₁ * z.re + L₂ * z.im + L₃ = 0 := by
    linear_combination A₂ * h1 - A₁ * h2
  by_cases hL : L₁ ≠ 0 ∨ L₂ ≠ 0
  · exact circle_line_inter hsqrt hA₁ hB₁ hC₁ hD₁
      (K.sub_mem (K.mul_mem hA₂ hB₁) (K.mul_mem hA₁ hB₂))
      (K.sub_mem (K.mul_mem hA₂ hC₁) (K.mul_mem hA₁ hC₂))
      (K.sub_mem (K.mul_mem hA₂ hD₁) (K.mul_mem hA₁ hD₂))
      hA₁0 hL h1 hline
  · have hL₁ : L₁ = 0 := not_ne_iff.mp (fun h => hL (Or.inl h))
    have hL₂ : L₂ = 0 := not_ne_iff.mp (fun h => hL (Or.inr h))
    have hL₃ : L₃ = 0 := by
      rw [hL₁, hL₂] at hline
      linarith
    have hL₁' : A₂ * B₁ - A₁ * B₂ = 0 := hL₁
    have hL₂' : A₂ * C₁ - A₁ * C₂ = 0 := hL₂
    have hL₃' : A₂ * D₁ - A₁ * D₂ = 0 := hL₃
    have hA₂0 : A₂ ≠ 0 := by
      intro hA₂z
      have hB₂0 : B₂ = 0 := by
        have h : A₁ * B₂ = 0 := by rw [hA₂z] at hL₁'; linarith
        exact (mul_eq_zero.mp h).resolve_left hA₁0
      have hC₂0 : C₂ = 0 := by
        have h : A₁ * C₂ = 0 := by rw [hA₂z] at hL₂'; linarith
        exact (mul_eq_zero.mp h).resolve_left hA₁0
      rcases hne₂ with h | h | h <;> contradiction
    exfalso
    apply hST
    refine same_locus_of_scale (div_ne_zero hA₂0 hA₁0) ?_ ?_ ?_ ?_
    · field_simp [hA₁0]
    · field_simp [hA₁0]; linarith
    · field_simp [hA₁0]; linarith
    · field_simp [hA₁0]; linarith

theorem OMA.solution : OMA.R_mo_488066_R1_H2_R1.H1 := by
  intro K hsqrt S T hS hT hST z hzS hzT
  rcases hS with ⟨A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁, hne₁, rfl⟩
  rcases hT with ⟨A₂, B₂, C₂, D₂, hA₂, hB₂, hC₂, hD₂, hne₂, rfl⟩
  have h1 : A₁ * (z.re ^ 2 + z.im ^ 2) + B₁ * z.re + C₁ * z.im + D₁ = 0 := hzS
  have h2 : A₂ * (z.re ^ 2 + z.im ^ 2) + B₂ * z.re + C₂ * z.im + D₂ = 0 := hzT
  by_cases hA₁0 : A₁ = 0
  · by_cases hA₂0 : A₂ = 0
    · subst hA₁0
      subst hA₂0
      have h1' : B₁ * z.re + C₁ * z.im + D₁ = 0 := by linarith
      have h2' : B₂ * z.re + C₂ * z.im + D₂ = 0 := by linarith
      set det := B₁ * C₂ - B₂ * C₁
      by_cases hdet : det = 0
      · exfalso
        apply hST
        have hdet' : B₁ * C₂ - B₂ * C₁ = 0 := hdet
        have hBC₁ : B₁ ≠ 0 ∨ C₁ ≠ 0 := by
          rcases hne₁ with h | h | h
          · exact absurd rfl h
          · exact Or.inl h
          · exact Or.inr h
        have hBC₂ : B₂ ≠ 0 ∨ C₂ ≠ 0 := by
          rcases hne₂ with h | h | h
          · exact absurd rfl h
          · exact Or.inl h
          · exact Or.inr h
        rcases hBC₁ with hB₁0 | hC₁0
        · have hB₂0 : B₂ ≠ 0 := by
            intro hB₂z
            have hC₂0 : C₂ = 0 := by
              have h : B₁ * C₂ = 0 := by rw [hB₂z] at hdet'; linarith
              exact (mul_eq_zero.mp h).resolve_left hB₁0
            rcases hBC₂ with h | h <;> contradiction
          refine same_locus_of_scale (div_ne_zero hB₂0 hB₁0) (by ring) ?_ ?_ ?_
          · field_simp [hB₁0]
          · field_simp [hB₁0]; linarith
          · field_simp [hB₁0]
            linear_combination B₁ * h2' - B₂ * h1' - z.im * hdet'
        · have hC₂0 : C₂ ≠ 0 := by
            intro hC₂z
            have hB₂0 : B₂ = 0 := by
              have h : B₂ * C₁ = 0 := by rw [hC₂z] at hdet'; linarith
              exact (mul_eq_zero.mp h).resolve_right hC₁0
            rcases hBC₂ with h | h <;> contradiction
          refine same_locus_of_scale (div_ne_zero hC₂0 hC₁0) (by ring) ?_ ?_ ?_
          · field_simp [hC₁0]; linarith
          · field_simp [hC₁0]
          · field_simp [hC₁0]
            linear_combination C₁ * h2' - C₂ * h1' + z.re * hdet'
      · have hdetK : det ∈ K := K.sub_mem (K.mul_mem hB₁ hC₂) (K.mul_mem hB₂ hC₁)
        have hx_eq : z.re = (C₁ * D₂ - C₂ * D₁) / det := by
          field_simp [hdet]
          linear_combination C₂ * h1' - C₁ * h2'
        have hy_eq : z.im = (B₂ * D₁ - B₁ * D₂) / det := by
          field_simp [hdet]
          linear_combination -B₂ * h1' + B₁ * h2'
        constructor
        · rw [hx_eq]
          exact K.div_mem (K.sub_mem (K.mul_mem hC₁ hD₂) (K.mul_mem hC₂ hD₁)) hdetK
        · rw [hy_eq]
          exact K.div_mem (K.sub_mem (K.mul_mem hB₂ hD₁) (K.mul_mem hB₁ hD₂)) hdetK
    · exact circle_any_inter hsqrt hA₂ hB₂ hC₂ hD₂ hA₁ hB₁ hC₁ hD₁ hA₂0 hne₁ hST.symm h2 h1
  · exact circle_any_inter hsqrt hA₁ hB₁ hC₁ hD₁ hA₂ hB₂ hC₂ hD₂ hA₁0 hne₂ hST h1 h2
