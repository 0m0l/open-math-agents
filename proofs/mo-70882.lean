import OMAStatements.S_mo_70882

open OMA.S_mo_70882 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_70882.main := by
  classical
  intro k _ f
  let J : Ideal (MvPolynomial (Fin 4) k) := Ideal.span {X 0, X 1 ^ 3, X 2}
  have hz : X 0 ∈ J := Ideal.subset_span (by simp)
  have hy : X 1 ^ 3 ∈ J := Ideal.subset_span (by simp)
  have hx : X 2 ∈ J := Ideal.subset_span (by simp)
  have hrel : rel k ≤ J := by
    unfold rel
    apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rw [mul_comm]
      exact J.mul_mem_left _ hz
    · exact hy
    · exact J.mul_mem_left _ hx
    · apply J.add_mem
      · rw [pow_two]
        convert J.mul_mem_left (X 0 * X 3) hz using 1 <;> ring
      · rw [pow_two]
        exact J.mul_mem_left _ hx
  constructor
  · intro h
    have hj := hrel h
    have he : J = Ideal.span ((fun s : Fin 4 →₀ ℕ => monomial s (1 : k)) ''
        ({Finsupp.single 0 1, Finsupp.single 1 3, Finsupp.single 2 1} : Set (Fin 4 →₀ ℕ))) := by
      simp only [J, Set.image_insert_eq, Set.image_singleton, ← X_pow_eq_monomial, pow_one]
    rw [he, mem_ideal_span_monomial_image] at hj
    rw [show ({X 0, X 1, X 2} : Set (MvPolynomial (Fin 4) k)) =
      X '' ({0, 1, 2} : Set (Fin 4)) by simp only [Set.image_insert_eq, Set.image_singleton]]
    apply mem_ideal_span_X_image.mpr
    intro m hm
    have hm' : m + Finsupp.single (1 : Fin 4) 2 ∈ (f * X 1 ^ 2).support := by
      rw [mem_support_iff, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
      exact mem_support_iff.mp hm
    obtain ⟨s, hs, hle⟩ := hj _ hm'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · refine ⟨0, by simp, ?_⟩
      have hh := hle (0 : Fin 4)
      simp [Finsupp.single_apply] at hh
      omega
    · refine ⟨1, by simp, ?_⟩
      have hh := hle (1 : Fin 4)
      simp [Finsupp.single_apply] at hh
      omega
    · refine ⟨2, by simp, ?_⟩
      have hh := hle (2 : Fin 4)
      simp [Finsupp.single_apply] at hh
      omega
  · intro h
    have hle : Ideal.span ({X 0, X 1, X 2} : Set (MvPolynomial (Fin 4) k)) ≤
        (rel k).colon {X 1 ^ 2} := by
      apply Ideal.span_le.mpr
      intro a ha
      change a ∈ (rel k).colon {X 1 ^ 2}
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · have hz' : X 0 * X 1 ∈ rel k := Ideal.subset_span (by simp [rel])
        convert (rel k).mul_mem_left (X 1) hz' using 1 <;> ring
      · have hy' : X 1 ^ 3 ∈ rel k := Ideal.subset_span (by simp [rel])
        convert hy' using 1 <;> ring
      · have hx' : X 1 * X 2 ∈ rel k := Ideal.subset_span (by simp [rel])
        convert (rel k).mul_mem_left (X 1) hx' using 1 <;> ring
    exact Submodule.mem_colon_singleton.mp (hle h)
