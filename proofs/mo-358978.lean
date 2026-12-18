import OMAStatements.S_mo_358978

open OMA.S_mo_358978 in
theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    refine ⟨id, 1, 0, 0, le_rfl, le_rfl, le_rfl, fun x y => ⟨by simp, by simp⟩,
      fun z => ⟨z, by simp⟩⟩
  · intro M₁ M₂ _ _ ⟨φ, A, B, C, hA, hB, hC, hφ, hsurj⟩
    choose ψ hψ using hsurj
    have hA0 : 0 < A := by linarith
    have hinv : ∀ t : ℝ, A * (1 / A * t) = t := fun t => by field_simp
    have hlow : ∀ x y, dist x y ≤ A * dist (φ x) (φ y) + A * B := by
      intro x y
      have h := (hφ x y).1
      have := mul_le_mul_of_nonneg_left h hA0.le
      rw [mul_sub, hinv] at this
      linarith
    refine ⟨ψ, A, A * (B + 2 * C), A * (B + C), hA, by positivity, by positivity, ?_, ?_⟩
    · intro z w
      have t1 : dist (φ (ψ z)) (φ (ψ w)) ≤ dist z w + 2 * C := by
        have := dist_triangle4 (φ (ψ z)) z w (φ (ψ w))
        rw [dist_comm (φ (ψ z)) z] at this
        linarith [hψ z, hψ w]
      have t2 : dist z w ≤ dist (φ (ψ z)) (φ (ψ w)) + 2 * C := by
        have := dist_triangle4 z (φ (ψ z)) (φ (ψ w)) w
        rw [dist_comm (φ (ψ w)) w] at this
        linarith [hψ z, hψ w]
      have u1 := (hφ (ψ z) (ψ w)).2
      have l1 := hlow (ψ z) (ψ w)
      constructor
      · -- 1/A * s - A(B+2C) ≤ t
        have hs : dist z w ≤ A * dist (ψ z) (ψ w) + B + 2 * C := by linarith
        have h1 : 1 / A * dist z w ≤ dist (ψ z) (ψ w) + 1 / A * (B + 2 * C) := by
          have := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 1 / A by positivity)
          have e : 1 / A * (A * dist (ψ z) (ψ w) + B + 2 * C) =
              dist (ψ z) (ψ w) + 1 / A * (B + 2 * C) := by field_simp; ring
          linarith
        have h2 : 1 / A * (B + 2 * C) ≤ A * (B + 2 * C) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hA0]
          nlinarith
        linarith
      · nlinarith
    · intro x
      refine ⟨φ x, ?_⟩
      have h1 := hlow x (ψ (φ x))
      have h2 := hψ (φ x)
      nlinarith
  · intro M₁ M₂ M₃ _ _ _ ⟨φ, A, B, C, hA, hB, hC, hφ, hs⟩ ⟨φ', A', B', C', hA', hB', hC', hφ', hs'⟩
    have hA0 : 0 < A := by linarith
    have hA0' : 0 < A' := by linarith
    refine ⟨φ' ∘ φ, A * A', A' * B + B', C' + A' * C + B', by nlinarith, by positivity,
      by positivity, ?_, ?_⟩
    · intro x y
      have h1 := hφ x y
      have h2 := hφ' (φ x) (φ y)
      simp only [Function.comp]
      constructor
      · -- lower bound
        have e : 1 / (A * A') * dist x y = 1 / A' * (1 / A * dist x y) := by
          field_simp
        have k1 : 1 / A' * (1 / A * dist x y - B) ≤ 1 / A' * dist (φ x) (φ y) :=
          mul_le_mul_of_nonneg_left h1.1 (by positivity)
        have k2 : 1 / A' * B ≤ A' * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          rw [div_le_iff₀ hA0']
          nlinarith
        have k3 : 1 / A' * (1 / A * dist x y - B) = 1 / A' * (1 / A * dist x y) - 1 / A' * B := by
          ring
        linarith [h2.1]
      · have := mul_le_mul_of_nonneg_left h1.2 hA0'.le
        nlinarith [h2.2]
    · intro z
      obtain ⟨y, hy⟩ := hs' z
      obtain ⟨x, hx⟩ := hs y
      refine ⟨x, ?_⟩
      simp only [Function.comp]
      have h2 := (hφ' y (φ x)).2
      have := dist_triangle z (φ' y) (φ' (φ x))
      nlinarith
