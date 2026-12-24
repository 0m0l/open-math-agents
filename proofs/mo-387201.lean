import OMAStatements.S_mo_387201

private lemma tracial_single_off_diag {R : Type} [Ring R] {M : Type} [AddCommMonoid M] {n : ℕ}
    (τ : Matrix (Fin n) (Fin n) R →+ M) (htr : ∀ A B, τ (A * B) = τ (B * A))
    {i j : Fin n} (hij : i ≠ j) (a : R) :
    τ (Matrix.single i j a) = 0 := by
  have h1 : Matrix.single i i (1 : R) * Matrix.single i j a = Matrix.single i j a := by
    rw [Matrix.single_mul_single_same, one_mul]
  have h2 : Matrix.single i j a * Matrix.single i i (1 : R) = 0 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · subst hk
      simp [Matrix.single, hij.symm]
    · simp [Matrix.single, Ne.symm hk]
  calc
    τ (Matrix.single i j a) = τ (Matrix.single i i (1 : R) * Matrix.single i j a) := by rw [h1]
    _ = τ (Matrix.single i j a * Matrix.single i i (1 : R)) := htr _ _
    _ = τ 0 := by rw [h2]
    _ = 0 := map_zero τ

private lemma tracial_single_diag {R : Type} [Ring R] {M : Type} [AddCommMonoid M] {n : ℕ}
    (τ : Matrix (Fin n) (Fin n) R →+ M) (htr : ∀ A B, τ (A * B) = τ (B * A))
    (i k : Fin n) (a : R) :
    τ (Matrix.single i i a) = τ (Matrix.single k k a) := by
  have h1 : Matrix.single i k a * Matrix.single k i (1 : R) = Matrix.single i i a := by
    rw [Matrix.single_mul_single_same, mul_one]
  have h2 : Matrix.single k i (1 : R) * Matrix.single i k a = Matrix.single k k a := by
    rw [Matrix.single_mul_single_same, one_mul]
  calc
    τ (Matrix.single i i a) = τ (Matrix.single i k a * Matrix.single k i (1 : R)) := by rw [h1]
    _ = τ (Matrix.single k i (1 : R) * Matrix.single i k a) := htr _ _
    _ = τ (Matrix.single k k a) := by rw [h2]

theorem OMA.solution : type_of% @OMA.S_mo_387201.main := by
  intro R _ M _ n hn τ₁ τ₂ htr₁ htr₂ hcorner
  ext A
  have hA : A = ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (A i j) := by
    ext r c
    simp [Matrix.sum_apply, Matrix.single, ite_and]
  rw [hA, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [tracial_single_diag τ₁ htr₁ i ⟨0, hn⟩, tracial_single_diag τ₂ htr₂ i ⟨0, hn⟩]
    exact hcorner (A i i)
  · rw [tracial_single_off_diag τ₁ htr₁ hij, tracial_single_off_diag τ₂ htr₂ hij]
