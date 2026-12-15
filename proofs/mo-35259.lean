import OMAStatements.S_mo_35259

open OMA.S_mo_35259

theorem OMA.solution : type_of% @OMA.S_mo_35259.main := by
  intro n w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨w, subset_convexHull ℝ _ ⟨1, rfl⟩⟩
  · exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range _)
  · exact convex_convexHull ℝ _
  · intro τ x hx
    have hlin : IsLinearMap ℝ (fun y : Fin n → ℝ => y ∘ τ) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have himg : (fun y : Fin n → ℝ => y ∘ τ) '' permutohedron w =
        convexHull ℝ ((fun y : Fin n → ℝ => y ∘ τ) ''
          Set.range (fun σ : Equiv.Perm (Fin n) => w ∘ σ)) :=
      hlin.image_convexHull _
    have hsub : (fun y : Fin n → ℝ => y ∘ τ) ''
        Set.range (fun σ : Equiv.Perm (Fin n) => w ∘ σ) ⊆
        Set.range (fun σ : Equiv.Perm (Fin n) => w ∘ σ) := by
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ * τ, rfl⟩
    have hx' : x ∘ τ ∈ (fun y : Fin n → ℝ => y ∘ τ) '' permutohedron w := ⟨x, hx, rfl⟩
    rw [himg] at hx'
    exact convexHull_mono hsub hx'
  · have hconv : Convex ℝ {x : Fin n → ℝ | ∑ i, x i = ∑ i, w i} := by
      intro x hx y hy a b _ _ hab
      change ∑ i, (a * x i + b * y i) = ∑ i, w i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy, ← add_mul, hab,
        one_mul]
    have hsub : Set.range (fun σ : Equiv.Perm (Fin n) => w ∘ σ) ⊆
        {x : Fin n → ℝ | ∑ i, x i = ∑ i, w i} := by
      rintro _ ⟨σ, rfl⟩
      exact Equiv.sum_comp σ w
    exact convexHull_min hsub hconv
