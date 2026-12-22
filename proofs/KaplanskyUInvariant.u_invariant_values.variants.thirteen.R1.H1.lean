import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_thirteen_R1

/-! The exclusion of dimension 14 also excludes all larger dimensions by restriction. -/
open QuadraticForm KaplanskyUInvariant

/-- An anisotropic form restricts to an anisotropic form on the first coordinates. -/
private theorem anisotropic_of_le_dimension {F : Type} [Field F] [NeZero (2 : F)]
    {m n : ℕ} (hmn : m ≤ n) (hn : n ∈ anisotropicDims F) :
    m ∈ anisotropicDims F := by
  obtain ⟨Q, hQ⟩ := mem_anisotropicDims_iff.mp hn
  let e : (Fin m → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun x j => if hj : j.val < m then x ⟨j.val, hj⟩ else 0
      map_add' := by
        intro x y
        ext j
        by_cases hj : j.val < m <;> simp [hj]
      map_smul' := by
        intro a x
        ext j
        by_cases hj : j.val < m <;> simp [hj] }
  refine mem_anisotropicDims_iff.mpr ⟨Q.comp e, ?_⟩
  intro x hx
  have he : e x = 0 := hQ _ hx
  ext i
  have hi := congrFun he (Fin.castLE hmn i)
  simpa [e, i.isLt] using hi

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_thirteen_R1.H1 := by
  rintro ⟨F, field, char, h13, h14⟩
  refine ⟨F, field, char, h13, ?_⟩
  intro n hn
  by_contra! h
  exact h14 (anisotropic_of_le_dimension (by omega : 14 ≤ n) hn)
