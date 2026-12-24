import OMAStatements.S_mo_297611

private def blockSO (m : ℕ) :
    Matrix.specialOrthogonalGroup (Fin m) ℝ × Matrix.specialOrthogonalGroup (Fin 2) ℝ →*
      Matrix.specialOrthogonalGroup (Fin m ⊕ Fin 2) ℝ where
  toFun g :=
    ⟨Matrix.fromBlocks g.1.1 0 0 g.2.1, by
      refine ⟨?_, ?_⟩
      · constructor
        · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
            Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
          have h1 : g.1.1.transpose * g.1.1 = 1 := by
            simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
              g.1.2.1.1
          have h2 : g.2.1.transpose * g.2.1 = 1 := by
            simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
              g.2.2.1.1
          rw [h1, h2, Matrix.fromBlocks_one]
        · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
            Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
          have h1 : g.1.1 * g.1.1.transpose = 1 := by
            simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
              g.1.2.1.2
          have h2 : g.2.1 * g.2.1.transpose = 1 := by
            simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
              g.2.2.1.2
          rw [h1, h2, Matrix.fromBlocks_one]
      · change (Matrix.fromBlocks g.1.1 0 0 g.2.1).det = 1
        rw [Matrix.det_fromBlocks_zero₂₁]
        have h1 : g.1.1.det = 1 := g.1.2.2
        have h2 : g.2.1.det = 1 := g.2.2.2
        rw [h1, h2, mul_one]⟩
  map_one' := by
    ext x y
    simp [Matrix.fromBlocks_one]
  map_mul' g h := by
    ext x y
    simp [Matrix.fromBlocks_multiply]

theorem OMA.solution : type_of% @OMA.S_mo_297611.main := by
  intro m
  let V₁ : Submodule ℝ (Fin m ⊕ Fin 2 → ℝ) :=
    { carrier := {v | ∀ j : Fin 2, v (Sum.inr j) = 0}
      add_mem' := fun {a b} ha hb j => by simp [ha j, hb j]
      zero_mem' := fun j => rfl
      smul_mem' := fun c {v} hv j => by simp [hv j] }
  let V₂ : Submodule ℝ (Fin m ⊕ Fin 2 → ℝ) :=
    { carrier := {v | ∀ i : Fin m, v (Sum.inl i) = 0}
      add_mem' := fun {a b} ha hb i => by simp [ha i, hb i]
      zero_mem' := fun i => rfl
      smul_mem' := fun c {v} hv i => by simp [hv i] }
  refine ⟨blockSO m, V₁, V₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injective
    intro g h hgh
    have hmat : Matrix.fromBlocks g.1.1 0 0 g.2.1 = Matrix.fromBlocks h.1.1 0 0 h.2.1 :=
      congrArg Subtype.val hgh
    ext x y
    · exact congrFun (congrFun hmat (Sum.inl x)) (Sum.inl y)
    · exact congrFun (congrFun hmat (Sum.inr x)) (Sum.inr y)
  · -- V₁ ⊓ V₂ = ⊥
    rw [eq_bot_iff]
    intro v ⟨hv1, hv2⟩
    funext x
    cases x with
    | inl i => exact hv2 i
    | inr j => exact hv1 j
  · -- V₁ ⊔ V₂ = ⊤
    rw [eq_top_iff]
    intro v _
    let v₁ : Fin m ⊕ Fin 2 → ℝ := Sum.elim (v ∘ Sum.inl) 0
    let v₂ : Fin m ⊕ Fin 2 → ℝ := Sum.elim 0 (v ∘ Sum.inr)
    have hv₁ : v₁ ∈ V₁ := fun j => rfl
    have hv₂ : v₂ ∈ V₂ := fun i => rfl
    have hsum : v₁ + v₂ = v := by
      funext x
      cases x with
      | inl i => simp [v₁, v₂]
      | inr j => simp [v₁, v₂]
    rw [← hsum]
    exact Submodule.add_mem_sup hv₁ hv₂
  · -- V₁ invariant
    intro g v hv j
    simp only [blockSO, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_eq_zero fun k _ => by simp [hv k]
  · -- V₂ invariant
    intro g v hv i
    simp only [blockSO, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_eq_zero fun k _ => by simp [hv k]
  · -- Action on V₁
    intro A B v hv i
    simp only [blockSO, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Function.comp_apply]
  · -- Action on V₂
    intro A B v hv j
    simp only [blockSO, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Function.comp_apply]
