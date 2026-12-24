import OMAReductions.R_Transcendental_exp_pow_pi_sq_transcendental_R2

-- Step Transcendental.exp_pow_pi_sq_transcendental.R2.H1: hypothesis H1 of reduction Transcendental.exp_pow_pi_sq_transcendental.R2
-- Credit: @cenyejinxi
-- H1 := ∀ z : ℂ, IsAlgebraic ℚ (Complex.exp z) → IsAlgebraic ℚ (Complex.exp (-(z ^ 2))) →     Algebra.trdeg ℚ (adjoin ℚ (Set.range ![z, -(z ^ 2)] ∪       Set.range (Complex.exp ∘ ![z, -(z ^ 2)]))) ≤ ((1 : ℕ) : Cardinal)

-- If every generator of S is z, -(z ^ 2) or algebraic over ℚ (with z in S), then the field
-- K = ℚ(S) is algebraic over the subalgebra ℚ[z] of K, so trdeg ℚ K is at most the
-- cardinal of the singleton {z}, which is 1.
theorem OMA_H1_trdeg_adjoin_le_one (S : Set ℂ) (z : ℂ) (hz : z ∈ S)
    (hS : ∀ x ∈ S, x = z ∨ x = -(z ^ 2) ∨ IsAlgebraic ℚ x) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) ≤ ((1 : ℕ) : Cardinal) := by
  let z' : IntermediateField.adjoin ℚ S := ⟨z, IntermediateField.subset_adjoin ℚ S hz⟩
  let R0 := Algebra.adjoin ℚ ({z'} : Set (IntermediateField.adjoin ℚ S))
  have hz' : IsAlgebraic R0 z' :=
    isAlgebraic_algebraMap (⟨z', Algebra.self_mem_adjoin_singleton ℚ z'⟩ : R0)
  have key : ∀ (x : ℂ) (hx : x ∈ IntermediateField.adjoin ℚ S),
      IsAlgebraic R0 (⟨x, hx⟩ : IntermediateField.adjoin ℚ S) := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hS x hx with h | h | ha
      · have e : (⟨x, IntermediateField.subset_adjoin ℚ S hx⟩ :
            IntermediateField.adjoin ℚ S) = z' := Subtype.ext h
        rw [e]
        exact hz'
      · have e : (⟨x, IntermediateField.subset_adjoin ℚ S hx⟩ :
            IntermediateField.adjoin ℚ S) = -(z' ^ 2) := by
          ext
          simp [z', h]
        rw [e]
        exact (hz'.pow 2).neg
      · have ha' : IsAlgebraic ℚ (⟨x, IntermediateField.subset_adjoin ℚ S hx⟩ :
            IntermediateField.adjoin ℚ S) :=
          (isAlgebraic_algHom_iff (IntermediateField.val _) Subtype.val_injective).mp ha
        exact ha'.extendScalars (algebraMap ℚ R0).injective
    | algebraMap r =>
      have e : (⟨algebraMap ℚ ℂ r, IntermediateField.algebraMap_mem _ r⟩ :
          IntermediateField.adjoin ℚ S) = algebraMap R0 _ (algebraMap ℚ R0 r) := rfl
      rw [e]
      exact isAlgebraic_algebraMap _
    | add x y hx hy ihx ihy => exact ihx.add ihy
    | inv x hx ih => exact ih.inv
    | mul x y hx hy ihx ihy => exact ihx.mul ihy
  have alg : Algebra.IsAlgebraic R0 (IntermediateField.adjoin ℚ S) := ⟨fun x => key x.1 x.2⟩
  simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk (alg := alg) ℚ ({z'} : Set _)

theorem OMA.solution : OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R2.H1 := by
  intro z h1 h2
  apply OMA_H1_trdeg_adjoin_le_one _ z (Or.inl ⟨0, rfl⟩)
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inr h2)
