import OMAStatements.S_mo_497924

open OMA.S_mo_497924 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_497924.main := by
  intro R _ e d K hK
  have hfg : (grassIdeal R e d K).FG := by
    obtain ⟨S, hS, rfl⟩ := Submodule.fg_def.mp hK
    let T := (fun x : (Fin e ⊕ Fin d → R) × Fin e => evalRel x.1 x.2) ''
      (S ×ˢ Set.univ)
    refine Submodule.fg_def.mpr ⟨T, (hS.prod (Set.finite_univ)).image _, ?_⟩
    change Ideal.span T = Ideal.span _
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨⟨w, i⟩, ⟨hw, _⟩, rfl⟩
      exact Ideal.subset_span ⟨w, Submodule.subset_span hw, i, rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨w, hw, i, rfl⟩
      change evalRel w i ∈ Ideal.span T
      induction hw using Submodule.span_induction with
      | mem w hw => exact Ideal.subset_span ⟨(w, i), ⟨hw, Set.mem_univ _⟩, rfl⟩
      | zero => simp [evalRel]
      | add x y _ _ hx hy =>
        have h : evalRel (x + y) i = evalRel x i + evalRel y i := by
          simp only [evalRel, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
          ac_rfl
        rw [h]
        exact add_mem hx hy
      | smul a x _ hx =>
        have h : evalRel (a • x) i = C a * evalRel x i := by
          simp only [evalRel, Pi.smul_apply, smul_eq_mul, map_mul, mul_add, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ac_rfl
        rw [h]
        exact Ideal.mul_mem_left _ _ hx
  refine ⟨hfg, Algebra.FinitePresentation.quotient hfg, ?_⟩
  intro B _ _ φ
  have hc (a : R) : φ (C a) = algebraMap R B a := φ.commutes a
  rw [grassIdeal, Ideal.span_le]
  constructor
  · intro h w hw i
    have hz : φ (evalRel w i) = 0 := h ⟨w, hw, i, rfl⟩
    simpa only [evalRel, map_add, map_sum, map_mul, hc] using hz
  · intro h
    rintro _ ⟨w, hw, i, rfl⟩
    change φ (evalRel w i) = 0
    simpa only [evalRel, map_add, map_sum, map_mul, hc] using h w hw i
