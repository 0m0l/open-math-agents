import OMAStatements.S_mo_497924

open OMA.S_mo_497924

namespace OMA.P_mo_497924

variable {R : Type} [CommRing R] {e d : ℕ}

lemma eval_add (x y : Fin e ⊕ Fin d → R) (i : Fin e) :
    evalRel (x + y) i = evalRel x i + evalRel y i := by
  simp only [evalRel, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  ac_rfl

lemma eval_smul (a : R) (x : Fin e ⊕ Fin d → R) (i : Fin e) :
    evalRel (a • x) i = MvPolynomial.C a * evalRel x i := by
  simp only [evalRel, Pi.smul_apply, smul_eq_mul, map_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

lemma grass_fg (K : Submodule R (Fin e ⊕ Fin d → R)) (hK : K.FG) :
    (grassIdeal R e d K).FG := by
  obtain ⟨n, f, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  let g : Fin n × Fin e → MvPolynomial (Fin e × Fin d) R :=
    fun p => evalRel (f p.1) p.2
  let J := Ideal.span (Set.range g)
  have hJ : grassIdeal R e d (Submodule.span R (Set.range f)) = J := by
    unfold grassIdeal
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨w, hw, i, rfl⟩
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact Ideal.subset_span (Set.mem_range_self (k, i))
      | zero => simpa [evalRel] using J.zero_mem
      | add x y _ _ hx hy =>
        rw [eval_add]
        exact J.add_mem hx hy
      | smul a x _ hx =>
        rw [eval_smul]
        exact J.mul_mem_left _ hx
    · apply Ideal.span_le.mpr
      rintro _ ⟨⟨k, i⟩, rfl⟩
      exact Ideal.subset_span
        ⟨f k, Submodule.subset_span (Set.mem_range_self k), i, rfl⟩
  rw [hJ]
  exact Submodule.fg_span (Set.finite_range g)

end OMA.P_mo_497924

theorem OMA.solution : type_of% @OMA.S_mo_497924.main := by
  intro R _ e d K hK
  have hfg := OMA.P_mo_497924.grass_fg K hK
  refine ⟨hfg, Algebra.FinitePresentation.quotient hfg, ?_⟩
  intro B _ _ φ
  have eval_mem (w : Fin e ⊕ Fin d → R) (i : Fin e) :
      evalRel w i ∈ RingHom.ker φ.toRingHom ↔
        algebraMap R B (w (Sum.inl i)) +
          ∑ j : Fin d, φ (MvPolynomial.X (i, j)) * algebraMap R B (w (Sum.inr j)) = 0 := by
    change φ (evalRel w i) = 0 ↔ _
    simp only [evalRel, map_add, map_sum, map_mul, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
  change Ideal.span _ ≤ _ ↔ _
  rw [Ideal.span_le]
  constructor
  · intro h w hw i
    exact (eval_mem w i).mp (h ⟨w, hw, i, rfl⟩)
  · rintro h _ ⟨w, hw, i, rfl⟩
    exact (eval_mem w i).mpr (h w hw i)
