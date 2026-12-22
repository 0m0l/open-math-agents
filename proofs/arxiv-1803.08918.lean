import OMAStatements.S_arxiv_1803_08918
import Mathlib

open MvPolynomial OMA.S_arxiv_1803_08918

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918.main := by
  intro n l
  let p : Bool → MvPolynomial (Fin n) ℂ := fun b ↦ ∑ i, C (l b i) * X i
  let I := smallIdeal p
  let J := largeIdeal p
  let q := Ideal.Quotient.mkₐ ℂ I
  let r := Ideal.Quotient.mkₐ ℂ J
  let inc : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Bool) ℂ := rename Sum.inl
  let sub : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval (Sum.elim X p)
  have sid : sub.comp inc = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [sub, inc]
  have hs (a) : sub (inc a) = a := DFunLike.congr_fun sid a
  have rel (b) : r (inc (p b)) = r (X (Sum.inr b)) := by
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span (Or.inr ⟨b,rfl⟩)
  have sq (i : Fin n ⊕ Bool) : r (X i ^ 2) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Or.inl ⟨i,rfl⟩)
  have hf : I ≤ RingHom.ker (r.comp inc).toRingHom := by
    apply Ideal.span_le.mpr
    rintro a (⟨i,rfl⟩ | ⟨b,rfl⟩)
    · change r (inc (X i ^ 2)) = 0
      simpa [inc] using sq (Sum.inl i)
    · change r (inc (p b ^ 2)) = 0
      rw [map_pow, map_pow, rel, ← map_pow, sq]
  have hg : J ≤ RingHom.ker (q.comp sub).toRingHom := by
    apply Ideal.span_le.mpr
    rintro a (⟨i,rfl⟩ | ⟨b,rfl⟩)
    · cases i with
      | inl i =>
        change q (sub (X _ ^ 2)) = 0
        simp only [map_pow, sub, aeval_X, Sum.elim_inl]
        rw [← map_pow]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact Ideal.subset_span (Or.inl ⟨i,rfl⟩)
      | inr b =>
        change q (sub (X _ ^ 2)) = 0
        simp only [map_pow, sub, aeval_X, Sum.elim_inr]
        rw [← map_pow]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact Ideal.subset_span (Or.inr ⟨b,rfl⟩)
    · change q (sub (inc (p b) - X (Sum.inr b))) = 0
      simp [map_sub, hs, sub]
      norm_num [p, I, J, q, r, inc, sub, smallIdeal, largeIdeal] at *
  let f := Ideal.Quotient.liftₐ I (r.comp inc) (fun _ h => hf h)
  let g := Ideal.Quotient.liftₐ J (q.comp sub) (fun _ h => hg h)
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext ℂ
    apply MvPolynomial.algHom_ext
    intro i
    change r (inc (sub (X i))) = r (X i)
    cases i with
    | inl i => simp [inc, sub]
    | inr b => simpa [sub] using rel b
  · apply Ideal.Quotient.algHom_ext ℂ
    apply MvPolynomial.algHom_ext
    intro i
    change q (sub (inc (X i))) = q (X i)
    rw [hs]
