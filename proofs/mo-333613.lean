import OMAStatements.S_mo_333613
import Mathlib

open MvPolynomial OMA.S_mo_333613

theorem OMA.solution : type_of% @OMA.S_mo_333613.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _
    have hmem : ∀ p : MvPolynomial (Fin 2) K, p ∈ ncJac K ↔ MvPolynomial.constantCoeff p = 0 := by
      intro p
      constructor
      · intro hp
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · rintro _ (rfl | rfl) <;> exact MvPolynomial.constantCoeff_X (R := K) _
        · exact map_zero _
        · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
        · intro r a _ ha; change MvPolynomial.constantCoeff (r * a) = 0; rw [map_mul, ha, mul_zero]
      · intro h0
        rw [MvPolynomial.as_sum p]
        refine Ideal.sum_mem _ fun d hd => ?_
        have hd_ne : d ≠ 0 := by
          intro h; subst h
          exact (MvPolynomial.mem_support_iff.mp hd) h0
        have hex : ∃ i : Fin 2, 0 < d i := by
          by_contra hall; push Not at hall
          exact hd_ne (by ext i; rw [Finsupp.zero_apply]; exact Nat.eq_zero_of_le_zero (hall i))
        obtain ⟨i, hi⟩ := hex
        have hsplit : d = Finsupp.single i 1 + (d - Finsupp.single i 1) := by
          ext j; by_cases hji : j = i
          · subst j; simp; omega
          · simp [hji]
        rw [show MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            X i * MvPolynomial.monomial (d - Finsupp.single i 1) (MvPolynomial.coeff d p) by
          nth_rw 1 [hsplit]; rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]]
        fin_cases i
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    refine ⟨fun h1 => by
        have := (hmem 1).mp h1
        rw [map_one] at this
        exact one_ne_zero this, ?_, ?_⟩
    · let ev : MvPolynomial (Fin 2) K →ₗ[K] K :=
        (MvPolynomial.aeval (fun _ : Fin 2 => (0 : K))).toLinearMap
      have hsurj : Function.Surjective ev := fun c => ⟨C c, by simp [ev]⟩
      have hker : LinearMap.ker ev = Submodule.restrictScalars K (ncJac K) := by
        ext p
        change MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) p = 0 ↔ p ∈ ncJac K
        rw [hmem p]
        have heq : MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) p = MvPolynomial.constantCoeff p := by
          rw [MvPolynomial.constantCoeff_eq, MvPolynomial.eval_eq']
          rw [Finset.sum_eq_single 0]
          · simp
          · intro d _ hd0
            have hex : ∃ i : Fin 2, 0 < d i := by
              by_contra hall; push Not at hall
              exact hd0 (by ext i; rw [Finsupp.zero_apply]; exact Nat.eq_zero_of_le_zero (hall i))
            obtain ⟨i, hi⟩ := hex
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow (by omega)), mul_zero]
          · intro h; simp [MvPolynomial.notMem_support_iff.mp h]
        rw [heq]
      let e : (MvPolynomial (Fin 2) K ⧸ ncJac K) ≃ₗ[K] K :=
        (Submodule.quotEquivOfEq (Submodule.restrictScalars K (ncJac K)) (LinearMap.ker ev) hker.symm).trans
          (ev.quotKerEquivOfSurjective hsurj)
      rw [e.finrank_eq, Module.finrank_self]
    · rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
  · intro K _
    refine ⟨?_, ?_, ?_⟩
    · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [← map_mul]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · intro hX2
      let I2 : Ideal (Polynomial K) := Ideal.span {(Polynomial.X : Polynomial K) ^ 2}
      let q : Polynomial K →+* (Polynomial K ⧸ I2) := Ideal.Quotient.mk I2
      let ψ : MvPolynomial (Fin 3) K →+* (Polynomial K ⧸ I2) :=
        MvPolynomial.eval₂Hom (q.comp Polynomial.C) ![1, q Polynomial.X, q Polynomial.X]
      have hψ_kill : ∀ p ∈ smoothIdeal K, ψ p = 0 := by
        intro p hp
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · rintro _ (rfl | rfl)
          · simp only [ψ, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons]
            rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span rfl
          · simp only [ψ, map_sub, map_mul, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul,
              sub_self]
        · exact map_zero ψ
        · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
        · intro r a _ ha; change ψ (r * a) = 0; rw [map_mul, ha, mul_zero]
      have h0 : ψ (X 2) = 0 := hψ_kill (X 2) hX2
      simp only [ψ, MvPolynomial.eval₂Hom_X', Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at h0
      obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hc := congrArg (fun p : Polynomial K => p.coeff 1) hh
      have hrhs : ((Polynomial.X : Polynomial K) ^ 2 * h).coeff 1 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp
      rw [Polynomial.coeff_X_one, hrhs] at hc
      exact one_ne_zero hc
  · intro d1 d2; omega
  · intro K H1 Ext1 T1 H2 _ _ _ _ _ _ _ _ _ f δ hex s
    change s ∈ LinearMap.range f ↔ s ∈ LinearMap.ker δ
    rw [hex]
  · refine ⟨0, LinearMap.id, by simp, by ext x; simp, by rintro ⟨_, h⟩; simp at h⟩
