import OMAStatements.S_arxiv_2610_20801
import Mathlib

open OMA.S_arxiv_2610_20801 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20801.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ f g
    rw [PowerSeries.ext_iff]
    refine forall_congr' fun i => ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_zero]
  · intro k _
    have hrel : ∀ x ∈ relIdeal k, (MvPolynomial.constantCoeff (σ := Bool × ℕ) (R := k)) x = 0 := by
      intro x hx
      have : relIdeal k ≤ RingHom.ker (MvPolynomial.constantCoeff (σ := Bool × ℕ) (R := k)) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        simp [arcRel, RingHom.mem_ker]
      exact this hx
    have hker : RingHom.ker (MvPolynomial.constantCoeff (σ := Bool × ℕ) (R := k)) =
        Ideal.span (Set.range MvPolynomial.X) := by
      apply le_antisymm
      · intro p hp
        rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
        intro m hm
        by_contra h
        push Not at h
        have h0 : m = 0 := by
          ext i
          simpa using h i (Set.mem_univ i)
        subst h0
        exact (MvPolynomial.mem_support_iff.1 hm) hp
      · refine Ideal.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        simp [RingHom.mem_ker]
    have hk : RingHom.ker (Ideal.Quotient.lift (relIdeal k) MvPolynomial.constantCoeff hrel) =
        augIdeal k :=
      (Ideal.ker_quotient_lift _ hrel).trans
        (congrArg (Ideal.map (Ideal.Quotient.mk (relIdeal k))) hker)
    refine ⟨Ideal.Quotient.lift (relIdeal k) MvPolynomial.constantCoeff hrel, ?_, hk, ?_⟩
    · intro r
      exact MvPolynomial.constantCoeff_C _ r
    · intro n hn
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow hx n
      · refine ⟨Ideal.Quotient.lift _ (Ideal.Quotient.lift (relIdeal k)
          MvPolynomial.constantCoeff hrel) fun x hx => ?_, ?_⟩
        · have := Ideal.pow_le_self (by omega) hx
          rw [← hk] at this
          exact this
        · exact RingHom.ext fun x => rfl
  · intro k V _ _ _ _ _
    refine ⟨fun v₁ v₂ => TrivSqZeroExt.inr_mul_inr k v₁ v₂, ?_⟩
    intro A _ _ ε
    refine ⟨{ toFun := fun φ => ⟨(TrivSqZeroExt.sndHom k V).comp φ.1.toLinearMap, ?_⟩
              invFun := fun d => ⟨AlgHom.ofLinearMap
                ((TrivSqZeroExt.inlAlgHom k k V).toLinearMap.comp ε.toLinearMap +
                  (TrivSqZeroExt.inrHom k V).comp d.1) ?_ ?_, ?_⟩
              left_inv := ?_
              right_inv := ?_ }⟩
    · intro a b
      simp [TrivSqZeroExt.snd_mul, φ.2]
    · have h := d.2 1 1
      simp at h
      simp [h]
    · intro a b
      ext
      · simp
      · simp [d.2 a b]
    · intro a
      simp
    · intro φ
      apply Subtype.ext
      apply AlgHom.ext
      intro a
      ext
      · simp [φ.2]
      · simp
    · intro d
      apply Subtype.ext
      ext a
      simp
