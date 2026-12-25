import OMAStatements.S_mo_333613

open OMA.S_mo_333613
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_333613.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _
    let ev : MvPolynomial (Fin 2) K →+* K := eval₂Hom (RingHom.id K) 0
    have hj : ncJac K ≤ RingHom.ker ev := by
      apply Ideal.span_le.mpr
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;> simp [ev, RingHom.mem_ker]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hz := hj h
      simpa [RingHom.mem_ker] using hz
    · have hsurj : Function.Surjective
          (algebraMap K (MvPolynomial (Fin 2) K ⧸ ncJac K)) := by
        intro q
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        induction p using MvPolynomial.induction_on with
        | C a => exact ⟨a, rfl⟩
        | add p q hp hq =>
          obtain ⟨a, ha⟩ := hp
          obtain ⟨b, hb⟩ := hq
          exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
        | mul_X p i hp =>
          have hi : X i ∈ ncJac K := by
            apply Ideal.subset_span
            fin_cases i <;> simp
          exact ⟨0, by rw [map_zero, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hi,
            mul_zero]⟩
      letI : Nontrivial (MvPolynomial (Fin 2) K ⧸ ncJac K) :=
        Ideal.Quotient.nontrivial_iff.mpr (fun h => by
          have hm : (1 : MvPolynomial (Fin 2) K) ∈ ncJac K := by simp [h]
          simpa [RingHom.mem_ker] using hj hm)
      let e := AlgEquiv.ofBijective (Algebra.ofId K (MvPolynomial (Fin 2) K ⧸ ncJac K))
        ⟨(algebraMap K (MvPolynomial (Fin 2) K ⧸ ncJac K)).injective, hsurj⟩
      rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
    · rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
  · intro K _
    refine ⟨?_, ?_, ?_⟩
    · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    · apply sub_eq_zero.mp
      rw [← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    · intro h
      let v : Fin 3 → Polynomial K :=
        fun i => if i = 2 then Polynomial.X ^ 2 else Polynomial.X
      let ev := eval₂Hom (Polynomial.C : K →+* Polynomial K) v
      have he : smoothIdeal K ≤ Ideal.comap ev (Ideal.span {Polynomial.X ^ 4}) := by
        apply Ideal.span_le.mpr
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl
        · change ev (X 2 ^ 2) ∈ Ideal.span {Polynomial.X ^ 4}
          rw [map_pow, show ev (X 2) = v 2 from eval₂Hom_X' _ _ _]
          exact Ideal.subset_span (by simp [v, ← pow_mul])
        · change ev (X 0 * X 1 - X 2) ∈ Ideal.span {Polynomial.X ^ 4}
          simpa [ev, v, pow_two] using
            (Ideal.zero_mem (Ideal.span {Polynomial.X ^ 4} : Ideal (Polynomial K)))
      have hm : (Polynomial.X : Polynomial K) ^ 2 ∈ Ideal.span {Polynomial.X ^ 4} := by
        simpa [Ideal.mem_comap, ev, v] using he h
      obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hm
      have hc := congrArg (fun p : Polynomial K => p.coeff 2) hp
      simpa [Polynomial.coeff_X_pow_mul'] using hc
  · intro d1 d2
    exact eq_neg_iff_add_eq_zero.symm
  · intro K H1 Ext1 T1 H2 _ _ _ _ _ _ _ _ _ f δ h s
    change s ∈ LinearMap.range f ↔ s ∈ LinearMap.ker δ
    rw [h]
  · refine ⟨0, LinearMap.id, ?_, by simp, by simp⟩
    simp [Module.finrank_pi]
