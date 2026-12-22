import OMAStatements.S_mo_290250

open OMA.S_mo_290250 MvPolynomial

namespace OMA.P_mo_290250

lemma locus {K : Type} [Field K] :
    S (P K) 1 = {t | t 0 ≠ 0} := by
  ext t
  let I : Ideal (MvPolynomial (Fin 3) K) :=
    Ideal.span (Set.range fun i => specialize t (P K i))
  change (1 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 3) K ⧸ I) ↔ t 0 ≠ 0
  by_cases ht : t 0 = 0
  · have h : (-1 : MvPolynomial (Fin 3) K) ∈ I := by
      have h₀ := Ideal.mem_span_range_self (f := fun i => specialize t (P K i)) (x := 0)
      change specialize t (P K 0) ∈ I at h₀
      have he : specialize t (P K 0) = -1 := by simp [P, specialize, ht]
      rwa [he] at h₀
    have hI : I = ⊤ := (Ideal.eq_top_iff_one I).mpr (by simpa using I.neg_mem h)
    letI : Subsingleton (MvPolynomial (Fin 3) K ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr hI
    rw [ringKrullDim_eq_bot_of_subsingleton]
    simp [ht]
  · let v : Fin 3 → MvPolynomial (Fin 1) K := ![C (t 0)⁻¹, 0, X 0]
    let f : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 1) K := aeval v
    have hf : Function.Surjective f := by
      intro p
      refine ⟨rename (fun _ : Fin 1 => (2 : Fin 3)) p, ?_⟩
      change aeval v (rename _ p) = p
      rw [aeval_rename]
      have hv : v ∘ (fun _ : Fin 1 => (2 : Fin 3)) = X := by
        funext i
        fin_cases i
        simp [v, Function.comp_def]
      rw [hv, aeval_X_left_apply]
    have hI : I ≤ RingHom.ker f.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change f (specialize t (P K i)) = 0
      fin_cases i
      · simp [P, specialize, f, v, algebraMap_eq, ← C_mul, ht]
      · simp [P, specialize, f, v]
      · simp [P, specialize, f, v]
    have hl : ∀ a : MvPolynomial (Fin 3) K, a ∈ I → f.toRingHom a = 0 :=
      fun a ha => hI ha
    let g := Ideal.Quotient.lift I f.toRingHom hl
    have hg : Function.Surjective g := Ideal.Quotient.lift_surjective_of_surjective I hl hf
    have hd : (1 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 1) K) := by
      have h := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := K) (Fin 1)
      simpa [ringKrullDim_eq_zero_of_field] using h
    exact ⟨fun _ => ht, fun _ => hd.trans (ringKrullDim_le_of_surjective g hg)⟩

end OMA.P_mo_290250

theorem OMA.solution : type_of% @OMA.S_mo_290250.main := by
  intro K _ _
  have hS := OMA.P_mo_290250.locus (K := K)
  refine ⟨?_, hS, ?_⟩
  · intro i
    fin_cases i
    · change (X (Sum.inl 0) * X (Sum.inr 0) - 1 : MvPolynomial (Fin 1 ⊕ Fin 3) K).totalDegree ≤ 2
      refine (totalDegree_sub _ _).trans ?_
      simp
      simpa using (totalDegree_mul (X (Sum.inl (0 : Fin 1)) : MvPolynomial (Fin 1 ⊕ Fin 3) K) (X (Sum.inr 0)))
    · change (X (Sum.inr 1) ^ 2 : MvPolynomial (Fin 1 ⊕ Fin 3) K).totalDegree ≤ 2
      simp
    · change (X (Sum.inr 1) * X (Sum.inr 2) : MvPolynomial (Fin 1 ⊕ Fin 3) K).totalDegree ≤ 2
      simpa using (totalDegree_mul (X (Sum.inr (1 : Fin 3)) : MvPolynomial (Fin 1 ⊕ Fin 3) K) (X (Sum.inr 2)))
  · rintro ⟨I, hI⟩
    rw [hS] at hI
    have hzero : ∀ p ∈ I, p = 0 := by
      intro p hp
      apply MvPolynomial.funext_set (fun _ => ({0} : Set K)ᶜ)
        (fun _ => (Set.finite_singleton (0 : K)).infinite_compl)
      intro x hx
      have hxt : x 0 ≠ 0 := by simpa using hx 0 (Set.mem_univ _)
      have hx' : x ∈ zeroLocus K I := by rw [hI]; exact hxt
      simpa [aeval_eq_eval] using (mem_zeroLocus_iff.mp hx' p hp)
    have hz : (fun _ : Fin 1 => (0 : K)) ∈ zeroLocus K I := by
      apply mem_zeroLocus_iff.mpr
      intro p hp
      simp [hzero p hp]
    rw [hI] at hz
    exact hz rfl
