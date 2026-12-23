import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1_H3_R1

-- Step Transcendental.pi_pow_exp_transcendental.R1.H3.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `Transcendental.pi_pow_exp_transcendental.R1.H3.R1.H1`

Establishes the field-theoretic transcendence-degree invariances for 4-variable Schanuel fields:
1. **General algebraic-extension invariance (`trdeg_eq_of_le_of_adjoin_alg`)**: if `K ≤ adjoin ℚ S`
   and every generator `s ∈ S` is algebraic over `K`, then `adjoin ℚ S` is algebraic over `K`, so
   `trdeg_add_eq` and `trdeg_eq_zero` yield `Algebra.trdeg ℚ (adjoin ℚ S) = Algebra.trdeg ℚ K`.
2. **Algebraic-coordinate collapse**: when every `z i` is algebraic over `ℚ`, every generator of
   `adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))` is algebraic over
   `adjoin ℚ (Set.range (Complex.exp ∘ z))`.
3. **Linear-independence properties and positive-integer scaling invariance**: derives `z i ≠ 0`,
   `Function.Injective z`, `LinearIndependent ℚ (fun i => (m : ℂ) * z i)`, and equality of
   transcendence degrees via `Complex.exp_nat_mul` (`exp (m * z i) = (exp (z i)) ^ m`) and
   `IsAlgebraic.of_pow`.
-/

namespace OMA.SchanuelFourInvarianceH1

open IntermediateField

private lemma trdeg_eq_of_le_of_adjoin_alg {K : IntermediateField ℚ ℂ} {S : Set ℂ}
    (hKL : K ≤ adjoin ℚ S) (halg : ∀ s ∈ S, IsAlgebraic K s) :
    Algebra.trdeg ℚ (adjoin ℚ S) = Algebra.trdeg ℚ K := by
  have hsub : K.toSubalgebra ≤ (adjoin ℚ S).toSubalgebra := hKL
  let _ : Algebra K (adjoin ℚ S) := (Subalgebra.inclusion hsub).toAlgebra
  have _ : IsScalarTower ℚ K (adjoin ℚ S) := Subalgebra.inclusion.isScalarTower_left hsub _
  have _ : FaithfulSMul K (adjoin ℚ S) := Subalgebra.inclusion.faithfulSMul hsub
  have hle : adjoin ℚ S ≤ (algebraicClosure K ℂ).restrictScalars ℚ := by
    rw [adjoin_le_iff]
    intro s hs
    exact mem_algebraicClosure_iff.mpr (halg s hs)
  have _ : Algebra.IsAlgebraic K (adjoin ℚ S) := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic K (x : ℂ) := mem_algebraicClosure_iff.mp (hle x.2)
    let g : (adjoin ℚ S) →ₐ[K] ℂ :=
      { (adjoin ℚ S).val.toRingHom with commutes' := fun _ => rfl }
    exact (isAlgebraic_algHom_iff g Subtype.val_injective).mp hx
  have hadd := trdeg_add_eq ℚ K (A := adjoin ℚ S)
  rw [trdeg_eq_zero (R := K) (A := adjoin ℚ S), add_zero] at hadd
  exact hadd.symm

private lemma trdeg_eq_exp_of_isAlgebraic (z : Fin 4 → ℂ) (halg : ∀ i : Fin 4, IsAlgebraic ℚ (z i)) :
    Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) =
      Algebra.trdeg ℚ (adjoin ℚ (Set.range (Complex.exp ∘ z))) := by
  apply trdeg_eq_of_le_of_adjoin_alg
  · rw [adjoin_le_iff]
    intro x hx
    exact subset_adjoin ℚ _ (Or.inr hx)
  · rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (halg i).tower_top _
    · exact isAlgebraic_algebraMap
        (⟨Complex.exp (z i), subset_adjoin ℚ _ ⟨i, rfl⟩⟩ :
          adjoin ℚ (Set.range (Complex.exp ∘ z)))

private lemma linearIndependent_props (z : Fin 4 → ℂ) (hz : LinearIndependent ℚ z) :
    (∀ i : Fin 4, z i ≠ 0) ∧ Function.Injective z ∧
    ∀ m : ℕ, 0 < m →
      LinearIndependent ℚ (fun i => (m : ℂ) * z i) ∧
      Algebra.trdeg ℚ
          (adjoin ℚ (Set.range (fun i => (m : ℂ) * z i) ∪
            Set.range (Complex.exp ∘ fun i => (m : ℂ) * z i))) =
        Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := by
  have hiff := Fintype.linearIndependent_iff.mp hz
  have hnez : ∀ i : Fin 4, z i ≠ 0 := by
    intro i hi
    have hsum : ∑ j : Fin 4, (if j = i then (1 : ℚ) else 0) • z j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        simp [hi]
      · simp [hji]
    have h10 : (1 : ℚ) = 0 := by
      have h0 := hiff (fun j => if j = i then (1 : ℚ) else 0) hsum i
      simp at h0
    norm_num at h10
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    let g : Fin 4 → ℚ := fun k => if k = i then 1 else if k = j then -1 else 0
    have hsum : ∑ k : Fin 4, g k • z k = 0 := by
      have heq : ∑ k : Fin 4, g k • z k =
          (∑ k ∈ ({i, j} : Finset (Fin 4)), g k • z k) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        have hki : k ≠ i := fun h => hk (by simp [h])
        have hkj : k ≠ j := fun h => hk (by simp [h])
        simp [g, hki, hkj]
      rw [heq, Finset.sum_pair hne]
      have hji : j ≠ i := Ne.symm hne
      simp [g, hji, hij]
    have h10 : (1 : ℚ) = 0 := by
      have h0 := hiff g hsum i
      simp [g] at h0
    norm_num at h10
  refine ⟨hnez, hinj, fun m hm => ⟨?_, ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hsum : ∑ i : Fin 4, ((m : ℚ) * g i) • z i = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Rat.smul_def]
      push_cast
      ring
    intro i
    have hprod : (m : ℚ) * g i = 0 := hiff (fun j => (m : ℚ) * g j) hsum i
    exact (mul_eq_zero.mp hprod).resolve_left hm_ne
  · let w : Fin 4 → ℂ := fun i => (m : ℂ) * z i
    let K := adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))
    let L := adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))
    have hmL : (m : ℂ) ∈ L := by
      have hq : ((m : ℚ) : ℂ) ∈ L := SubfieldClass.ratCast_mem L (m : ℚ)
      simp only [Rat.cast_natCast] at hq
      exact hq
    have hmK : (m : ℂ) ∈ K := by
      have hq : ((m : ℚ) : ℂ) ∈ K := SubfieldClass.ratCast_mem K (m : ℚ)
      simp only [Rat.cast_natCast] at hq
      exact hq
    have hKL : K ≤ L := by
      rw [adjoin_le_iff]
      rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact mul_mem hmL (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩))
      · change Complex.exp ((m : ℂ) * z i) ∈ L
        rw [Complex.exp_nat_mul]
        have hmem : Complex.exp (z i) ∈ L := subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)
        exact pow_mem hmem m
    have halg : ∀ s ∈ Set.range z ∪ Set.range (Complex.exp ∘ z), IsAlgebraic K s := by
      rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hzi : z i ∈ K := by
          have hw_mem : (m : ℂ) * z i ∈ K := subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)
          have hdiv : ((m : ℂ) * z i) / (m : ℂ) ∈ K := div_mem hw_mem hmK
          rwa [mul_div_cancel_left₀ (z i) hm_neC] at hdiv
        exact isAlgebraic_algebraMap (⟨z i, hzi⟩ : K)
      · refine IsAlgebraic.of_pow hm ?_
        dsimp only [Function.comp_apply]
        have hexp : Complex.exp (z i) ^ m = Complex.exp ((m : ℂ) * z i) :=
          (Complex.exp_nat_mul (z i) m).symm
        rw [hexp]
        exact isAlgebraic_algebraMap
          (⟨Complex.exp ((m : ℂ) * z i), subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)⟩ : K)
    exact (trdeg_eq_of_le_of_adjoin_alg hKL halg).symm

end OMA.SchanuelFourInvarianceH1

open OMA.SchanuelFourInvarianceH1 in
theorem OMA.solution : OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H3_R1.H1 :=
  ⟨trdeg_eq_exp_of_isAlgebraic, linearIndependent_props⟩
