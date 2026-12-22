import OMAStatements.S_mo_134019

section

open OMA.S_mo_134019 MeasureTheory

private lemma measurableSet_orthant {n : ℕ} (σ : Fin n → Bool) :
    MeasurableSet (orthant σ) := by
  have h : orthant σ = ⋂ i : Fin n, {x : Fin n → ℝ | 0 < signVal (σ i) * x i} := by
    ext x
    simp [orthant]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  exact (isOpen_lt continuous_const (continuous_const.mul (continuous_apply i))).measurableSet

private lemma disjoint_orthant {n : ℕ} {σ τ : Fin n → Bool} (h : σ ≠ τ) :
    Disjoint (orthant σ) (orthant τ) := by
  rw [Set.disjoint_left]
  intro x hxσ hxτ
  have hex : ∃ i, σ i ≠ τ i := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  rcases hex with ⟨i, hi⟩
  have h1 := hxσ i
  have h2 := hxτ i
  cases hσ : σ i <;> cases hτ : τ i
  · exact hi (hσ.trans hτ.symm)
  · simp [hσ, hτ, signVal] at h1 h2
    linarith
  · simp [hσ, hτ, signVal] at h1 h2
    linarith
  · exact hi (hσ.trans hτ.symm)

private lemma volume_coord_zero {n : ℕ} (i : Fin n) :
    volume {x : Fin n → ℝ | x i = 0} = 0 := by
  let S : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj i)
  have hS : (S : Set (Fin n → ℝ)) = {x : Fin n → ℝ | x i = 0} := by
    ext x
    simp [S]
  rw [← hS]
  refine Measure.addHaar_submodule volume S ?_
  intro htop
  have hmem : Pi.single i (1 : ℝ) ∈ S := by
    rw [htop]
    trivial
  have h0 : (Pi.single i (1 : ℝ) : Fin n → ℝ) i = 0 := hmem
  simp at h0

private lemma volume_compl_iUnion_orthant {n : ℕ} :
    volume (⋃ σ : Fin n → Bool, orthant σ)ᶜ = 0 := by
  have hsub : (⋃ σ : Fin n → Bool, orthant σ)ᶜ ⊆ ⋃ i : Fin n, {x : Fin n → ℝ | x i = 0} := by
    intro x hx
    rw [Set.mem_compl_iff, Set.mem_iUnion] at hx
    push Not at hx
    by_contra hne
    rw [Set.mem_iUnion] at hne
    push Not at hne
    let σ : Fin n → Bool := fun i => decide (0 < x i)
    have hxσ : x ∈ orthant σ := by
      intro i
      by_cases hpos : 0 < x i
      · simp [σ, hpos, signVal]
      · have hneg : x i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hne i)
        simp [σ, hpos, signVal]
        linarith
    exact hx σ hxσ
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun i => volume_coord_zero i

private lemma abs_eq_signVal_mul {b : Bool} {r : ℝ} (h : 0 < signVal b * r) :
    |r| = signVal b * r := by
  cases b <;> simp [signVal] at h ⊢ <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_134019.main := by
  intro n A b hint
  have hUnion : (⋃ σ ∈ (Finset.univ : Finset (Fin n → Bool)), orthant σ) =
      ⋃ σ : Fin n → Bool, orthant σ := by
    ext x
    simp
  have hfull : ∫ x : Fin n → ℝ, integrand A b x =
      ∫ x in ⋃ σ : Fin n → Bool, orthant σ, integrand A b x := by
    rw [Measure.restrict_eq_self_of_ae_mem]
    rw [ae_iff]
    exact volume_compl_iUnion_orthant
  rw [hfull, ← hUnion]
  rw [integral_biUnion_finset (Finset.univ : Finset (Fin n → Bool))
    (fun σ _ => measurableSet_orthant σ)
    (fun σ _ τ _ hne => disjoint_orthant hne)
    (fun σ _ => hint.integrableOn)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine setIntegral_congr_fun (measurableSet_orthant σ) fun x hx => ?_
  simp only [integrand, orthantIntegrand]
  congr 1
  have habs : ∑ i : Fin n, |x i| = ∑ i : Fin n, signVal (σ i) * x i :=
    Finset.sum_congr rfl fun i _ => abs_eq_signVal_mul (hx i)
  rw [habs, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end
