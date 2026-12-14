import OMAStatements.S_mo_319854

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_319854.main := by
  intro R _ ⟨P, hproj, hsep, hcomm⟩
  classical
  let T : Set R := {r : R | ∃ (f : P →ₗ[R] R) (x : P), f x = r}
  let I : Submodule R R := Submodule.span R T
  have h1_mem : (1 : R) ∈ I := by
    let q₁ : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ I) := ModuleCat.ofHom I.mkQ
    let q₂ : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ I) := 0
    have hq_eq : q₁ = q₂ := by
      apply hsep
      intro X hX φ
      cases hX
      ext x
      have hx : φ.hom x ∈ I := Submodule.subset_span ⟨φ.hom, x, rfl⟩
      change I.mkQ (φ.hom x) = 0
      exact (Submodule.Quotient.mk_eq_zero I).mpr hx
    have h10 : I.mkQ 1 = 0 := ConcreteCategory.congr_hom hq_eq (1 : R)
    exact (Submodule.Quotient.mk_eq_zero I).mp h10
  obtain ⟨n, c, y, hy⟩ := Submodule.mem_span_set'.mp h1_mem
  let f : Fin n → (P →ₗ[R] R) := fun i => Classical.choose (y i).property
  let p₀ : Fin n → P := fun i => Classical.choose (Classical.choose_spec (y i).property)
  have hfp₀ : ∀ i, f i (p₀ i) = (y i : R) := fun i =>
    Classical.choose_spec (Classical.choose_spec (y i).property)
  let p : Fin n → P := fun i => c i • p₀ i
  have hsum_one : ∑ i : Fin n, f i (p i) = 1 := by
    calc ∑ i : Fin n, f i (p i)
        = ∑ i : Fin n, c i • (y i : R) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [p]
            rw [map_smul, hfp₀ i]
      _ = 1 := hy
  let S : Finset P := Finset.univ.image p
  have hspan : Submodule.span R (S : Set P) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hcomm_ij : ∀ i j : Fin n,
        (f j (p j) * f i (p i)) • x = (f i (p j) * f j x) • p i := by
      intro i j
      let α : Module.End R P := (f i).smulRight x
      let β : Module.End R P := (f j).smulRight (p i)
      have h := LinearMap.congr_fun (hcomm α β) (p j)
      simp only [Module.End.mul_apply, α, β, LinearMap.smulRight_apply, map_smul, smul_smul] at h
      exact h
    have hx_eq : x = ∑ i : Fin n, (∑ j : Fin n, f i (p j) * f j x) • p i := by
      calc x = (1 * 1 : R) • x := by rw [one_mul, one_smul]
        _ = ((∑ j : Fin n, f j (p j)) * (∑ i : Fin n, f i (p i))) • x := by
            rw [hsum_one]
        _ = (∑ i : Fin n, ∑ j : Fin n, f j (p j) * f i (p i)) • x := by
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ i : Fin n, ∑ j : Fin n, (f j (p j) * f i (p i)) • x := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_smul]
        _ = ∑ i : Fin n, ∑ j : Fin n, (f i (p j) * f j x) • p i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcomm_ij i j
        _ = ∑ i : Fin n, (∑ j : Fin n, f i (p j) * f j x) • p i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm
    rw [hx_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_univ i)))
  have hfin : Module.Finite R P := ⟨⟨S, hspan⟩⟩
  exact ⟨P, hfin, hproj, hsep, hcomm⟩
