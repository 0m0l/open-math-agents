import OMAReductions.R_mo_199122_R1

/-! The approximation property transfers along a group isomorphism `e : G ≃* K`.
Pull each functional `l i` on `K → ℂ` back to `G → ℂ` by precomposing with `e.symm`
(`LinearMap.funLeft`). Contractive Schur multipliers on `G` become contractive multipliers on `K`
(reindex the embedding by `e.symm`, which is multiplicative), and the finitely supported
approximants move along `mapDomain`, so the pulled-back functionals are predual. AP for `G` then
gives `u'`, and `equivMapDomain e u'` works for `K`. -/

open OMA.S_mo_199122 in
theorem OMA.solution : OMA.R_mo_199122_R1.H2 := by
  unfold OMA.R_mo_199122_R1.H2
  intro G K _ _ e hG
  unfold HasApproximationProperty at hG ⊢
  intro m l hl ε hε
  let P : (G → ℂ) →ₗ[ℂ] (K → ℂ) := LinearMap.funLeft ℂ ℂ (e.symm : K → G)
  have hcon : ∀ f : G → ℂ, ContractiveSchurMultiplier f →
      ContractiveSchurMultiplier (f ∘ e.symm) := by
    intro f hf
    unfold ContractiveSchurMultiplier at hf ⊢
    intro n x M
    have h := hf n (x.trans e.symm.toEquiv.toEmbedding) M
    simpa [map_mul, map_inv] using h
  have hl' : ∀ i, IsPredualFunctional ((l i).comp P) := by
    intro i
    have hi := hl i
    unfold IsPredualFunctional at hi ⊢
    intro δ hδ
    obtain ⟨a, ha⟩ := hi δ hδ
    refine ⟨a.mapDomain e.symm, fun f hf => ?_⟩
    rw [Finsupp.sum_mapDomain_index (h := fun g c => c * f g) (fun _ => zero_mul _)
      (fun _ _ _ => add_mul _ _ _)]
    exact ha (f ∘ e.symm) (hcon f hf)
  obtain ⟨u', hu'⟩ := hG m (fun i => (l i).comp P) hl' ε hε
  refine ⟨Finsupp.equivMapDomain e.toEquiv u', fun i => ?_⟩
  have h1 : ((Finsupp.equivMapDomain e.toEquiv u' : K →₀ ℂ) : K → ℂ) - 1
      = P ((u' : G → ℂ) - 1) := by
    ext k
    simp [P, Finsupp.equivMapDomain_apply]
  rw [h1]
  exact hu' i
