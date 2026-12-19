import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1

/-! The coefficient at one is unchanged by taking the Euler product. -/

-- Credit: @joce

open ArithmeticFunction Filter IsDedekindDomain NumberField
open scoped Topology

private theorem eulerProduct_apply_one_of_factors {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (hf : ∀ i, f i 1 = 1) : eulerProduct f 1 = 1 := by
  classical
  let : UniformSpace ℤ := ⊥
  let : UniformSpace (ArithmeticFunction ℤ) := .comap ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) inferInstance
  have hc : Topology.IsInducing ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) := ⟨rfl⟩
  by_cases h : Multipliable f
  · have ht := (hc.tendsto_nhds_iff.mp h.hasProd).apply_nhds 1
    have hfinite (s : Finset ι) : (∏ i ∈ s, f i) 1 = 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [Finset.prod_insert hi, hf i, ih]
    have ht' : Tendsto (fun s : Finset ι => (∏ i ∈ s, f i) 1) atTop (𝓝 (1 : ℤ)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun s => (hfinite s).symm)
    have hdisc : DiscreteTopology ℤ := ⟨rfl⟩
    exact tendsto_nhds_unique ht ht'
  · rw [eulerProduct, tprod_eq_one_of_not_multipliable h, one_one]

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H2_R1.H1 := by
  intro K _ _ _ E _
  unfold WeierstrassCurve.LFunction
  apply eulerProduct_apply_one_of_factors
  intro p
  simp [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries]
