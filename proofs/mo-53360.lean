import OMAStatements.S_mo_53360

open Set Filter TopologicalSpace ContinuousMap
open scoped Topology

open OMA.S_mo_53360

private lemma extendMap_eqOn {U : Set ℂ} (f : C(U, ℂ)) {z : ℂ} (hz : z ∈ U) :
    extendMap f z = f ⟨z, hz⟩ := by
  simp [extendMap, hz]

private lemma deriv_extendMap_add {U : Set ℂ} (hU : IsOpen U) (f g : Holomorphic U)
    {z : ℂ} (hz : z ∈ U) :
    deriv (extendMap (f + g).val) z = deriv (extendMap f.val) z + deriv (extendMap g.val) z := by
  have heq : extendMap (f + g).val =ᶠ[𝓝 z] fun w => extendMap f.val w + extendMap g.val w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    simp [extendMap, hw]
  rw [heq.deriv_eq]
  have hf : DifferentiableAt ℂ (extendMap f.val) z := f.property.differentiableAt (hU.mem_nhds hz)
  have hg : DifferentiableAt ℂ (extendMap g.val) z := g.property.differentiableAt (hU.mem_nhds hz)
  exact deriv_add hf hg

private lemma deriv_extendMap_smul {U : Set ℂ} (hU : IsOpen U) (a : ℂ) (f : Holomorphic U)
    {z : ℂ} (hz : z ∈ U) :
    deriv (extendMap (a • f).val) z = a * deriv (extendMap f.val) z := by
  have heq : extendMap (a • f).val =ᶠ[𝓝 z] fun w => a * extendMap f.val w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    simp [extendMap, hw]
  rw [heq.deriv_eq]
  have hf : DifferentiableAt ℂ (extendMap f.val) z := f.property.differentiableAt (hU.mem_nhds hz)
  exact deriv_const_mul a hf

private lemma isClosed_holomorphic (U : Set ℂ) (hU : IsOpen U) :
    IsClosed (Holomorphic U : Set C(U, ℂ)) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  rw [← closure_subset_iff_isClosed]
  intro f hf
  rw [mem_closure_iff_clusterPt] at hf
  have hne : (𝓝 f ⊓ 𝓟 (Holomorphic U : Set C(U, ℂ))).NeBot := hf
  have htend : Tendsto (fun g : C(U, ℂ) => g) (𝓝 f ⊓ 𝓟 (Holomorphic U : Set C(U, ℂ))) (𝓝 f) :=
    tendsto_inf_left tendsto_id
  have hlocOn : TendstoLocallyUniformlyOn (fun (g : C(U, ℂ)) (z : ℂ) => extendMap g z)
      (extendMap f) (𝓝 f ⊓ 𝓟 (Holomorphic U : Set C(U, ℂ))) U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hKU hK
    have hK' : IsCompact ((Subtype.val : U → ℂ) ⁻¹' K) :=
      (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe]))
    have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp htend)) _ hK'
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with g hg z hz
    have hzU : z ∈ U := hKU hz
    rw [extendMap_eqOn f hzU, extendMap_eqOn g hzU]
    exact hg ⟨z, hzU⟩ hz
  have hdiff : ∀ᶠ g : C(U, ℂ) in 𝓝 f ⊓ 𝓟 (Holomorphic U : Set C(U, ℂ)),
      DifferentiableOn ℂ (extendMap g) U := by
    exact Filter.eventually_inf_principal.mpr (Eventually.of_forall fun g hg => hg)
  exact hlocOn.differentiableOn hdiff hU

private lemma part1 (U : Set ℂ) (hU : IsOpen U) :
    CompleteSpace (Holomorphic U) ∧ MetrizableSpace (Holomorphic U) ∧
      IsTopologicalAddGroup (Holomorphic U) ∧ ContinuousSMul ℂ (Holomorphic U) ∧
      LocallyConvexSpace ℝ ((Holomorphic U).restrictScalars ℝ) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  have : CompactlyGeneratedSpace U := inferInstance
  have : CompleteSpace C(U, ℂ) := inferInstance
  have : PseudoMetrizableSpace C(U, ℂ) := inferInstance
  have : MetrizableSpace C(U, ℂ) := inferInstance
  refine ⟨?_, Topology.IsEmbedding.subtypeVal.metrizableSpace, inferInstance, inferInstance, inferInstance⟩
  exact (isClosed_holomorphic U hU).completeSpace_coe

private lemma const_of_deriv_eq_zero_on_connected {U : Set ℂ} (hU : IsOpen U) (hconn : IsConnected U)
    {g : ℂ → ℂ} (hdiff : DifferentiableOn ℂ g U) (hderiv : ∀ z ∈ U, deriv g z = 0) :
    ∃ c : ℂ, ∀ z ∈ U, g z = c := by
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  refine ⟨g z₀, ?_⟩
  let S : Set ℂ := {z ∈ U | g z = g z₀}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzU, hgz⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    refine ⟨r, hr, fun w hw => ⟨hball hw, ?_⟩⟩
    have hconv : Convex ℝ (Metric.ball z r) := convex_ball z r
    have hdiff_b : DifferentiableOn ℂ g (Metric.ball z r) := hdiff.mono hball
    have hfd : ∀ x ∈ Metric.ball z r, fderivWithin ℝ g (Metric.ball z r) x = 0 := by
      intro x hx
      have hda : DifferentiableAt ℂ g x := hdiff.differentiableAt (hU.mem_nhds (hball hx))
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
      have hhd : HasDerivAt g 0 x := by
        rw [← hderiv x (hball hx)]
        exact hda.hasDerivAt
      simpa using (hhd.hasFDerivAt.restrictScalars ℝ).fderiv
    have hconst := hconv.is_const_of_fderivWithin_eq_zero (hdiff_b.restrictScalars ℝ) hfd
      (Metric.mem_ball_self hr) hw
    rw [hconst.symm, hgz]
  have hSc_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzU, hgz⟩
    have hne : g z ≠ g z₀ := fun h => hgz ⟨hzU, h⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    refine ⟨r, hr, fun w hw => ⟨hball hw, fun hmem => ?_⟩⟩
    have hconv : Convex ℝ (Metric.ball z r) := convex_ball z r
    have hdiff_b : DifferentiableOn ℂ g (Metric.ball z r) := hdiff.mono hball
    have hfd : ∀ x ∈ Metric.ball z r, fderivWithin ℝ g (Metric.ball z r) x = 0 := by
      intro x hx
      have hda : DifferentiableAt ℂ g x := hdiff.differentiableAt (hU.mem_nhds (hball hx))
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
      have hhd : HasDerivAt g 0 x := by
        rw [← hderiv x (hball hx)]
        exact hda.hasDerivAt
      simpa using (hhd.hasFDerivAt.restrictScalars ℝ).fderiv
    have hconst := hconv.is_const_of_fderivWithin_eq_zero (hdiff_b.restrictScalars ℝ) hfd
      (Metric.mem_ball_self hr) hw
    exact hne (hconst.trans hmem.2)
  have hsub : U ⊆ S ∪ (U \ S) := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hdisj : U ∩ (S ∩ (U \ S)) = ∅ := by
    ext z; simp
  have h1 : (U ∩ S).Nonempty := ⟨z₀, hz₀, hz₀, rfl⟩
  have h2 : ¬ (U ∩ (U \ S)).Nonempty := by
    intro hne
    have := hconn.isPreconnected S (U \ S) hS_open hSc_open hsub h1 hne
    rw [hdisj] at this
    exact Set.not_nonempty_empty this
  intro z hz
  by_contra hne
  exact h2 ⟨z, hz, hz, fun h => hne h.2⟩

private lemma part2 (U : Set ℂ) (hU : IsOpen U) (hconn : IsConnected U) :
    ¬ IsClosed (Conformal U) ∧
      ∀ f ∈ Conformal U, ∀ g : Holomorphic U,
        (∀ a : ℂ, f + a • g ∈ Conformal U) ↔
          ∃ c : ℂ, ∀ z : U, g.val z = c := by
  constructor
  · intro hclosed
    let idC : C(U, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
    have hid_hol : idC ∈ Holomorphic U := by
      change DifferentiableOn ℂ (extendMap idC) U
      exact differentiableOn_id.congr (fun z hz => by simp [extendMap, idC, hz])
    let idH : Holomorphic U := ⟨idC, hid_hol⟩
    have hid_deriv : ∀ z : U, deriv (extendMap idH.val) z = 1 := by
      intro z
      have heq : extendMap idH.val =ᶠ[𝓝 (z : ℂ)] id := by
        filter_upwards [hU.mem_nhds z.property] with w hw
        simp [extendMap, idH, idC, hw]
      rw [heq.deriv_eq, deriv_id]
    have hmem : ∀ n : ℕ, (((n : ℂ) + 1)⁻¹ • idH) ∈ Conformal U := by
      intro n z
      rw [deriv_extendMap_smul hU _ idH z.property, hid_deriv z, mul_one]
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact inv_ne_zero hne
    have htend : Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹ • idH)) atTop (𝓝 (0 : Holomorphic U)) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
        have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
        simpa [Function.comp_def] using hc
      simpa using h0.smul_const idH
    have h0_mem : (0 : Holomorphic U) ∈ Conformal U :=
      hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
    obtain ⟨z₀, hz₀⟩ := hconn.nonempty
    have h0_deriv : deriv (extendMap (0 : Holomorphic U).val) z₀ = 0 := by
      have heq : extendMap (0 : Holomorphic U).val =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := by
        filter_upwards [hU.mem_nhds hz₀] with w hw
        simp [extendMap, hw]
      rw [heq.deriv_eq, deriv_const]
    exact h0_mem ⟨z₀, hz₀⟩ h0_deriv
  · intro f hf g
    constructor
    · intro hall
      have hderiv0 : ∀ z ∈ U, deriv (extendMap g.val) z = 0 := by
        intro z hz
        by_contra hne
        let a : ℂ := -(deriv (extendMap f.val) z) / (deriv (extendMap g.val) z)
        have hconf := hall a ⟨z, hz⟩
        rw [deriv_extendMap_add hU f (a • g) hz, deriv_extendMap_smul hU a g hz] at hconf
        apply hconf
        dsimp [a]
        field_simp [hne]
        ring
      obtain ⟨c, hc⟩ := const_of_deriv_eq_zero_on_connected hU hconn g.property hderiv0
      exact ⟨c, fun z => by rw [← extendMap_eqOn g.val z.property]; exact hc z z.property⟩
    · rintro ⟨c, hc⟩ a z
      rw [deriv_extendMap_add hU f (a • g) z.property, deriv_extendMap_smul hU a g z.property]
      have hg0 : deriv (extendMap g.val) z = 0 := by
        have heq : extendMap g.val =ᶠ[𝓝 (z : ℂ)] fun _ => c := by
          filter_upwards [hU.mem_nhds z.property] with w hw
          rw [extendMap_eqOn g.val hw, hc ⟨w, hw⟩]
        rw [heq.deriv_eq, deriv_const]
      rw [hg0, mul_zero, add_zero]
      exact hf z

theorem OMA.solution : type_of% @OMA.S_mo_53360.main :=
  ⟨part1, part2⟩
