import OMAStatements.S_mo_53360

open Set Filter TopologicalSpace ContinuousMap
open scoped Topology

open OMA.S_mo_53360

private lemma planeExt_of_mem {U : Set ℂ} (f : C(U, ℂ)) {z : ℂ} (hz : z ∈ U) :
    planeExt f z = f ⟨z, hz⟩ := by
  have := Subtype.val_injective.extend_apply (f := ((↑) : U → ℂ)) (⇑f) 0 ⟨z, hz⟩
  simpa [planeExt] using this

private lemma planeExt_eventuallyEq {U : Set ℂ} (hU : IsOpen U) {f : C(U, ℂ)} {h : ℂ → ℂ}
    {z : ℂ} (hz : z ∈ U) (hfh : ∀ w (hw : w ∈ U), f ⟨w, hw⟩ = h w) :
    planeExt f =ᶠ[𝓝 z] h := by
  filter_upwards [hU.mem_nhds hz] with w hw
  rw [planeExt_of_mem f hw, hfh w hw]

private lemma mem_holMaps_iff {U : Set ℂ} (hU : IsOpen U) (f : C(U, ℂ)) :
    f ∈ HolMaps U ↔ DifferentiableOn ℂ (planeExt f) U := by
  constructor
  · intro hf z hz
    exact (hf ⟨z, hz⟩).differentiableWithinAt
  · intro hf z
    exact hf.differentiableAt (hU.mem_nhds z.property)

private lemma diffAt_of_mem {U : Set ℂ} (f : HolMaps U) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℂ (planeExt (f : C(U, ℂ))) z :=
  f.property ⟨z, hz⟩

private lemma deriv_planeExt_add {U : Set ℂ} (hU : IsOpen U) (f g : HolMaps U)
    {z : ℂ} (hz : z ∈ U) :
    deriv (planeExt ((f + g : HolMaps U) : C(U, ℂ))) z =
      deriv (planeExt (f : C(U, ℂ))) z + deriv (planeExt (g : C(U, ℂ))) z := by
  have heq : planeExt ((f + g : HolMaps U) : C(U, ℂ)) =ᶠ[𝓝 z]
      fun w => planeExt (f : C(U, ℂ)) w + planeExt (g : C(U, ℂ)) w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    simp [planeExt_of_mem _ hw]
  rw [heq.deriv_eq]
  exact deriv_add (diffAt_of_mem f hz) (diffAt_of_mem g hz)

private lemma deriv_planeExt_smul {U : Set ℂ} (hU : IsOpen U) (a : ℂ) (f : HolMaps U)
    {z : ℂ} (hz : z ∈ U) :
    deriv (planeExt ((a • f : HolMaps U) : C(U, ℂ))) z = a * deriv (planeExt (f : C(U, ℂ))) z := by
  have heq : planeExt ((a • f : HolMaps U) : C(U, ℂ)) =ᶠ[𝓝 z]
      fun w => a * planeExt (f : C(U, ℂ)) w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    simp [planeExt_of_mem _ hw]
  rw [heq.deriv_eq]
  exact deriv_const_mul a (diffAt_of_mem f hz)

private lemma isClosed_holMaps (U : Set ℂ) (hU : IsOpen U) :
    IsClosed (HolMaps U : Set C(U, ℂ)) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  rw [← closure_subset_iff_isClosed]
  intro f hf
  rw [mem_closure_iff_clusterPt] at hf
  have hne : (𝓝 f ⊓ 𝓟 (HolMaps U : Set C(U, ℂ))).NeBot := hf
  have htend : Tendsto (fun g : C(U, ℂ) => g) (𝓝 f ⊓ 𝓟 (HolMaps U : Set C(U, ℂ))) (𝓝 f) :=
    tendsto_inf_left tendsto_id
  have hlocOn : TendstoLocallyUniformlyOn (fun (g : C(U, ℂ)) (z : ℂ) => planeExt g z)
      (planeExt f) (𝓝 f ⊓ 𝓟 (HolMaps U : Set C(U, ℂ))) U := by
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
    rw [planeExt_of_mem f hzU, planeExt_of_mem g hzU]
    exact hg ⟨z, hzU⟩ hz
  have hdiff : ∀ᶠ g : C(U, ℂ) in 𝓝 f ⊓ 𝓟 (HolMaps U : Set C(U, ℂ)),
      DifferentiableOn ℂ (planeExt g) U := by
    exact Filter.eventually_inf_principal.mpr
      (Eventually.of_forall fun g hg => (mem_holMaps_iff hU g).mp hg)
  exact (mem_holMaps_iff hU f).mpr (hlocOn.differentiableOn hdiff hU)

private lemma part1 (U : Set ℂ) (hU : IsOpen U) :
    IsClosed (HolMaps U : Set C(U, ℂ)) ∧
      CompleteSpace (HolMaps U) ∧ MetrizableSpace (HolMaps U) ∧
      IsTopologicalAddGroup (HolMaps U) ∧ ContinuousSMul ℂ (HolMaps U) ∧
      LocallyConvexSpace ℝ ((HolMaps U).restrictScalars ℝ) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  have : CompactlyGeneratedSpace U := inferInstance
  have : CompleteSpace C(U, ℂ) := inferInstance
  have : PseudoMetrizableSpace C(U, ℂ) := inferInstance
  have : MetrizableSpace C(U, ℂ) := inferInstance
  refine ⟨isClosed_holMaps U hU, ?_, Topology.IsEmbedding.subtypeVal.metrizableSpace,
    inferInstance, inferInstance, inferInstance⟩
  exact (isClosed_holMaps U hU).completeSpace_coe

private lemma const_of_deriv_eq_zero_on_connected {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsConnected U) {g : ℂ → ℂ} (hdiff : DifferentiableOn ℂ g U)
    (hderiv : ∀ z ∈ U, deriv g z = 0) :
    ∃ c : ℂ, ∀ z ∈ U, g z = c := by
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  refine ⟨g z₀, ?_⟩
  have hloc : ∀ z ∈ U, ∃ r > 0, Metric.ball z r ⊆ U ∧ ∀ w ∈ Metric.ball z r, g w = g z := by
    intro z hzU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    refine ⟨r, hr, hball, fun w hw => ?_⟩
    have hdiff_b : DifferentiableOn ℂ g (Metric.ball z r) := hdiff.mono hball
    have hfd : ∀ x ∈ Metric.ball z r, fderivWithin ℝ g (Metric.ball z r) x = 0 := by
      intro x hx
      have hda : DifferentiableAt ℂ g x := hdiff.differentiableAt (hU.mem_nhds (hball hx))
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
      have hhd : HasDerivAt g 0 x := by
        rw [← hderiv x (hball hx)]
        exact hda.hasDerivAt
      simpa using (hhd.hasFDerivAt.restrictScalars ℝ).fderiv
    exact ((convex_ball z r).is_const_of_fderivWithin_eq_zero (hdiff_b.restrictScalars ℝ) hfd
      (Metric.mem_ball_self hr) hw).symm ▸ rfl
  let S : Set ℂ := {z ∈ U | g z = g z₀}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzU, hgz⟩
    obtain ⟨r, hr, hball, hconst⟩ := hloc z hzU
    exact ⟨r, hr, fun w hw => ⟨hball hw, (hconst w hw).trans hgz⟩⟩
  have hSc_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzU, hgz⟩
    obtain ⟨r, hr, hball, hconst⟩ := hloc z hzU
    refine ⟨r, hr, fun w hw => ⟨hball hw, fun hmem => hgz ⟨hzU, ?_⟩⟩⟩
    exact (hconst w hw).symm.trans hmem.2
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
    (ConformalLocus U).Nonempty ∧ ¬ IsClosed (ConformalLocus U) ∧
      ∀ f ∈ ConformalLocus U, ∀ g : HolMaps U,
        ((∀ a : ℂ, f + a • g ∈ ConformalLocus U) ↔
          ∃ c : ℂ, (g : C(U, ℂ)) = ContinuousMap.const U c) := by
  let idC : C(U, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hid_hol : idC ∈ HolMaps U := by
    rw [mem_holMaps_iff hU]
    exact differentiableOn_id.congr (fun z hz => by
      rw [planeExt_of_mem idC hz]; rfl)
  let idH : HolMaps U := ⟨idC, hid_hol⟩
  have hid_deriv : ∀ z : U, deriv (planeExt (idH : C(U, ℂ))) z = 1 := by
    intro z
    have heq : planeExt (idH : C(U, ℂ)) =ᶠ[𝓝 (z : ℂ)] id :=
      planeExt_eventuallyEq hU z.property (fun w hw => rfl)
    rw [heq.deriv_eq, deriv_id]
  have hid_conf : idH ∈ ConformalLocus U := fun z => by
    rw [hid_deriv z]; exact one_ne_zero
  refine ⟨⟨idH, hid_conf⟩, ?_, ?_⟩
  · intro hclosed
    have hmem : ∀ n : ℕ, (((n : ℂ) + 1)⁻¹ • idH) ∈ ConformalLocus U := by
      intro n z
      rw [deriv_planeExt_smul hU _ idH z.property, hid_deriv z, mul_one]
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact inv_ne_zero hne
    have htend : Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹ • idH)) atTop
        (𝓝 (0 : HolMaps U)) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
        have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
        simpa [Function.comp_def] using hc
      simpa using h0.smul_const idH
    have h0_mem : (0 : HolMaps U) ∈ ConformalLocus U :=
      hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
    obtain ⟨z₀, hz₀⟩ := hconn.nonempty
    have h0_deriv : deriv (planeExt ((0 : HolMaps U) : C(U, ℂ))) z₀ = 0 := by
      have heq : planeExt ((0 : HolMaps U) : C(U, ℂ)) =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) :=
        planeExt_eventuallyEq hU hz₀ (fun w hw => rfl)
      rw [heq.deriv_eq, deriv_const]
    exact h0_mem ⟨z₀, hz₀⟩ h0_deriv
  · intro f hf g
    constructor
    · intro hall
      have hderiv0 : ∀ z ∈ U, deriv (planeExt (g : C(U, ℂ))) z = 0 := by
        intro z hz
        by_contra hne
        let a : ℂ := -(deriv (planeExt (f : C(U, ℂ))) z) / (deriv (planeExt (g : C(U, ℂ))) z)
        have hconf := hall a ⟨z, hz⟩
        rw [deriv_planeExt_add hU f (a • g) hz, deriv_planeExt_smul hU a g hz] at hconf
        apply hconf
        dsimp [a]
        field_simp [hne]
        ring
      obtain ⟨c, hc⟩ := const_of_deriv_eq_zero_on_connected hU hconn
        ((mem_holMaps_iff hU _).mp g.property) hderiv0
      refine ⟨c, ?_⟩
      ext z
      rw [ContinuousMap.const_apply, ← planeExt_of_mem (g : C(U, ℂ)) z.property]
      exact hc z z.property
    · rintro ⟨c, hc⟩ a z
      rw [deriv_planeExt_add hU f (a • g) z.property, deriv_planeExt_smul hU a g z.property]
      have hg0 : deriv (planeExt (g : C(U, ℂ))) z = 0 := by
        have heq : planeExt (g : C(U, ℂ)) =ᶠ[𝓝 (z : ℂ)] fun _ => c :=
          planeExt_eventuallyEq hU z.property (fun w hw => by rw [hc]; rfl)
        rw [heq.deriv_eq, deriv_const]
      rw [hg0, mul_zero, add_zero]
      exact hf z

theorem OMA.solution : type_of% @OMA.S_mo_53360.main :=
  fun U hU => ⟨part1 U hU, part2 U hU⟩
