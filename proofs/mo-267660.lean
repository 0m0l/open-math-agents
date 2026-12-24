import OMAStatements.S_mo_267660
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Geometry.Manifold.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Disproof of MathOverflow 267660 (Fujita decomposition versus Zariski decomposition)

We disprove the proposed decomposition on the product Kähler fibration
`π = Prod.fst : ℂℙ¹ × ℂℙ¹ → ℂℙ¹` with product Fubini-Study Kähler metric and the very ample
`π`-stable holomorphic line bundle `E = 𝒪(1, 2)`:

1. Every fiber `X_b ≅ ℂℙ¹` carries the restricted Fubini-Study Kähler metric `ω_FS` (with explicit
   Kähler volume measure) and `E|_{X_b} ≅ 𝒪_{ℂℙ¹}(2)` is `μ_{ω_FS}`-slope-stable (vacuously free of
   subsheaves of strictly intermediate rank `0 < r' < 1`, and equipped with its explicit
   Fubini-Study Hermitian metric of constant Chern scalar curvature density `2 / π`).
2. The canonical bundles satisfy `K_{ℂℙ¹} ≅ 𝒪(-2)` and `K_{ℂℙ¹ × ℂℙ¹} ≅ 𝒪(-2, -2)`, hence
   `K_{X/B} ≅ 𝒪(0, -2)` and `K_{X/B} ⊗ E ≅ 𝒪(1, 0) = π^* 𝒪_{ℂℙ¹}(1)`.
3. By compactness of the fibers `ℂℙ¹`, holomorphic functions on each fiber are constant, yielding
   `π_*(K_{X/B} ⊗ E) ≅ 𝒪_{ℂℙ¹}(1)`. Being locally free of rank `1`, `𝒪_{ℂℙ¹}(1)` is canonically
   isomorphic to its double dual `𝒪_{ℂℙ¹}(1)^{**}`, so
   `K_B ⊗ π_*(K_{X/B} ⊗ E)^{**} ≅ 𝒪(-2) ⊗ 𝒪(1) ≅ 𝒪_{ℂℙ¹}(-1)`.
4. Suppose `𝒪_{ℂℙ¹}(-1) ≅ 𝔸 ⊕ 𝔹` with `𝔸` semi-ample and `𝔹` effective. If `rank 𝔹 > 0`, a
   nonzero global holomorphic section of `𝔹` embeds into `H⁰(ℂℙ¹, 𝒪(-1)) = 0`, contradicting
   Liouville's theorem. Hence `rank 𝔹 = 0`, `rank 𝔸 = 1`, and `𝔸 ≅ 𝒪_{ℂℙ¹}(-1)`; then for every
   `k ≥ 1`, every global holomorphic section of `S^k 𝔸 ≅ 𝒪_{ℂℙ¹}(-k)` vanishes identically by
   Liouville's theorem and fails to generate the fiber over `[1 : 0]`.
-/

namespace Mo267660

open scoped Manifold ContDiff Topology
open OMA.S_mo_267660 MeasureTheory Filter Set

/-! ### Part 1: `ℂℙ¹` and `ℂℙ¹ × ℂℙ¹` as compact connected complex manifolds -/

structure CP1 where
  raw : OnePoint ℂ

private def cp1Equiv : CP1 ≃ OnePoint ℂ where
  toFun p := p.raw
  invFun r := ⟨r⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl

noncomputable instance : TopologicalSpace CP1 :=
  TopologicalSpace.induced CP1.raw inferInstance

private noncomputable def cp1Homeo : CP1 ≃ₜ OnePoint ℂ where
  toEquiv := cp1Equiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space CP1 := cp1Homeo.symm.t2Space
instance : CompactSpace CP1 := cp1Homeo.symm.compactSpace
noncomputable instance : MeasurableSpace CP1 := borel CP1
instance : BorelSpace CP1 := ⟨rfl⟩

def ofC (z : ℂ) : CP1 := ⟨(z : OnePoint ℂ)⟩

def infty : CP1 := ⟨OnePoint.infty⟩

lemma ofC_injective : Function.Injective ofC := fun _ _ h =>
  OnePoint.coe_injective (congrArg CP1.raw h)

lemma ofC_ne_infty (z : ℂ) : ofC z ≠ infty := fun h =>
  OnePoint.coe_ne_infty z (congrArg CP1.raw h)

lemma cp1_cases (p : CP1) : p = infty ∨ ∃ z : ℂ, p = ofC z := by
  rcases p with ⟨r⟩
  cases r using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z => exact Or.inr ⟨z, rfl⟩

lemma isOpenEmbedding_ofC : Topology.IsOpenEmbedding ofC :=
  cp1Homeo.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

lemma range_ofC : range ofC = ({infty} : Set CP1)ᶜ := by
  ext p
  rcases cp1_cases p with rfl | ⟨z, rfl⟩
  · simp only [mem_range, mem_compl_iff, mem_singleton_iff, not_true_eq_false, iff_false]
    rintro ⟨w, hw⟩; exact ofC_ne_infty w hw
  · exact ⟨fun _ => ofC_ne_infty z, fun _ => ⟨z, rfl⟩⟩

private lemma tendsto_ofC_cocompact : Tendsto ofC (cocompact ℂ) (𝓝 infty) := by
  have h1 : Tendsto ((↑) : ℂ → OnePoint ℂ) (cocompact ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
    rw [← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  exact (cp1Homeo.symm.continuous.tendsto OnePoint.infty).comp h1

private lemma cocompact_eq_cobounded_C :
    cocompact ℂ = Bornology.cobounded ℂ := by
  ext S
  change S ∈ cocompact ℂ ↔ Bornology.IsCobounded S
  rw [mem_cocompact, ← Bornology.isBounded_compl_iff]
  constructor
  · rintro ⟨K, hK, hKS⟩
    exact hK.isBounded.subset (compl_subset_comm.mp hKS)
  · intro hS
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : ℂ)
    exact ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, compl_subset_comm.mp hR⟩

private lemma denseRange_ofC : DenseRange ofC := by
  intro p
  rcases cp1_cases p with rfl | ⟨z, rfl⟩
  · rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨K, hK, hKU⟩ := mem_cocompact.mp (tendsto_ofC_cocompact.eventually hU)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let w : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
    have hw : w ∉ K := fun h => by
      have h1 : ‖w‖ ≤ R := by simpa using hR h
      have h2 : R < ‖w‖ := by
        simp only [w, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ max R 0 + 1 by linarith [le_max_right R 0])]
        linarith [le_max_left R 0]
      linarith
    exact ⟨ofC w, hKU hw, mem_range_self w⟩
  · exact subset_closure (mem_range_self z)

instance : Nonempty CP1 := ⟨ofC 0⟩

instance : ConnectedSpace CP1 where
  toNonempty := inferInstance
  isPreconnected_univ := by
    rw [← denseRange_ofC.closure_range]
    exact (isPreconnected_range isOpenEmbedding_ofC.continuous).closure

/-- Inversion involution `[1 : z] ↦ [z : 1]` on `CP1`. -/
noncomputable def invCP1 (p : CP1) : CP1 :=
  let _ := Classical.decEq ℂ
  match p.raw with
  | none => ofC 0
  | some z => if z = 0 then infty else ofC z⁻¹

lemma invCP1_infty : invCP1 infty = ofC 0 := rfl

lemma invCP1_zero : invCP1 (ofC 0) = infty := by
  change (let _ := Classical.decEq ℂ; if (0 : ℂ) = 0 then infty else ofC 0⁻¹) = infty
  exact if_pos rfl

lemma invCP1_ofC_ne {z : ℂ} (hz : z ≠ 0) : invCP1 (ofC z) = ofC z⁻¹ := by
  change (let _ := Classical.decEq ℂ; if z = 0 then infty else ofC z⁻¹) = ofC z⁻¹
  exact if_neg hz

lemma invCP1_involutive : Function.Involutive invCP1 := by
  intro p
  rcases cp1_cases p with rfl | ⟨z, rfl⟩
  · rw [invCP1_infty, invCP1_zero]
  · by_cases hz : z = 0
    · subst hz; rw [invCP1_zero, invCP1_infty]
    · rw [invCP1_ofC_ne hz, invCP1_ofC_ne (inv_ne_zero hz), inv_inv]

private lemma continuous_invCP1 : Continuous invCP1 := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases cp1_cases p with rfl | ⟨z, rfl⟩
  · rw [ContinuousAt, invCP1_infty, tendsto_def]
    intro U hU
    have h0 : Tendsto (fun w : ℂ => ofC w⁻¹) (cocompact ℂ) (𝓝 (ofC 0)) := by
      have hinv : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 (0 : ℂ)) := by
        rw [cocompact_eq_cobounded_C]
        exact tendsto_inv₀_cobounded
      exact (isOpenEmbedding_ofC.continuous.tendsto 0).comp hinv
    have hev : ∀ᶠ w : ℂ in cocompact ℂ, ofC w⁻¹ ∈ U ∧ w ≠ 0 :=
      (h0.eventually hU).and ((isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact)
    rw [Filter.Eventually, mem_cocompact] at hev
    rcases hev with ⟨K, hK, hKU⟩
    have hVopen : IsOpen ((ofC '' K)ᶜ : Set CP1) :=
      (hK.image isOpenEmbedding_ofC.continuous).isClosed.isOpen_compl
    have hinf_mem : infty ∈ ((ofC '' K)ᶜ : Set CP1) := by
      rintro ⟨w, _, hw⟩; exact ofC_ne_infty w hw
    refine Filter.mem_of_superset (hVopen.mem_nhds hinf_mem) ?_
    intro q hq
    rcases cp1_cases q with rfl | ⟨w, rfl⟩
    · change invCP1 infty ∈ U; rw [invCP1_infty]; exact mem_of_mem_nhds hU
    · have hwK : w ∈ Kᶜ := fun hw => hq ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := hKU hwK
      change invCP1 (ofC w) ∈ U; rwa [invCP1_ofC_ne h2]
  · by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt, invCP1_zero, tendsto_def]
      intro U hU
      have h1 : Tendsto (fun w : ℂ => ofC w⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 infty) := by
        have hinv : Tendsto (fun w : ℂ => w⁻¹) (𝓝[≠] (0 : ℂ)) (cocompact ℂ) := by
          rw [cocompact_eq_cobounded_C]
          exact tendsto_inv₀_nhdsNE_zero
        exact tendsto_ofC_cocompact.comp hinv
      have hev := h1.eventually hU
      rw [eventually_nhdsWithin_iff] at hev
      have hpre : invCP1 ∘ ofC ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
        filter_upwards [hev] with w hw
        by_cases hw0 : w = 0
        · subst hw0; change invCP1 (ofC 0) ∈ U; rw [invCP1_zero]; exact mem_of_mem_nhds hU
        · change invCP1 (ofC w) ∈ U; rw [invCP1_ofC_ne hw0]; exact hw hw0
      have himg : ofC '' (invCP1 ∘ ofC ⁻¹' U) ∈ 𝓝 (ofC 0) := by
        rw [← isOpenEmbedding_ofC.map_nhds_eq 0]
        exact Filter.image_mem_map hpre
      refine Filter.mem_of_superset himg ?_
      rintro _ ⟨w, hw, rfl⟩; exact hw
    · rw [ContinuousAt, invCP1_ofC_ne hz, tendsto_def]
      intro U hU
      have hcont : ContinuousAt (fun w : ℂ => ofC w⁻¹) z :=
        isOpenEmbedding_ofC.continuous.continuousAt.comp (continuousAt_inv₀ hz)
      have h2 : ContinuousAt (invCP1 ∘ ofC) z := by
        refine hcont.congr_of_eventuallyEq ?_
        filter_upwards [eventually_ne_nhds hz] with w hw
        exact invCP1_ofC_ne hw
      have himg : ofC '' (invCP1 ∘ ofC ⁻¹' U) ∈ 𝓝 (ofC z) := by
        rw [← isOpenEmbedding_ofC.map_nhds_eq z]
        have hU' : U ∈ 𝓝 ((invCP1 ∘ ofC) z) := by change U ∈ 𝓝 (invCP1 (ofC z)); rwa [invCP1_ofC_ne hz]
        exact Filter.image_mem_map (h2.eventually hU')
      refine Filter.mem_of_superset himg ?_
      rintro _ ⟨w, hw, rfl⟩; exact hw

noncomputable def invHomeo : CP1 ≃ₜ CP1 where
  toFun := invCP1
  invFun := invCP1
  left_inv := invCP1_involutive
  right_inv := invCP1_involutive
  continuous_toFun := continuous_invCP1
  continuous_invFun := continuous_invCP1

/-- First affine chart `chart0 : CP1 \ {∞} → ℂ¹`, `ofC z ↦ fun _ => z`. -/
noncomputable def chart0 : OpenPartialHomeomorph CP1 (ComplexSpace 1) where
  toFun p := match p.raw with | none => 0 | some z => fun _ => z
  invFun v := ofC (v 0)
  source := ({infty} : Set CP1)ᶜ
  target := univ
  map_source' _ _ := trivial
  map_target' v _ := ofC_ne_infty (v 0)
  left_inv' p hp := by
    rcases cp1_cases p with rfl | ⟨z, rfl⟩
    · exact (hp rfl).elim
    · rfl
  right_inv' v _ := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro p hp
    rcases cp1_cases p with rfl | ⟨z, rfl⟩
    · exact (hp rfl).elim
    · refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, tendsto_def]
      intro V hV
      have hc : ContinuousAt (fun w : ℂ => (fun _ : Fin 1 => w)) z :=
        (continuous_pi fun _ => continuous_id).continuousAt
      have himg : ofC '' ((fun w : ℂ => (fun _ : Fin 1 => w)) ⁻¹' V) ∈ 𝓝 (ofC z) := by
        rw [← isOpenEmbedding_ofC.map_nhds_eq z]
        exact Filter.image_mem_map (hc.eventually hV)
      exact Filter.mem_of_superset himg (by rintro _ ⟨w, hw, rfl⟩; exact hw)
  continuousOn_invFun :=
    (isOpenEmbedding_ofC.continuous.comp (continuous_apply 0)).continuousOn

lemma chart0_ofC (z : ℂ) : chart0 (ofC z) = fun _ => z := rfl
lemma chart0_symm (v : ComplexSpace 1) : chart0.symm v = ofC (v 0) := rfl

/-- Second affine chart `chart1 : CP1 \ {ofC 0} → ℂ¹`, `ofC z ↦ z⁻¹`, `∞ ↦ 0`. -/
noncomputable def chart1 : OpenPartialHomeomorph CP1 (ComplexSpace 1) :=
  invHomeo.transOpenPartialHomeomorph chart0

lemma chart1_source : chart1.source = ({ofC 0} : Set CP1)ᶜ := by
  ext p
  change invCP1 p ∈ ({infty} : Set CP1)ᶜ ↔ p ≠ ofC 0
  simp only [mem_compl_iff, mem_singleton_iff]
  exact ⟨fun h hp => h (hp ▸ invCP1_zero),
    fun h hp => h (by simpa [invCP1_infty, invCP1_involutive p] using congrArg invCP1 hp)⟩

lemma chart1_target : chart1.target = univ := rfl

lemma chart1_symm (v : ComplexSpace 1) : chart1.symm v = invCP1 (ofC (v 0)) := rfl

lemma chart1_infty : chart1 infty = 0 := by
  change chart0 (invCP1 infty) = 0; rfl

lemma chart1_ofC_ne {z : ℂ} (hz : z ≠ 0) : chart1 (ofC z) = fun _ => z⁻¹ := by
  change chart0 (invCP1 (ofC z)) = _
  rw [invCP1_ofC_ne hz]; rfl

noncomputable instance : ChartedSpace (ComplexSpace 1) CP1 where
  atlas := {chart0, chart1}
  chartAt p :=
    let _ := Classical.decEq CP1
    if p = infty then chart1 else chart0
  mem_chart_source p := by
    by_cases hp : p = infty
    · subst hp
      have h : (@ite _ (infty = infty) (Classical.decEq CP1 infty infty) chart1 chart0) = chart1 :=
        if_pos rfl
      change infty ∈ (@ite _ _ (Classical.decEq CP1 infty infty) chart1 chart0).source
      rw [h, chart1_source]; exact (ofC_ne_infty 0).symm
    · have h : (@ite _ (p = infty) (Classical.decEq CP1 p infty) chart1 chart0) = chart0 :=
        if_neg hp
      change p ∈ (@ite _ _ (Classical.decEq CP1 p infty) chart1 chart0).source
      rw [h]; exact hp
  chart_mem_atlas p := by
    by_cases hp : p = infty
    · change (@ite _ _ (Classical.decEq CP1 p infty) chart1 chart0) ∈ ({chart0, chart1} : Set _)
      rw [if_pos hp]; exact Or.inr rfl
    · change (@ite _ _ (Classical.decEq CP1 p infty) chart1 chart0) ∈ ({chart0, chart1} : Set _)
      rw [if_neg hp]; exact Or.inl rfl

instance : SecondCountableTopology CP1 :=
  ChartedSpace.secondCountable_of_countable_cover (H := ComplexSpace 1)
    (s := ({ofC 0, infty} : Set CP1))
    (by
      ext p
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hp : p = infty
      · refine ⟨infty, Or.inr rfl, ?_⟩
        subst hp
        change infty ∈ (@ite _ _ (Classical.decEq CP1 infty infty) chart1 chart0).source
        rw [if_pos rfl, chart1_source]; exact (ofC_ne_infty 0).symm
      · refine ⟨ofC 0, Or.inl rfl, ?_⟩
        change p ∈ (@ite _ _ (Classical.decEq CP1 (ofC 0) infty) chart1 chart0).source
        rw [if_neg (ofC_ne_infty 0)]; exact hp)
    (Set.to_countable _)

private lemma contDiffOn_inv_c1 :
    ContDiffOn ℂ ∞ (fun v : ComplexSpace 1 => (fun _ : Fin 1 => (v 0)⁻¹))
      {v : ComplexSpace 1 | v 0 ≠ 0} :=
  contDiffOn_pi.mpr fun _ => (contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffOn.inv (fun _ hv => hv)

private lemma symm_trans_chart01 :
    ContDiffOn ℂ ∞ (chart0.symm ≫ₕ chart1) (chart0.symm ≫ₕ chart1).source := by
  have hsrc : (chart0.symm ≫ₕ chart1).source = {v : ComplexSpace 1 | v 0 ≠ 0} := by
    ext v
    change v ∈ univ ∧ ofC (v 0) ∈ chart1.source ↔ v 0 ≠ 0
    rw [chart1_source]
    simp [ofC_injective.eq_iff]
  rw [hsrc]
  exact contDiffOn_inv_c1.congr fun v hv => chart1_ofC_ne hv

private lemma symm_trans_chart10 :
    ContDiffOn ℂ ∞ (chart1.symm ≫ₕ chart0) (chart1.symm ≫ₕ chart0).source := by
  have hsrc : (chart1.symm ≫ₕ chart0).source = {v : ComplexSpace 1 | v 0 ≠ 0} := by
    ext v
    change v ∈ univ ∧ invCP1 (ofC (v 0)) ≠ infty ↔ v 0 ≠ 0
    by_cases hv : v 0 = 0
    · rw [hv, invCP1_zero]; simp
    · rw [invCP1_ofC_ne hv]; exact ⟨fun _ => hv, fun _ => ⟨trivial, ofC_ne_infty _⟩⟩
  rw [hsrc]
  refine contDiffOn_inv_c1.congr fun v hv => ?_
  change chart0 (invCP1 (ofC (v 0))) = _
  rw [invCP1_ofC_ne hv]; rfl

instance : HasGroupoid CP1 (contDiffGroupoid ∞ (complexModel 1)) where
  compatible := by
    rintro e e' (rfl | rfl) (rfl | rfl)
    · exact mem_groupoid_of_pregroupoid.mpr
        ⟨fun x hx => (contDiffOn_id.congr fun v _ => chart0.right_inv trivial) x hx,
          fun x hx => (contDiffOn_id.congr fun v _ => chart0.right_inv trivial) x hx⟩
    · exact mem_groupoid_of_pregroupoid.mpr
        ⟨by simpa [contDiffPregroupoid] using symm_trans_chart01, by simpa [contDiffPregroupoid] using symm_trans_chart10⟩
    · exact mem_groupoid_of_pregroupoid.mpr
        ⟨by simpa [contDiffPregroupoid] using symm_trans_chart10, by simpa [contDiffPregroupoid] using symm_trans_chart01⟩
    · exact mem_groupoid_of_pregroupoid.mpr
        ⟨fun x hx => (contDiffOn_id.congr fun v _ => chart1.right_inv trivial) x hx,
          fun x hx => (contDiffOn_id.congr fun v _ => chart1.right_inv trivial) x hx⟩

instance : IsManifold (complexModel 1) ∞ CP1 := ⟨⟩

lemma smooth_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by intro h; simp at h

/-! ### Exact `mfderiv` formulas for `chart0`, `chart1`, and their inverses -/

lemma chartAt_of_ne_infty {p : CP1} (hp : p ≠ infty) :
    chartAt (ComplexSpace 1) p = chart0 := by
  let _ := Classical.decEq CP1
  change (if p = infty then chart1 else chart0) = chart0
  exact if_neg hp

lemma chartAt_infty : chartAt (ComplexSpace 1) infty = chart1 := by
  let _ := Classical.decEq CP1
  change (if infty = infty then chart1 else chart0) = chart1
  exact if_pos rfl

private lemma mdifferentiableOn_chart0 :
    MDifferentiableOn (complexModel 1) (complexModel 1) chart0 chart0.source :=
  (chartAt_of_ne_infty (ofC_ne_infty 0) ▸ contMDiffOn_chart (x := ofC 0)).mdifferentiableOn smooth_ne_zero

private lemma mdifferentiableOn_chart1 :
    MDifferentiableOn (complexModel 1) (complexModel 1) chart1 chart1.source :=
  (chartAt_infty ▸ contMDiffOn_chart (x := infty)).mdifferentiableOn smooth_ne_zero

lemma contMDiffOn_chart0 :
    ContMDiffOn (complexModel 1) (complexModel 1) ∞ chart0 chart0.source :=
  chartAt_of_ne_infty (ofC_ne_infty 0) ▸ contMDiffOn_chart (x := ofC 0)

lemma contMDiffOn_chart1 :
    ContMDiffOn (complexModel 1) (complexModel 1) ∞ chart1 chart1.source :=
  chartAt_infty ▸ contMDiffOn_chart (x := infty)

lemma contMDiff_chart0_symm :
    ContMDiff (complexModel 1) (complexModel 1) ∞ chart0.symm :=
  contMDiffOn_univ.mp
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := complexModel 1) (ofC 0) |> fun h =>
        chartAt_of_ne_infty (ofC_ne_infty 0) ▸ h))

lemma contMDiff_chart1_symm :
    ContMDiff (complexModel 1) (complexModel 1) ∞ chart1.symm :=
  contMDiffOn_univ.mp
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := complexModel 1) infty |> fun h =>
        chartAt_infty ▸ h))

private lemma hasFDerivAt_inv_c1 {v : ComplexSpace 1} (hv : v 0 ≠ 0) :
    HasFDerivAt (fun w : ComplexSpace 1 => (fun _ : Fin 1 => (w 0)⁻¹))
      (-((v 0) ^ 2)⁻¹ • ContinuousLinearMap.id ℂ (ComplexSpace 1)) v := by
  have h1 := (hasDerivAt_inv hv).comp_hasFDerivAt v
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
  have hpi : HasFDerivAt (fun w : ComplexSpace 1 => (fun _ : Fin 1 => (w 0)⁻¹))
      (ContinuousLinearMap.pi fun _ : Fin 1 =>
        -(v 0 ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)
      v := hasFDerivAt_pi.mpr fun _ => by
        simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, neg_div] using h1
  refine hpi.congr_fderiv ?_
  ext u i; rw [Subsingleton.elim i 0]; simp [mul_comm]

private lemma mfderiv_chart0 {p : CP1} (hp : p ≠ infty) :
    mfderiv (complexModel 1) (complexModel 1) chart0 p =
      ContinuousLinearMap.id ℂ (ComplexSpace 1) := by
  have hmd : MDifferentiableAt (complexModel 1) (complexModel 1) chart0 p :=
    mdifferentiableOn_chart0.mdifferentiableAt (chart0.open_source.mem_nhds hp)
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hfeq : writtenInExtChartAt (complexModel 1) (complexModel 1) p chart0 = id := by
    ext v i
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt, chartAt_self_eq,
      chartAt_of_ne_infty hp, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
    exact congrFun (chart0.right_inv trivial) i
  rw [hfeq, fderiv_id]

private lemma mfderiv_chart1_infty :
    mfderiv (complexModel 1) (complexModel 1) chart1 infty =
      ContinuousLinearMap.id ℂ (ComplexSpace 1) := by
  have hin : infty ∈ chart1.source := by rw [chart1_source]; exact (ofC_ne_infty 0).symm
  have hmd : MDifferentiableAt (complexModel 1) (complexModel 1) chart1 infty :=
    mdifferentiableOn_chart1.mdifferentiableAt (chart1.open_source.mem_nhds hin)
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hfeq : writtenInExtChartAt (complexModel 1) (complexModel 1) infty chart1 = id := by
    ext v i
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt, chartAt_self_eq,
      chartAt_infty, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
    exact congrFun (chart1.right_inv trivial) i
  rw [hfeq, fderiv_id]

private lemma mfderiv_chart1_ofC {z : ℂ} (hz : z ≠ 0) :
    mfderiv (complexModel 1) (complexModel 1) chart1 (ofC z) =
      -(z ^ 2)⁻¹ • ContinuousLinearMap.id ℂ (ComplexSpace 1) := by
  have hin : ofC z ∈ chart1.source := by
    rw [chart1_source]; exact fun h => hz (ofC_injective h)
  have hmd : MDifferentiableAt (complexModel 1) (complexModel 1) chart1 (ofC z) :=
    mdifferentiableOn_chart1.mdifferentiableAt (chart1.open_source.mem_nhds hin)
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hex : extChartAt (complexModel 1) (ofC z) (ofC z) = (fun _ : Fin 1 => z) := by
    simp [extChartAt, chartAt_of_ne_infty (ofC_ne_infty z), chart0_ofC]
  have hev : writtenInExtChartAt (complexModel 1) (complexModel 1) (ofC z) chart1 =ᶠ[𝓝 (fun _ => z)]
      (fun w : ComplexSpace 1 => fun _ : Fin 1 => (w 0)⁻¹) := by
    have hopen : IsOpen {w : ComplexSpace 1 | w 0 ≠ 0} :=
      isOpen_ne.preimage (continuous_apply (0 : Fin 1))
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply,
      chartAt_of_ne_infty (ofC_ne_infty z), OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, chart0_symm, chart1_ofC_ne hw]
  rw [hex, hev.fderiv_eq]
  exact (hasFDerivAt_inv_c1 (v := fun _ => z) hz).fderiv

private lemma mfderiv_chart0_symm (v : ComplexSpace 1) :
    mfderiv (complexModel 1) (complexModel 1) chart0.symm v =
      ContinuousLinearMap.id ℂ (ComplexSpace 1) := by
  have hmd := (contMDiff_chart0_symm.mdifferentiable smooth_ne_zero) v
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hfeq : writtenInExtChartAt (complexModel 1) (complexModel 1) v chart0.symm = id := by
    ext w
    have hcs : chart0.symm v = ofC (v 0) := rfl
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt, hcs, chartAt_self_eq,
      OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
      chartAt_of_ne_infty (ofC_ne_infty (v 0)), OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq]
    exact congrFun (chart0.right_inv trivial) _
  rw [hfeq, fderiv_id]

private lemma mfderiv_chart1_symm_zero :
    mfderiv (complexModel 1) (complexModel 1) chart1.symm 0 =
      ContinuousLinearMap.id ℂ (ComplexSpace 1) := by
  have hmd := (contMDiff_chart1_symm.mdifferentiable smooth_ne_zero) 0
  have hs0 : chart1.symm 0 = infty := invCP1_zero
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hfeq : writtenInExtChartAt (complexModel 1) (complexModel 1) 0 chart1.symm = id := by
    ext w
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt, hs0, chartAt_infty,
      chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq]
    exact congrFun (chart1.right_inv trivial) _
  rw [hfeq, fderiv_id]

private lemma mfderiv_chart1_symm_ne {v : ComplexSpace 1} (hv : v 0 ≠ 0) :
    mfderiv (complexModel 1) (complexModel 1) chart1.symm v =
      -((v 0) ^ 2)⁻¹ • ContinuousLinearMap.id ℂ (ComplexSpace 1) := by
  have hmd := (contMDiff_chart1_symm.mdifferentiable smooth_ne_zero) v
  have hsv : chart1.symm v = ofC (v 0)⁻¹ := invCP1_ofC_ne hv
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hev : writtenInExtChartAt (complexModel 1) (complexModel 1) v chart1.symm =ᶠ[𝓝 v]
      (fun w : ComplexSpace 1 => fun _ : Fin 1 => (w 0)⁻¹) := by
    have hopen : IsOpen {w : ComplexSpace 1 | w 0 ≠ 0} :=
      isOpen_ne.preimage (continuous_apply (0 : Fin 1))
    filter_upwards [hopen.mem_nhds hv] with w hw
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt, hsv, chartAt_self_eq,
      OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
      chartAt_of_ne_infty (ofC_ne_infty _), OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, chart1_symm, invCP1_ofC_ne hw, chart0_ofC]
  change fderiv ℂ (writtenInExtChartAt (complexModel 1) (complexModel 1) v chart1.symm) v = _
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_inv_c1 hv).fderiv

lemma mfderiv_chart0_apply {p : CP1} (hp : p ≠ infty) (u : ComplexSpace 1) :
    mfderiv (complexModel 1) (complexModel 1) chart0 p u = u := by
  exact congrFun (congrArg DFunLike.coe (mfderiv_chart0 hp)) u

lemma mfderiv_chart1_infty_apply (u : ComplexSpace 1) :
    mfderiv (complexModel 1) (complexModel 1) chart1 infty u = u :=
  congrFun (congrArg DFunLike.coe mfderiv_chart1_infty) u

lemma mfderiv_chart1_ofC_apply {z : ℂ} (hz : z ≠ 0) (u : ComplexSpace 1) :
    mfderiv (complexModel 1) (complexModel 1) chart1 (ofC z) u =
      fun _ => -(z ^ 2)⁻¹ * u 0 := by
  have := congrFun (congrArg DFunLike.coe (mfderiv_chart1_ofC hz)) u
  funext i; rw [Subsingleton.elim i 0]; exact congrFun this 0

lemma mfderiv_chart0_symm_apply (v u : ComplexSpace 1) :
    mfderiv (complexModel 1) (complexModel 1) chart0.symm v u = u :=
  congrFun (congrArg DFunLike.coe (mfderiv_chart0_symm v)) u

lemma mfderiv_chart1_symm_zero_apply (u : ComplexSpace 1) :
    mfderiv (complexModel 1) (complexModel 1) chart1.symm 0 u = u :=
  congrFun (congrArg DFunLike.coe mfderiv_chart1_symm_zero) u

lemma mfderiv_chart1_symm_ne_apply {v : ComplexSpace 1} (hv : v 0 ≠ 0)
    (u : ComplexSpace 1) :
    mfderiv (complexModel 1) (complexModel 1) chart1.symm v u =
      fun _ => -((v 0) ^ 2)⁻¹ * u 0 := by
  have := congrFun (congrArg DFunLike.coe (mfderiv_chart1_symm_ne hv)) u
  funext i; rw [Subsingleton.elim i 0]; exact congrFun this 0

/-- `CP1` is a smooth complex projective curve (embedded via `id : ℂℙ¹ ↪ ℂℙ¹`). -/
lemma isProjectiveCurve_cp1 : IsProjectiveCurve CP1 := by
  let _ := Classical.decEq CP1
  let h0 : ComplexSpace 1 → Fin 2 → ℂ := fun v => ![1, v 0]
  let h1 : ComplexSpace 1 → Fin 2 → ℂ := fun v => ![v 0, 1]
  let g0 : CP1 → Fin 2 → ℂ := h0 ∘ chart0
  let g1 : CP1 → Fin 2 → ℂ := h1 ∘ chart1
  have hg0_ne : ∀ p : CP1, g0 p ≠ 0 := fun p h => one_ne_zero (congrFun h 0)
  have hg1_ne : ∀ p : CP1, g1 p ≠ 0 := fun p h => one_ne_zero (congrFun h 1)
  let ι : CP1 → Projectivization ℂ (Fin 2 → ℂ) := fun p =>
    if p = infty then Projectivization.mk ℂ (g1 p) (hg1_ne p)
    else Projectivization.mk ℂ (g0 p) (hg0_ne p)
  have hι_g1 : ∀ y ∈ chart1.source, ι y = Projectivization.mk ℂ (g1 y) (hg1_ne y) := by
    intro y hy
    by_cases hinf : y = infty
    · exact if_pos hinf
    · simp only [ι, if_neg hinf, Projectivization.mk_eq_mk_iff]
      rcases cp1_cases y with rfl | ⟨z, rfl⟩
      · exact (hinf rfl).elim
      · have hz : z ≠ 0 := fun hz0 => by rw [chart1_source] at hy; exact hy (hz0 ▸ rfl)
        refine ⟨Units.mk0 z hz, ?_⟩
        ext i; fin_cases i <;> simp [g0, g1, h0, h1, chart0_ofC, chart1_ofC_ne hz, hz]
  refine ⟨1, ι, Nat.one_pos, ?_, ?_⟩
  · intro p q hpq
    by_cases hp : p = infty <;> by_cases hq : q = infty
    · rw [hp, hq]
    · simp only [ι, if_pos hp, if_neg hq, Projectivization.mk_eq_mk_iff] at hpq
      rcases hpq with ⟨_, hu⟩
      have h00 := congrFun hu 0
      simp only [g1, g0, h1, h0, Function.comp_apply, hp, chart1_infty, Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h00
      exact (Units.ne_zero _ h00).elim
    · simp only [ι, if_neg hp, if_pos hq, Projectivization.mk_eq_mk_iff] at hpq
      rcases hpq with ⟨_, hu⟩
      have h00 := congrFun hu 0
      simp only [g1, g0, h1, h0, Function.comp_apply, hq, chart1_infty, Units.smul_def, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero] at h00
      exact (one_ne_zero h00.symm).elim
    · rcases cp1_cases p with rfl | ⟨z, rfl⟩; · exact (hp rfl).elim
      rcases cp1_cases q with rfl | ⟨w, rfl⟩; · exact (hq rfl).elim
      simp only [ι, if_neg hp, if_neg hq, Projectivization.mk_eq_mk_iff] at hpq
      rcases hpq with ⟨u, hu⟩
      have hu0 : (u : ℂ) = 1 := by simpa [g0, h0, Units.smul_def] using congrFun hu 0
      have hu1 : (u : ℂ) * w = z := by simpa [g0, h0, chart0_ofC, Units.smul_def] using congrFun hu 1
      rw [hu0, one_mul] at hu1; rw [hu1]
  · intro b
    by_cases hb : b = infty
    · refine ⟨chart1.source, g1, chart1.open_source, ?_, ?_, ?_⟩
      · rw [hb, chart1_source]; exact (ofC_ne_infty 0).symm
      · refine contMDiffOn_pi_space.mpr fun i => ?_; fin_cases i
        · exact (contDiff_apply ℂ ℂ (0 : Fin 1)).contMDiff.comp_contMDiffOn contMDiffOn_chart1
        · exact contMDiffOn_const
      · intro y hy
        refine ⟨hg1_ne y, hι_g1 y hy, ?_⟩
        have hh1 : HasFDerivAt h1
            (ContinuousLinearMap.pi fun i : Fin 2 =>
              if i = 0 then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0 else 0) (chart1 y) := by
          rw [hasFDerivAt_pi]; intro i; fin_cases i
          · exact hasFDerivAt_apply (0 : Fin 1) _
          · simpa using hasFDerivAt_const (1 : ℂ) (chart1 y)
        have hc1 := mdifferentiableOn_chart1.mdifferentiableAt (chart1.open_source.mem_nhds hy)
        have hd : mfderiv (complexModel 1) 𝓘(ℂ, Fin 2 → ℂ) g1 y (fun _ => 1) =
            ![mfderiv (complexModel 1) (complexModel 1) chart1 y (fun _ => 1) 0, 0] := by
          have hcomp := (hh1.hasMFDerivAt.comp y hc1.hasMFDerivAt).mfderiv
          rw [hcomp]; funext i; fin_cases i <;> rfl
        have hne : mfderiv (complexModel 1) (complexModel 1) chart1 y (fun _ => 1) 0 ≠ 0 := by
          rcases cp1_cases y with rfl | ⟨z, rfl⟩
          · rw [mfderiv_chart1_infty_apply]; exact one_ne_zero
          · have hz : z ≠ 0 := fun hz0 => by rw [chart1_source] at hy; exact hy (hz0 ▸ rfl)
            rw [mfderiv_chart1_ofC_apply hz]; simp [hz]
        rw [hd, Fintype.linearIndependent_iff]
        intro c hc i
        have hc1_eq : c 0 = 0 := by simpa [Fin.sum_univ_two, g1, h1] using congrFun hc 1
        have hc2_eq : c 1 = 0 := by
          have := congrFun hc 0
          simp [Fin.sum_univ_two, g1, h1, hc1_eq] at this; exact this.resolve_right hne

        fin_cases i <;> [exact hc1_eq; exact hc2_eq]
    · refine ⟨chart0.source, g0, chart0.open_source, hb, ?_, ?_⟩
      · refine contMDiffOn_pi_space.mpr fun i => ?_; fin_cases i
        · exact contMDiffOn_const
        · exact (contDiff_apply ℂ ℂ (0 : Fin 1)).contMDiff.comp_contMDiffOn contMDiffOn_chart0
      · intro y hy
        refine ⟨hg0_ne y, by dsimp only [ι]; exact if_neg hy, ?_⟩
        let L0 : ComplexSpace 1 →L[ℂ] Fin 2 → ℂ := ContinuousLinearMap.pi fun i : Fin 2 =>
          if i = 1 then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0 else 0
        have hh0 : HasFDerivAt h0 L0 (chart0 y) := hasFDerivAt_pi.mpr fun i => by
          fin_cases i
          · exact hasFDerivAt_const (1 : ℂ) (chart0 y)
          · exact hasFDerivAt_apply (0 : Fin 1) _
        have hc0 := mdifferentiableOn_chart0.mdifferentiableAt (chart0.open_source.mem_nhds hy)
        have hd : mfderiv (complexModel 1) 𝓘(ℂ, Fin 2 → ℂ) g0 y (fun _ => 1) = ![0, 1] := by
          have hcomp := (hh0.hasMFDerivAt.comp y hc0.hasMFDerivAt).mfderiv
          have h11 := mfderiv_chart0_apply hy (fun _ => 1)
          rw [hcomp]; funext i; fin_cases i
          · rfl
          · exact congrFun h11 0
        rw [hd, Fintype.linearIndependent_iff]
        intro c hc i
        have hc0_eq : c 0 = 0 := by simpa [Fin.sum_univ_two, g0, h0] using congrFun hc 0
        have hc1_eq : c 1 = 0 := by simpa [Fin.sum_univ_two, g0, h0, hc0_eq] using congrFun hc 1
        fin_cases i <;> [exact hc0_eq; exact hc1_eq]

/-! ### Product complex surface `CP1Prod = ℂℙ¹ × ℂℙ¹` and fibration `π = fst` -/

abbrev CP1Prod : Type := CP1 × CP1

noncomputable def cp1Chart : Fin 2 → OpenPartialHomeomorph CP1 (ComplexSpace 1)
  | 0 => chart0
  | 1 => chart1

lemma cp1Chart_target (a : Fin 2) : (cp1Chart a).target = univ := by
  fin_cases a <;> rfl

noncomputable def pairChart (a b : Fin 2) : OpenPartialHomeomorph CP1Prod (ComplexSpace 2) where
  toFun x := ![cp1Chart a x.1 0, cp1Chart b x.2 0]
  invFun v := ((cp1Chart a).symm (fun _ => v 0), (cp1Chart b).symm (fun _ => v 1))
  source := (cp1Chart a).source ×ˢ (cp1Chart b).source
  target := univ
  map_source' _ _ := trivial
  map_target' v _ := ⟨(cp1Chart a).map_target (by simp [cp1Chart_target]),
    (cp1Chart b).map_target (by simp [cp1Chart_target])⟩
  left_inv' x hx := by
    have ha' : (fun _ : Fin 1 => cp1Chart a x.1 0) = cp1Chart a x.1 :=
      funext fun i => by rw [Subsingleton.elim i 0]
    have hb' : (fun _ : Fin 1 => cp1Chart b x.2 0) = cp1Chart b x.2 :=
      funext fun i => by rw [Subsingleton.elim i 0]
    exact Prod.ext (ha' ▸ (cp1Chart a).left_inv hx.1) (hb' ▸ (cp1Chart b).left_inv hx.2)
  right_inv' v _ := by
    ext i; fin_cases i
    · exact congrFun ((cp1Chart a).right_inv (by simp [cp1Chart_target])) 0
    · exact congrFun ((cp1Chart b).right_inv (by simp [cp1Chart_target])) 0
  open_source := (cp1Chart a).open_source.prod (cp1Chart b).open_source
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine continuousOn_pi.mpr fun i => ?_
    fin_cases i
    · exact (continuous_pi_iff.mp continuous_id (0 : Fin 1)).comp_continuousOn
        ((cp1Chart a).continuousOn.comp continuous_fst.continuousOn (fun _ hx => hx.1))
    · exact (continuous_pi_iff.mp continuous_id (0 : Fin 1)).comp_continuousOn
        ((cp1Chart b).continuousOn.comp continuous_snd.continuousOn (fun _ hx => hx.2))
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact (cp1Chart a).continuousOn_symm.comp
        (continuous_pi fun _ => continuous_apply (0 : Fin 2)).continuousOn
        (fun _ _ => by rw [cp1Chart_target]; trivial)
    · exact (cp1Chart b).continuousOn_symm.comp
        (continuous_pi fun _ => continuous_apply (1 : Fin 2)).continuousOn
        (fun _ _ => by rw [cp1Chart_target]; trivial)

noncomputable def idxCP1 (p : CP1) : Fin 2 :=
  let _ := Classical.decEq CP1
  if p = infty then 1 else 0

lemma chartAt_eq_cp1Chart (p : CP1) :
    chartAt (ComplexSpace 1) p = cp1Chart (idxCP1 p) := by
  let _ := Classical.decEq CP1
  by_cases hp : p = infty
  · simp [idxCP1, hp, cp1Chart, chartAt_infty]
  · simp [idxCP1, hp, cp1Chart, chartAt_of_ne_infty hp]

lemma mem_cp1Chart_idx (p : CP1) : p ∈ (cp1Chart (idxCP1 p)).source := by
  rw [← chartAt_eq_cp1Chart]; exact mem_chart_source (ComplexSpace 1) p

noncomputable instance : ChartedSpace (ComplexSpace 2) CP1Prod where
  atlas := { e | ∃ a b : Fin 2, e = pairChart a b }
  chartAt x := pairChart (idxCP1 x.1) (idxCP1 x.2)
  mem_chart_source x := ⟨mem_cp1Chart_idx x.1, mem_cp1Chart_idx x.2⟩
  chart_mem_atlas x := ⟨idxCP1 x.1, idxCP1 x.2, rfl⟩

private lemma contDiffOn_cp1_trans (a a' : Fin 2) :
    ContDiffOn ℂ ∞ ((cp1Chart a).symm ≫ₕ cp1Chart a')
      ((cp1Chart a).symm ≫ₕ cp1Chart a').source := by
  fin_cases a <;> fin_cases a'
  · exact contDiffOn_id.congr fun v hv => chart0.right_inv hv.1
  · exact symm_trans_chart01
  · exact symm_trans_chart10
  · exact contDiffOn_id.congr fun v hv => chart1.right_inv hv.1

private lemma contDiffOn_pair_trans (a b a' b' : Fin 2) :
    ContDiffOn ℂ ∞ ((pairChart a b).symm ≫ₕ pairChart a' b')
      ((pairChart a b).symm ≫ₕ pairChart a' b').source := by
  refine contDiffOn_pi.mpr fun i => ?_
  fin_cases i
  · have hsub : MapsTo (fun v : ComplexSpace 2 => (fun _ : Fin 1 => v 0))
        ((pairChart a b).symm ≫ₕ pairChart a' b').source
        ((cp1Chart a).symm ≫ₕ cp1Chart a').source := fun v hv =>
      ⟨by simp [cp1Chart_target], hv.2.1⟩
    exact (contDiff_apply ℂ ℂ (0 : Fin 1)).comp_contDiffOn
      ((contDiffOn_cp1_trans a a').comp (contDiff_pi.mpr fun (_ : Fin 1) => contDiff_apply ℂ ℂ (0 : Fin 2)).contDiffOn
        hsub)
  · have hsub : MapsTo (fun v : ComplexSpace 2 => (fun _ : Fin 1 => v 1))
        ((pairChart a b).symm ≫ₕ pairChart a' b').source
        ((cp1Chart b).symm ≫ₕ cp1Chart b').source := fun v hv =>
      ⟨by simp [cp1Chart_target], hv.2.2⟩
    exact (contDiff_apply ℂ ℂ (0 : Fin 1)).comp_contDiffOn
      ((contDiffOn_cp1_trans b b').comp (contDiff_pi.mpr fun (_ : Fin 1) => contDiff_apply ℂ ℂ (1 : Fin 2)).contDiffOn
        hsub)

instance : HasGroupoid CP1Prod (contDiffGroupoid ∞ (complexModel 2)) where
  compatible := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact mem_groupoid_of_pregroupoid.mpr
      ⟨by simpa [contDiffPregroupoid] using contDiffOn_pair_trans a b a' b',
        by simpa [contDiffPregroupoid] using contDiffOn_pair_trans a' b' a b⟩

instance : IsManifold (complexModel 2) ∞ CP1Prod := ⟨⟩

lemma contMDiff_fst :
    ContMDiff (complexModel 2) (complexModel 1) ∞ (Prod.fst : CP1Prod → CP1) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_fst.continuousAt, ?_⟩
  have heq : (extChartAt (complexModel 1) x.1 ∘ Prod.fst ∘ (extChartAt (complexModel 2) x).symm) =
      fun v : ComplexSpace 2 => (fun _ : Fin 1 => v 0) := by
    ext v i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, chartAt_eq_cp1Chart]
    exact congrFun ((cp1Chart (idxCP1 x.1)).right_inv (by simp [cp1Chart_target])) 0
  rw [heq]
  exact (contDiff_pi.mpr fun (_ : Fin 1) => contDiff_apply ℂ ℂ (0 : Fin 2)).contDiffAt.contDiffWithinAt

lemma contMDiff_snd :
    ContMDiff (complexModel 2) (complexModel 1) ∞ (Prod.snd : CP1Prod → CP1) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_snd.continuousAt, ?_⟩
  have heq : (extChartAt (complexModel 1) x.2 ∘ Prod.snd ∘ (extChartAt (complexModel 2) x).symm) =
      fun v : ComplexSpace 2 => (fun _ : Fin 1 => v 1) := by
    ext v i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, chartAt_eq_cp1Chart]
    exact congrFun ((cp1Chart (idxCP1 x.2)).right_inv (by simp [cp1Chart_target])) 0
  rw [heq]
  exact (contDiff_pi.mpr fun (_ : Fin 1) => contDiff_apply ℂ ℂ (1 : Fin 2)).contDiffAt.contDiffWithinAt

lemma contMDiff_fiberIncl (b : CP1) :
    ContMDiff (complexModel 1) (complexModel 2) ∞ (fun q : CP1 => (b, q)) := by
  intro q
  rw [contMDiffAt_iff]
  refine ⟨(Continuous.prodMk_right b).continuousAt, ?_⟩
  have heq : (extChartAt (complexModel 2) (b, q) ∘ (fun y => (b, y)) ∘
      (extChartAt (complexModel 1) q).symm) =
      fun v : ComplexSpace 1 => ![cp1Chart (idxCP1 b) b 0, v 0] := by
    ext v i; fin_cases i
    · rfl
    · simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id_eq, chartAt_eq_cp1Chart]
      exact congrFun ((cp1Chart (idxCP1 q)).right_inv (by simp [cp1Chart_target])) 0
  rw [heq]
  refine (contDiff_pi.mpr fun i => ?_).contDiffAt.contDiffWithinAt
  fin_cases i
  · exact contDiff_const
  · exact contDiff_apply ℂ ℂ (0 : Fin 1)

lemma mfderiv_fst (x : CP1Prod) (u : TangentSpace (complexModel 2) x) :
    mfderiv (complexModel 2) (complexModel 1) Prod.fst x u = fun _ => u 0 := by
  have hmd := (contMDiff_fst.mdifferentiable smooth_ne_zero) x
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hfeq : writtenInExtChartAt (complexModel 2) (complexModel 1) x Prod.fst =
      fun v : ComplexSpace 2 => (fun _ : Fin 1 => v 0) := by
    ext v i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, chartAt_eq_cp1Chart]
    exact congrFun ((cp1Chart (idxCP1 x.1)).right_inv (by simp [cp1Chart_target])) 0
  rw [hfeq]
  have hd : HasFDerivAt (fun v : ComplexSpace 2 => (fun _ : Fin 1 => v 0))
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)
      (extChartAt (complexModel 2) x x) :=
    hasFDerivAt_pi.mpr fun (_ : Fin 1) => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt
  rw [hd.fderiv]; rfl

lemma mfderiv_fiberIncl (b q : CP1) (u : TangentSpace (complexModel 1) q) :
    mfderiv (complexModel 1) (complexModel 2) (fun y : CP1 => (b, y)) q u = ![0, u 0] := by
  have hmd := ((contMDiff_fiberIncl b).mdifferentiable smooth_ne_zero) q
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hfeq : writtenInExtChartAt (complexModel 1) (complexModel 2) q (fun y : CP1 => (b, y)) =
      fun v : ComplexSpace 1 => ![cp1Chart (idxCP1 b) b 0, v 0] := by
    ext v i; fin_cases i
    · rfl
    · simp only [writtenInExtChartAt, Function.comp_apply, extChartAt,
        OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, chartAt_eq_cp1Chart]
      exact congrFun ((cp1Chart (idxCP1 q)).right_inv (by simp [cp1Chart_target])) 0
  rw [hfeq]
  have hd : HasFDerivAt (fun v : ComplexSpace 1 => ![cp1Chart (idxCP1 b) b 0, v 0])
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if i = 1 then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0 else 0)
      (extChartAt (complexModel 1) q q) := hasFDerivAt_pi.mpr fun i => by
    fin_cases i
    · exact hasFDerivAt_const (cp1Chart (idxCP1 b) b 0) _
    · exact hasFDerivAt_apply (0 : Fin 1) _
  rw [hd.fderiv]; funext i; fin_cases i <;> rfl

lemma mfderiv_pairChart_symm (a b : Fin 2) (v : ComplexSpace 2) (u : ComplexSpace 2) :
    mfderiv (complexModel 2) (complexModel 2) (pairChart a b).symm v u =
      ![mfderiv (complexModel 1) (complexModel 1) (cp1Chart a).symm (fun _ => v 0)
          (fun _ => u 0) 0,
        mfderiv (complexModel 1) (complexModel 1) (cp1Chart b).symm (fun _ => v 1)
          (fun _ => u 1) 0] := by
  have hsymm_a : MDifferentiable (complexModel 1) (complexModel 1) (cp1Chart a).symm := by
    fin_cases a
    · exact contMDiff_chart0_symm.mdifferentiable smooth_ne_zero
    · exact contMDiff_chart1_symm.mdifferentiable smooth_ne_zero
  have hsymm_b : MDifferentiable (complexModel 1) (complexModel 1) (cp1Chart b).symm := by
    fin_cases b
    · exact contMDiff_chart0_symm.mdifferentiable smooth_ne_zero
    · exact contMDiff_chart1_symm.mdifferentiable smooth_ne_zero
  have hp_cmd : ContMDiff (complexModel 2) (complexModel 2) ∞ (pairChart a b).symm := by
    rw [← contMDiffOn_univ]
    have hmem : pairChart a b ∈ StructureGroupoid.maximalAtlas CP1Prod
        (contDiffGroupoid ∞ (complexModel 2)) :=
      StructureGroupoid.subset_maximalAtlas _ (⟨a, b, rfl⟩ : pairChart a b ∈ atlas _ _)
    simpa only [pairChart, mfld_simps] using contMDiffOn_symm_of_mem_maximalAtlas hmem
  have h0 : (mfderiv (complexModel 2) (complexModel 2) (pairChart a b).symm v u) 0 =
      mfderiv (complexModel 1) (complexModel 1) (cp1Chart a).symm (fun _ => v 0)
        (fun _ => u 0) 0 := by
    have hcomp : mfderiv (complexModel 2) (complexModel 1)
        (Prod.fst ∘ (pairChart a b).symm) v u =
        (mfderiv (complexModel 2) (complexModel 1) Prod.fst ((pairChart a b).symm v))
          (mfderiv (complexModel 2) (complexModel 2) (pairChart a b).symm v u) :=
      congrFun (congrArg DFunLike.coe
        (mfderiv_comp v ((contMDiff_fst.mdifferentiable smooth_ne_zero) _)
          ((hp_cmd.mdifferentiable smooth_ne_zero) v))) u
    rw [mfderiv_fst] at hcomp
    let pr0 : ComplexSpace 2 →L[ℂ] ComplexSpace 1 :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
    have hcomp2 : mfderiv (complexModel 2) (complexModel 1)
        ((cp1Chart a).symm ∘ pr0) v u =
        mfderiv (complexModel 1) (complexModel 1) (cp1Chart a).symm (pr0 v) (pr0 u) := by
      have h1 := congrFun (congrArg DFunLike.coe
        (mfderiv_comp v (hsymm_a (pr0 v)) pr0.differentiableAt.mdifferentiableAt)) u
      have h2 : mfderiv (complexModel 2) (complexModel 1) pr0 v = pr0 :=
        pr0.hasFDerivAt.hasMFDerivAt.mfderiv
      exact h1.trans (congrArg (mfderiv (complexModel 1) (complexModel 1) (cp1Chart a).symm (pr0 v))
        (congrFun (congrArg DFunLike.coe h2) u))
    exact (congrFun hcomp 0).symm.trans (congrFun hcomp2 0)
  have h1 : (mfderiv (complexModel 2) (complexModel 2) (pairChart a b).symm v u) 1 =
      mfderiv (complexModel 1) (complexModel 1) (cp1Chart b).symm (fun _ => v 1)
        (fun _ => u 1) 0 := by
    have hmd_snd := (contMDiff_snd.mdifferentiable smooth_ne_zero) ((pairChart a b).symm v)
    have hsnd : ∀ x (w : TangentSpace (complexModel 2) x),
        mfderiv (complexModel 2) (complexModel 1) (Prod.snd : CP1Prod → CP1) x w = fun _ => w 1 := by
      intro x w
      have hmds := (contMDiff_snd.mdifferentiable smooth_ne_zero) x
      simp only [mfderiv, hmds, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      have hfeq : writtenInExtChartAt (complexModel 2) (complexModel 1) x Prod.snd =
          fun z : ComplexSpace 2 => (fun _ : Fin 1 => z 1) := by
        ext z i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simp only [writtenInExtChartAt, Function.comp_apply, extChartAt,
          OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, chartAt_eq_cp1Chart]
        exact congrFun ((cp1Chart (idxCP1 x.2)).right_inv (by simp [cp1Chart_target])) 0
      rw [hfeq]
      have hd : HasFDerivAt (fun z : ComplexSpace 2 => (fun _ : Fin 1 => z 1))
          (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)
          (extChartAt (complexModel 2) x x) :=
        hasFDerivAt_pi.mpr fun (_ : Fin 1) => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
      rw [hd.fderiv]; rfl
    have hcomp : mfderiv (complexModel 2) (complexModel 1)
        (Prod.snd ∘ (pairChart a b).symm) v u =
        fun _ => (mfderiv (complexModel 2) (complexModel 2) (pairChart a b).symm v u) 1 :=
      (congrFun (congrArg DFunLike.coe
        (mfderiv_comp v hmd_snd ((hp_cmd.mdifferentiable smooth_ne_zero) v))) u).trans (hsnd _ _)
    let pr1 : ComplexSpace 2 →L[ℂ] ComplexSpace 1 :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1
    have hcomp2 : mfderiv (complexModel 2) (complexModel 1)
        ((cp1Chart b).symm ∘ pr1) v u =
        mfderiv (complexModel 1) (complexModel 1) (cp1Chart b).symm (pr1 v) (pr1 u) := by
      have h1 := congrFun (congrArg DFunLike.coe
        (mfderiv_comp v (hsymm_b (pr1 v)) pr1.differentiableAt.mdifferentiableAt)) u
      have h2 : mfderiv (complexModel 2) (complexModel 1) pr1 v = pr1 :=
        pr1.hasFDerivAt.hasMFDerivAt.mfderiv
      exact h1.trans (congrArg (mfderiv (complexModel 1) (complexModel 1) (cp1Chart b).symm (pr1 v))
        (congrFun (congrArg DFunLike.coe h2) u))
    exact (congrFun hcomp 0).symm.trans (congrFun hcomp2 0)
  funext i; fin_cases i <;> [exact h0; exact h1]

lemma isHolomorphicFibration_fst :
    IsHolomorphicFibration 2 (Prod.fst : CP1Prod → CP1) := by
  refine ⟨contMDiff_fst, fun b => ⟨(b, ofC 0), rfl⟩, fun b => ?_⟩
  have heq : (Prod.fst : CP1Prod → CP1) ⁻¹' {b} = range (fun q : CP1 => (b, q)) := by
    ext ⟨p, q⟩; simp [eq_comm]
  rw [heq]
  exact isConnected_range (Continuous.prodMk_right b)

/-! ### Part 2: Fubini–Study Kähler metrics and Kähler volume measure -/

noncomputable def fsWeight (z : ℂ) : ℝ := ((1 + ‖z‖ ^ 2) ^ 2)⁻¹

lemma fsWeight_pos (z : ℂ) : 0 < fsWeight z :=
  inv_pos.mpr (sq_pos_of_pos (by positivity))

lemma contDiff_fsWeight : ContDiff ℝ ∞ (fun z : ℂ => fsWeight z) := by
  have hnorm2 : ContDiff ℝ ∞ (fun z : ℂ => 1 + ‖z‖ ^ 2) := by
    have : (fun z : ℂ => 1 + ‖z‖ ^ 2) = fun z : ℂ => 1 + z.re * z.re + z.im * z.im := by
      ext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this]
    exact ((contDiff_const.add (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff)).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  exact (hnorm2.pow 2).inv (fun z => ne_of_gt (sq_pos_of_pos (by positivity)))

lemma fsWeight_inv_eq {z : ℂ} (hz : z ≠ 0) :
    fsWeight z⁻¹ * ‖(z ^ 2)⁻¹‖ ^ 2 = fsWeight z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn2 : ‖z‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hn)
  simp only [fsWeight, norm_inv, norm_pow]
  field_simp
  ring

noncomputable def fsHerm (p : CP1) (u v : TangentSpace (complexModel 1) p) : ℂ :=
  ((fsWeight (cp1Chart (idxCP1 p) p 0) : ℝ) : ℂ) * (u 0 * starRingEnd ℂ (v 0))

lemma cp1Chart_mem_atlas (a : Fin 2) :
    cp1Chart a ∈ atlas (ComplexSpace 1) CP1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma fsHerm_chart_symm (e : OpenPartialHomeomorph CP1 (ComplexSpace 1))
    (he : e ∈ atlas (ComplexSpace 1) CP1) (z : ComplexSpace 1) (u v : ComplexSpace 1) :
    fsHerm (e.symm z)
      (mfderiv (complexModel 1) (complexModel 1) e.symm z u)
      (mfderiv (complexModel 1) (complexModel 1) e.symm z v) =
    ((fsWeight (z 0) : ℝ) : ℂ) * (u 0 * starRingEnd ℂ (v 0)) := by
  rcases he with rfl | rfl
  · rw [mfderiv_chart0_symm_apply, mfderiv_chart0_symm_apply]
    have hidx : idxCP1 (ofC (z 0)) = 0 := if_neg (ofC_ne_infty (z 0))
    change fsHerm (ofC (z 0)) u v = _
    simp only [fsHerm, hidx, cp1Chart, chart0_ofC]
  · by_cases hz : z 0 = 0
    · have h0 : z = 0 := funext fun i => by rw [Subsingleton.elim i 0, hz]; rfl
      subst h0
      rw [mfderiv_chart1_symm_zero_apply, mfderiv_chart1_symm_zero_apply]
      have hs : chart1.symm 0 = infty := by rw [chart1_symm]; exact invCP1_zero
      have hidx : idxCP1 infty = 1 := if_pos rfl
      simp only [fsHerm, hs, hidx, cp1Chart, chart1_infty]
    · rw [mfderiv_chart1_symm_ne_apply hz, mfderiv_chart1_symm_ne_apply hz]
      have hs : chart1.symm z = ofC (z 0)⁻¹ := by rw [chart1_symm]; exact invCP1_ofC_ne hz
      have hidx : idxCP1 (ofC (z 0)⁻¹) = 0 := if_neg (ofC_ne_infty _)
      simp only [fsHerm, hs, hidx, cp1Chart, chart0_ofC]
      have hzz : (z 0 ^ 2)⁻¹ * (starRingEnd ℂ (z 0 ^ 2))⁻¹ =
          ((‖(z 0 ^ 2)⁻¹‖ ^ 2 : ℝ) : ℂ) := by
        rw [← mul_inv, Complex.mul_conj, ← Complex.ofReal_inv, Complex.normSq_eq_norm_sq,
          norm_inv, inv_pow]
      have hmul : (-(z 0 ^ 2)⁻¹ * u 0) * starRingEnd ℂ (-(z 0 ^ 2)⁻¹ * v 0) =
          ((‖(z 0 ^ 2)⁻¹‖ ^ 2 : ℝ) : ℂ) * (u 0 * starRingEnd ℂ (v 0)) := by
        rw [map_mul, map_neg, map_inv₀]
        calc (-(z 0 ^ 2)⁻¹ * u 0) * (-(starRingEnd ℂ (z 0 ^ 2))⁻¹ * starRingEnd ℂ (v 0))
            = ((z 0 ^ 2)⁻¹ * (starRingEnd ℂ (z 0 ^ 2))⁻¹) * (u 0 * starRingEnd ℂ (v 0)) := by ring
          _ = _ := by rw [hzz]
      rw [hmul, ← mul_assoc, ← Complex.ofReal_mul, fsWeight_inv_eq hz]

private lemma alternating3_c1_eq_zero (A : ComplexSpace 1 [⋀^Fin 3]→L[ℝ] ℝ) : A = 0 := by
  ext w
  let b0 : ComplexSpace 1 := fun _ => 1
  let b1 : ComplexSpace 1 := fun _ => Complex.I
  have hdecomp : ∀ u : ComplexSpace 1, u = (u 0).re • b0 + (u 0).im • b1 := by
    intro u; funext i; rw [Subsingleton.elim i 0]
    simp only [b0, b1, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one]
    exact (Complex.re_add_im (u 0)).symm
  -- Expand 3 vectors in 2-element ℝ-basis `{b0, b1}`: every term repeats `b0` or `b1`!
  let f : Fin 3 → ComplexSpace 1 := fun k => (w k 0).re • b0 + (w k 0).im • b1
  have hw : w = f := funext fun k => hdecomp (w k)
  rw [hw]
  have hrep : ∀ (x0 x1 x2 : Fin 2),
      A ![if x0 = 0 then b0 else b1, if x1 = 0 then b0 else b1, if x2 = 0 then b0 else b1] = 0 := by
    intro x0 x1 x2
    by_cases h01 : x0 = x1
    · exact A.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp [h01]) (by intro h; injection h with h'; omega)
    · by_cases h02 : x0 = x2
      · exact A.map_eq_zero_of_eq _ (i := 0) (j := 2) (by simp [h02]) (by intro h; injection h with h'; omega)
      · have h12 : x1 = x2 := by omega
        exact A.map_eq_zero_of_eq _ (i := 1) (j := 2) (by simp [h12]) (by intro h; injection h with h'; omega)
  have hf_eq : f = ![f 0, f 1, f 2] := by ext k; fin_cases k <;> rfl
  rw [hf_eq]
  have step0 : ∀ u1 u2, A ![(w 0 0).re • b0 + (w 0 0).im • b1, u1, u2] =
      (w 0 0).re * A ![b0, u1, u2] + (w 0 0).im * A ![b1, u1, u2] := by
    intro u1 u2
    have h := (A.map_update_add ![0, u1, u2] 0 ((w 0 0).re • b0) ((w 0 0).im • b1)).trans
      (congrArg₂ (· + ·) (A.map_update_smul ![0, u1, u2] 0 (w 0 0).re b0)
        (A.map_update_smul ![0, u1, u2] 0 (w 0 0).im b1))
    have u_eq : ∀ x, Function.update (![0, u1, u2] : Fin 3 → ComplexSpace 1) 0 x = ![x, u1, u2] :=
      fun x => by ext k; fin_cases k <;> rfl
    simpa only [u_eq, smul_eq_mul] using h
  have step1 : ∀ u0 u2, A ![u0, (w 1 0).re • b0 + (w 1 0).im • b1, u2] =
      (w 1 0).re * A ![u0, b0, u2] + (w 1 0).im * A ![u0, b1, u2] := by
    intro u0 u2
    have h := (A.map_update_add ![u0, 0, u2] 1 ((w 1 0).re • b0) ((w 1 0).im • b1)).trans
      (congrArg₂ (· + ·) (A.map_update_smul ![u0, 0, u2] 1 (w 1 0).re b0)
        (A.map_update_smul ![u0, 0, u2] 1 (w 1 0).im b1))
    have u_eq : ∀ x, Function.update (![u0, 0, u2] : Fin 3 → ComplexSpace 1) 1 x = ![u0, x, u2] :=
      fun x => by ext k; fin_cases k <;> rfl
    simpa only [u_eq, smul_eq_mul] using h
  have step2 : ∀ u0 u1, A ![u0, u1, (w 2 0).re • b0 + (w 2 0).im • b1] =
      (w 2 0).re * A ![u0, u1, b0] + (w 2 0).im * A ![u0, u1, b1] := by
    intro u0 u1
    have h := (A.map_update_add ![u0, u1, 0] 2 ((w 2 0).re • b0) ((w 2 0).im • b1)).trans
      (congrArg₂ (· + ·) (A.map_update_smul ![u0, u1, 0] 2 (w 2 0).re b0)
        (A.map_update_smul ![u0, u1, 0] 2 (w 2 0).im b1))
    have u_eq : ∀ x, Function.update (![u0, u1, 0] : Fin 3 → ComplexSpace 1) 2 x = ![u0, u1, x] :=
      fun x => by ext k; fin_cases k <;> rfl
    simpa only [u_eq, smul_eq_mul] using h
  have h000 := hrep 0 0 0; have h001 := hrep 0 0 1
  have h010 := hrep 0 1 0; have h011 := hrep 0 1 1
  have h100 := hrep 1 0 0; have h101 := hrep 1 0 1
  have h110 := hrep 1 1 0; have h111 := hrep 1 1 1
  simp only [↓reduceIte, one_ne_zero] at h000 h001 h010 h011 h100 h101 h110 h111
  dsimp only [f]
  rw [step0, step1, step1, step2, step2, step2, step2,
    h000, h001, h010, h011, h100, h101, h110, h111]
  simp only [mul_zero, add_zero]; rfl

/-- Explicit Fubini–Study `2`-form on `ℂ¹`. -/
noncomputable def fsForm1 (z : ComplexSpace 1) : ComplexSpace 1 [⋀^Fin 2]→L[ℝ] ℝ :=
  { toAlternatingMap :=
      { toFun := fun v => -(fsWeight (z 0) * (v 0 0 * starRingEnd ℂ (v 1 0)).im)
        map_update_add' := fun m i x y => by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Function.update_self, Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0), Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1), Pi.add_apply, map_add, add_mul, mul_add, Complex.add_im] <;> ring
        map_update_smul' := fun m i c x => by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Function.update_self, Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0), Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1), Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, smul_eq_mul] <;> ring
        map_eq_zero_of_eq' := fun v i j hij hne => by
          fin_cases i <;> fin_cases j
          · exact (hne rfl).elim
          · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hij, Complex.mul_conj, Complex.ofReal_im, mul_zero, neg_zero]
          · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hij, Complex.mul_conj, Complex.ofReal_im, mul_zero, neg_zero]
          · exact (hne rfl).elim }
    cont := by
      fun_prop }

private lemma fsForm1_apply (z : ComplexSpace 1) (v : Fin 2 → ComplexSpace 1) :
    fsForm1 z v = -(fsWeight (z 0) * (v 0 0 * starRingEnd ℂ (v 1 0)).im) := rfl

private lemma contDiff_fsForm1 : ContDiff ℝ ∞ fsForm1 := by
  let ω0 : ComplexSpace 1 [⋀^Fin 2]→L[ℝ] ℝ :=
    { toAlternatingMap :=
        { toFun := fun v => -((v 0 0 * starRingEnd ℂ (v 1 0)).im)
          map_update_add' := fun m i x y => by
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Function.update_self, Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0), Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1), Pi.add_apply, map_add, add_mul, mul_add, Complex.add_im] <;> ring
          map_update_smul' := fun m i c x => by
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Function.update_self, Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0), Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1), Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, smul_eq_mul] <;> ring
          map_eq_zero_of_eq' := fun v i j hij hne => by
            fin_cases i <;> fin_cases j
            · exact (hne rfl).elim
            · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hij, Complex.mul_conj, Complex.ofReal_im, neg_zero]
            · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hij, Complex.mul_conj, Complex.ofReal_im, neg_zero]
            · exact (hne rfl).elim }
      cont := by fun_prop }
  have heq : fsForm1 = fun z => fsWeight (z 0) • ω0 := by
    ext z v; change -(fsWeight (z 0) * (v 0 0 * starRingEnd ℂ (v 1 0)).im) = fsWeight (z 0) * -(v 0 0 * starRingEnd ℂ (v 1 0)).im; ring
  rw [heq]
  exact (contDiff_fsWeight.comp (contDiff_apply ℝ ℂ (0 : Fin 1))).smul contDiff_const

/-- The Fubini–Study Kähler metric on `CP1`. -/
noncomputable def gFS : KahlerMetric 1 CP1 where
  herm := fsHerm
  add_left p u₁ u₂ v := by change _ * ((u₁ 0 + u₂ 0) * _) = _; simp only [fsHerm]; ring
  smul_left p c u v := by change _ * ((c * u 0) * _) = _; simp only [fsHerm]; ring
  conj_symm p u v := by simp [fsHerm, Complex.conj_ofReal, mul_comm]
  pos_def p u hu := by
    have hu0 : u 0 ≠ 0 := fun h => hu (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
    simp only [fsHerm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    exact mul_pos (fsWeight_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hu0))
  smooth_chart e he j k := by
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    have hk : k = 0 := Subsingleton.elim k 0; subst hk
    refine ((Complex.ofRealCLM.contDiff.comp
      (contDiff_fsWeight.comp (contDiff_apply ℝ ℂ (0 : Fin 1)))).contDiffOn).congr fun z _ => ?_
    simpa using fsHerm_chart_symm e he z (Pi.single 0 1) (Pi.single 0 1)
  closed_chart e he f _ z _ := alternating3_c1_eq_zero (extDeriv f z)

/-- The product Fubini–Study Kähler metric on `CP1Prod = ℂℙ¹ × ℂℙ¹`. -/
noncomputable def gProd : KahlerMetric 2 CP1Prod where
  herm x u v :=
    fsHerm x.1 (fun _ => u 0) (fun _ => v 0) + fsHerm x.2 (fun _ => u 1) (fun _ => v 1)
  add_left x u₁ u₂ v := by
    have h0 : (u₁ + u₂) 0 = u₁ 0 + u₂ 0 := rfl
    have h1 : (u₁ + u₂) 1 = u₁ 1 + u₂ 1 := rfl
    simp only [fsHerm, h0, h1]; ring
  smul_left x c u v := by
    have h0 : (c • u) 0 = c * u 0 := rfl
    have h1 : (c • u) 1 = c * u 1 := rfl
    simp only [fsHerm, h0, h1]; ring
  conj_symm x u v := by simp only [fsHerm, map_add, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  pos_def x u hu := by
    have h01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hu (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
    have hnn : ∀ (p : CP1) (w : ComplexSpace 1), 0 ≤ (fsHerm p w w).re := fun p w => by
      simp only [fsHerm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
      exact mul_nonneg (le_of_lt (fsWeight_pos _)) (sq_nonneg _)
    rw [Complex.add_re]
    rcases h01 with h0 | h1
    · exact add_pos_of_pos_of_nonneg
        (gFS.pos_def x.1 (fun _ => u 0) (fun h => h0 (congrFun h 0))) (hnn x.2 _)
    · exact add_pos_of_nonneg_of_pos (hnn x.1 _)
        (gFS.pos_def x.2 (fun _ => u 1) (fun h => h1 (congrFun h 0)))
  smooth_chart := by
    rintro _ ⟨a, b, rfl⟩ j k
    have ha := cp1Chart_mem_atlas a
    have hb := cp1Chart_mem_atlas b
    have hzero : ∀ (c : Fin 2) (w : ComplexSpace 1),
        mfderiv (complexModel 1) (complexModel 1) (cp1Chart c).symm w (fun _ => 0) 0 = 0 :=
      fun c w => congrFun (mfderiv (complexModel 1) (complexModel 1) (cp1Chart c).symm w).map_zero 0
    have hfst : ∀ z, ((pairChart a b).symm z).1 = (cp1Chart a).symm (fun _ => z 0) := fun _ => rfl
    have hsnd : ∀ z, ((pairChart a b).symm z).2 = (cp1Chart b).symm (fun _ => z 1) := fun _ => rfl
    have hmf_eta : ∀ (c : Fin 2) (w u : ComplexSpace 1),
        (fun _ : Fin 1 => mfderiv (complexModel 1) (complexModel 1) (cp1Chart c).symm w u 0) =
          mfderiv (complexModel 1) (complexModel 1) (cp1Chart c).symm w u :=
      fun _ _ _ => funext fun i => by rw [Subsingleton.elim i 0]
    have hpi00 : (Pi.single 0 (1 : ℂ) : ComplexSpace 2) 0 = 1 := Pi.single_eq_same _ _
    have hpi01 : (Pi.single 0 (1 : ℂ) : ComplexSpace 2) 1 = 0 := by simp
    have hpi10 : (Pi.single 1 (1 : ℂ) : ComplexSpace 2) 0 = 0 := by simp
    have hpi11 : (Pi.single 1 (1 : ℂ) : ComplexSpace 2) 1 = 1 := Pi.single_eq_same _ _
    fin_cases j <;> fin_cases k
    · refine ((Complex.ofRealCLM.contDiff.comp
        (contDiff_fsWeight.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).contDiffOn).congr fun z _ => ?_
      dsimp only [Fin.zero_eta]
      rw [mfderiv_pairChart_symm, hpi00, hpi01]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; simp only [hmf_eta, hzero]
      rw [hfst z, fsHerm_chart_symm (cp1Chart a) ha (fun _ => z 0) (fun _ => 1) (fun _ => 1)]
      simp [fsHerm]
    · refine (contDiffOn_const (c := (0 : ℂ))).congr fun z _ => ?_
      dsimp only [Fin.zero_eta, Fin.mk_one]
      rw [mfderiv_pairChart_symm a b z (Pi.single 0 1),
        mfderiv_pairChart_symm a b z (Pi.single 1 1), hpi00, hpi01, hpi10, hpi11]
      simp [hzero, fsHerm]
    · refine (contDiffOn_const (c := (0 : ℂ))).congr fun z _ => ?_
      dsimp only [Fin.zero_eta, Fin.mk_one]
      rw [mfderiv_pairChart_symm a b z (Pi.single 1 1),
        mfderiv_pairChart_symm a b z (Pi.single 0 1), hpi00, hpi01, hpi10, hpi11]
      simp [hzero, fsHerm]
    · refine ((Complex.ofRealCLM.contDiff.comp
        (contDiff_fsWeight.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))).contDiffOn).congr fun z _ => ?_
      dsimp only [Fin.mk_one]
      rw [mfderiv_pairChart_symm, hpi10, hpi11]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; simp only [hmf_eta, hzero]
      rw [hsnd z, fsHerm_chart_symm (cp1Chart b) hb (fun _ => z 1) (fun _ => 1) (fun _ => 1)]
      simp [fsHerm]
  closed_chart := by
    rintro _ ⟨a, b, rfl⟩ f hf z _
    have ha := cp1Chart_mem_atlas a
    have hb := cp1Chart_mem_atlas b
    let p0 : ComplexSpace 2 →L[ℝ] ComplexSpace 1 :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0
    let p1 : ComplexSpace 2 →L[ℝ] ComplexSpace 1 :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1
    let f0 : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℝ :=
      fun w => (fsForm1 (p0 w)).compContinuousLinearMap p0
    let f1 : ComplexSpace 2 → ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℝ :=
      fun w => (fsForm1 (p1 w)).compContinuousLinearMap p1
    have hfeq : f = f0 + f1 := by
      ext w v
      have hmf_eta : ∀ (c : Fin 2) (q u : ComplexSpace 1),
          (fun _ : Fin 1 => mfderiv (complexModel 1) (complexModel 1) (cp1Chart c).symm q u 0) =
            mfderiv (complexModel 1) (complexModel 1) (cp1Chart c).symm q u :=
        fun _ _ _ => funext fun i => by rw [Subsingleton.elim i 0]
      rw [hf w trivial v, mfderiv_pairChart_symm, mfderiv_pairChart_symm]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      simp only [hmf_eta]
      have h0 := fsHerm_chart_symm (cp1Chart a) ha (fun _ => w 0) (fun _ => v 0 0) (fun _ => v 1 0)
      have h1 := fsHerm_chart_symm (cp1Chart b) hb (fun _ => w 1) (fun _ => v 0 1) (fun _ => v 1 1)
      have hfst : ((pairChart a b).symm w).1 = (cp1Chart a).symm (fun _ => w 0) := rfl
      have hsnd : ((pairChart a b).symm w).2 = (cp1Chart b).symm (fun _ => w 1) := rfl
      rw [hfst, hsnd, h0, h1]
      change -(((fsWeight (w 0) : ℝ) : ℂ) * _ + ((fsWeight (w 1) : ℝ) : ℂ) * _).im =
        -(fsWeight (w 0) * _) + -(fsWeight (w 1) * _)
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact (neg_add (fsWeight (w 0) * _) (fsWeight (w 1) * _))
    have hd_pull : ∀ (pr : ComplexSpace 2 →L[ℝ] ComplexSpace 1),
        DifferentiableAt ℝ (fun w => (fsForm1 (pr w)).compContinuousLinearMap pr) z := fun pr => by
      let L : (ComplexSpace 1 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (ComplexSpace 2 [⋀^Fin 2]→L[ℝ] ℝ) :=
        ContinuousAlternatingMap.compContinuousLinearMapCLM pr
      exact (L.contDiff.comp (contDiff_fsForm1.comp pr.contDiff)).differentiable smooth_ne_zero z
    have hd0 : DifferentiableAt ℝ f0 z := hd_pull p0
    have hd1 : DifferentiableAt ℝ f1 z := hd_pull p1
    have hext_pull : ∀ (pr : ComplexSpace 2 →L[ℝ] ComplexSpace 1),
        extDeriv (fun w => (fsForm1 (pr w)).compContinuousLinearMap pr) z = 0 := by
      intro pr
      have hpull : extDeriv (fun w => (fsForm1 (pr w)).compContinuousLinearMap
          (fderiv ℝ pr w)) z = (extDeriv fsForm1 (pr z)).compContinuousLinearMap (fderiv ℝ pr z) :=
        extDeriv_pullback (contDiff_fsForm1.differentiable smooth_ne_zero (pr z))
          (pr.contDiff (n := ∞) |>.contDiffAt (x := z)) (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      simp only [pr.fderiv] at hpull
      rw [hpull, alternating3_c1_eq_zero (extDeriv fsForm1 (pr z))]
      ext; rfl
    rw [hfeq, extDeriv_add hd0 hd1, hext_pull p0, hext_pull p1, add_zero]

/-- Fubini–Study Kähler volume measure on `CP1`. -/
noncomputable def muFS : Measure CP1 :=
  (volume.withDensity (fun z : ComplexSpace 1 => ENNReal.ofReal (fsWeight (z 0)))).map chart0.symm

lemma isKahlerVolume_muFS : IsKahlerVolume 1 gFS muFS := by
  have hgram : ∀ e ∈ atlas (ComplexSpace 1) CP1, ∀ z : ComplexSpace 1,
      (chartGram 1 gFS e z).det.re = fsWeight (z 0) := by
    intro e he z
    simp only [chartGram, Matrix.det_fin_one]
    have := fsHerm_chart_symm e he z (Pi.single 0 1) (Pi.single 0 1)
    change (fsHerm _ _ _).re = _
    rw [this]; simp
  have hmeas_symm : Measurable chart0.symm := contMDiff_chart0_symm.continuous.measurable
  have hmeas_w : Measurable (fun z : ComplexSpace 1 => ENNReal.ofReal (fsWeight (z 0))) :=
    ENNReal.measurable_ofReal.comp (contDiff_fsWeight.continuous.comp (continuous_apply 0)).measurable
  rintro e (rfl | rfl) A hA hAsub
  · have hinj : Function.Injective chart0.symm := fun u v h =>
      funext fun i => by rw [Subsingleton.elim i 0]; exact ofC_injective h
    have hpre : chart0.symm ⁻¹' A = chart0 '' A := by
      ext z; constructor
      · intro hz; exact ⟨chart0.symm z, hz, chart0.right_inv trivial⟩
      · rintro ⟨p, hp, rfl⟩; exact mem_preimage.mpr (by rw [chart0.left_inv (hAsub hp)]; exact hp)
    rw [muFS, Measure.map_apply hmeas_symm hA, hpre,
      withDensity_apply _ (hpre ▸ hmeas_symm hA)]
    refine setLIntegral_congr_fun (hpre ▸ hmeas_symm hA) fun z _ => ?_
    rw [hgram chart0 (Or.inl rfl) z]
  · -- Split off `{infty}` (which has measure 0 on both sides) and apply Jacobian of `z ↦ z⁻¹`!
    have hA_split : A = (A \ {infty}) ∪ (A ∩ {infty}) := (sdiff_union_inter A {infty}).symm
    have hA1_meas : MeasurableSet (A \ {infty}) := hA.diff (measurableSet_singleton infty)
    have hA2_meas : MeasurableSet (A ∩ {infty}) := hA.inter (measurableSet_singleton infty)
    have hmu_inf : muFS (A ∩ {infty}) = 0 := by
      refine measure_mono_null inter_subset_right ?_
      rw [muFS, Measure.map_apply hmeas_symm (measurableSet_singleton infty)]
      have hemp : chart0.symm ⁻¹' ({infty} : Set CP1) = ∅ := by
        ext z; simp [chart0_symm, ofC_ne_infty]
      simp [hemp]
    rw [hA_split, measure_union disjoint_sdiff_inter hA2_meas, hmu_inf, add_zero]
    let B : Set (ComplexSpace 1) := chart0 '' (A \ {infty})
    let inv1 : ComplexSpace 1 → ComplexSpace 1 := fun z => fun _ => (z 0)⁻¹
    have hpre0 : chart0.symm ⁻¹' (A \ {infty}) = B := by
      ext z; constructor
      · intro hz; exact ⟨chart0.symm z, hz, chart0.right_inv trivial⟩
      · rintro ⟨p, hp, rfl⟩; exact mem_preimage.mpr (by rw [chart0.left_inv hp.2]; exact hp)
    have hB_meas : MeasurableSet B := hpre0 ▸ hmeas_symm hA1_meas
    have hB_ne0 : ∀ z ∈ B, z 0 ≠ 0 := by
      rintro z ⟨p, hp, rfl⟩ h0
      have hp0 : p = ofC 0 := by
        have := chart0.left_inv hp.2
        have hz0 : chart0 p = 0 := funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl
        rw [hz0] at this; exact this.symm
      have hmem1 := hAsub hp.1
      rw [chart1_source] at hmem1
      exact hmem1 hp0
    have himg1 : chart1 '' (A \ {infty}) = inv1 '' B := by
      ext w; constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨chart0 p, ⟨p, hp, rfl⟩, ?_⟩
        have hz := hB_ne0 (chart0 p) ⟨p, hp, rfl⟩
        have hp_eq : p = ofC (chart0 p 0) := (chart0.left_inv hp.2).symm
        rw [hp_eq, chart1_ofC_ne hz]; rfl
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨p, hp, ?_⟩
        have hz := hB_ne0 (chart0 p) ⟨p, hp, rfl⟩
        have hp_eq : p = ofC (chart0 p 0) := (chart0.left_inv hp.2).symm
        rw [hp_eq, chart1_ofC_ne hz]; rfl
    have himg2_sub : chart1 '' (A ∩ {infty}) ⊆ {0} := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hp.2, chart1_infty]; rfl
    have hvol0 : volume (chart1 '' (A ∩ {infty})) = 0 :=
      measure_mono_null himg2_sub (measure_singleton (0 : ComplexSpace 1))
    have hdisj : Disjoint (chart1 '' (A \ {infty})) (chart1 '' (A ∩ {infty})) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
      exact hp.2 (hq.2 ▸ chart1.injOn (hAsub hp.1) (hAsub hq.1) heq.symm)
    have h1_meas : MeasurableSet (chart1 '' (A \ {infty})) := by
      have : chart1 '' (A \ {infty}) = chart1.symm ⁻¹' (A \ {infty}) := by
        ext w; constructor
        · rintro ⟨p, hp, rfl⟩; exact mem_preimage.mpr (by rw [chart1.left_inv (hAsub hp.1)]; exact hp)
        · intro hw; exact ⟨chart1.symm w, hw, chart1.right_inv trivial⟩
      rw [this]; exact contMDiff_chart1_symm.continuous.measurable hA1_meas
    have h2_meas : MeasurableSet (chart1 '' (A ∩ {infty})) := by
      have : chart1 '' (A ∩ {infty}) = chart1.symm ⁻¹' (A ∩ {infty}) := by
        ext w; constructor
        · rintro ⟨p, hp, rfl⟩; exact mem_preimage.mpr (by rw [chart1.left_inv (hAsub hp.1)]; exact hp)
        · intro hw; exact ⟨chart1.symm w, hw, chart1.right_inv trivial⟩
      rw [this]; exact contMDiff_chart1_symm.continuous.measurable hA2_meas
    rw [image_union, lintegral_union h2_meas hdisj,
      setLIntegral_measure_zero _ _ hvol0, add_zero, himg1]
    -- Apply real Jacobian formula for `inv1 : ComplexSpace 1 → ComplexSpace 1` on `B`!
    let f' : ComplexSpace 1 → ComplexSpace 1 →L[ℝ] ComplexSpace 1 := fun z =>
      (-(z 0 ^ 2)⁻¹ • ContinuousLinearMap.id ℂ (ComplexSpace 1)).restrictScalars ℝ
    have hf' : ∀ z ∈ B, HasFDerivWithinAt inv1 (f' z) B z := fun z hz =>
      ((hasFDerivAt_inv_c1 (hB_ne0 z hz)).restrictScalars ℝ).hasFDerivWithinAt
    have hinjB : InjOn inv1 B := fun u _ v _ huv =>
      funext fun i => by
        rw [Subsingleton.elim i 0]
        exact inv_injective (congrFun huv 0)
    have hdet : ∀ z ∈ B, |(f' z).det| = ‖(z 0 ^ 2)⁻¹‖ ^ 2 := by
      intro z _
      let c : ℂ := -(z 0 ^ 2)⁻¹
      let eC : ComplexSpace 1 ≃ₗ[ℝ] ℂ := LinearEquiv.funUnique (Fin 1) ℝ ℂ
      let mulC : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ c
      have hdet_eq : (f' z).det = LinearMap.det mulC := by
        change LinearMap.det (f' z).toLinearMap = _
        have hconj : (f' z).toLinearMap = eC.symm.toLinearMap ∘ₗ mulC ∘ₗ eC.toLinearMap := by
          refine LinearMap.ext fun u => funext fun i => ?_
          rw [Subsingleton.elim i 0]; rfl
        rw [hconj]; exact LinearMap.det_conj mulC eC.symm
      have hdet_c : LinearMap.det mulC = Complex.normSq c := by
        rw [← LinearMap.det_toMatrix Complex.basisOneI]
        have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI mulC 0 0 = c.re := by
          simp [LinearMap.toMatrix_apply, mulC]
        have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI mulC 0 1 = -c.im := by
          simp [LinearMap.toMatrix_apply, mulC]
        have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI mulC 1 0 = c.im := by
          simp [LinearMap.toMatrix_apply, mulC]
        have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI mulC 1 1 = c.re := by
          simp [LinearMap.toMatrix_apply, mulC]
        rw [Matrix.det_fin_two, h00, h01, h10, h11, Complex.normSq_apply]; ring
      rw [hdet_eq, hdet_c, abs_of_nonneg (Complex.normSq_nonneg c),
        Complex.normSq_eq_norm_sq, norm_neg]
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB_meas hf' hinjB]
    rw [muFS, Measure.map_apply hmeas_symm hA1_meas, hpre0, withDensity_apply _ hB_meas]
    refine setLIntegral_congr_fun hB_meas fun z hz => ?_
    rw [hdet z hz, hgram chart1 (Or.inr rfl) (inv1 z)]
    have hnn : 0 ≤ ‖(z 0 ^ 2)⁻¹‖ ^ 2 := sq_nonneg _
    rw [← ENNReal.ofReal_mul hnn, mul_comm, fsWeight_inv_eq (hB_ne0 z hz)]

/-! ### Part 3: Holomorphic line bundles `𝒪(m)` on `ℂℙ¹` and `𝒪(m₁, m₂)` on `ℂℙ¹ × ℂℙ¹` -/

/-- Transition scalar `g_{ij}(p)` of `𝒪_{ℂℙ¹}(m)` from chart `i` to chart `j`:
a section with coordinates `(f₀, f₁)` satisfies `f₀(z) = z^m f₁(1/z)` on `ℂˣ`. -/
noncomputable def transScalar (m : ℤ) (i j : Fin 2) (p : CP1) : ℂ :=
  if i = j then 1
  else if i = 1 then (chart0 p 0) ^ m
  else (chart0 p 0) ^ (-m)

lemma transScalar_self (m : ℤ) (i : Fin 2) (p : CP1) : transScalar m i i p = 1 :=
  if_pos rfl

lemma transScalar_10 (m : ℤ) (z : ℂ) : transScalar m 1 0 (ofC z) = z ^ m := rfl

lemma transScalar_01 (m : ℤ) (z : ℂ) : transScalar m 0 1 (ofC z) = z ^ (-m) := rfl

lemma mem_inter_charts_iff (p : CP1) :
    p ∈ (cp1Chart 0).source ∩ (cp1Chart 1).source ↔ ∃ z : ℂ, z ≠ 0 ∧ p = ofC z := by
  constructor
  · rintro ⟨h0, h1⟩
    rcases cp1_cases p with rfl | ⟨z, rfl⟩
    · exact (h0 rfl).elim
    · refine ⟨z, fun hz => ?_, rfl⟩
      subst hz
      have : ofC 0 ∈ ({ofC 0} : Set CP1)ᶜ := chart1_source ▸ h1
      exact this rfl
  · rintro ⟨z, hz, rfl⟩
    refine ⟨ofC_ne_infty z, ?_⟩
    change ofC z ∈ chart1.source
    rw [chart1_source]; exact fun h => hz (ofC_injective h)

lemma transScalar_cocycle (m : ℤ) (i j k : Fin 2) (p : CP1)
    (hi : p ∈ (cp1Chart i).source) (hj : p ∈ (cp1Chart j).source)
    (hk : p ∈ (cp1Chart k).source) :
    transScalar m j k p * transScalar m i j p = transScalar m i k p := by
  by_cases hij : i = j
  · subst hij; rw [transScalar_self, mul_one]
  by_cases hjk : j = k
  · subst hjk; rw [transScalar_self, one_mul]
  have hik : i = k := by fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | rfl | exact (hij rfl).elim | exact (hjk rfl).elim
  subst hik; rw [transScalar_self]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · obtain ⟨z, hz, rfl⟩ := (mem_inter_charts_iff p).mp ⟨hi, hj⟩
    dsimp only [Fin.zero_eta, Fin.mk_one]; rw [transScalar_10, transScalar_01, ← zpow_add₀ hz, add_neg_cancel, zpow_zero]
  · obtain ⟨z, hz, rfl⟩ := (mem_inter_charts_iff p).mp ⟨hj, hi⟩
    dsimp only [Fin.zero_eta, Fin.mk_one]; rw [transScalar_01, transScalar_10, ← zpow_add₀ hz, neg_add_cancel, zpow_zero]
  · exact (hij rfl).elim

lemma transScalar_ne_zero (m : ℤ) (i j : Fin 2) (p : CP1)
    (hi : p ∈ (cp1Chart i).source) (hj : p ∈ (cp1Chart j).source) :
    transScalar m i j p ≠ 0 := by
  intro h0
  have := transScalar_cocycle m i j i p hi hj hi
  rw [h0, mul_zero, transScalar_self] at this
  exact one_ne_zero this.symm

lemma transScalar_add (m₁ m₂ : ℤ) (i j : Fin 2) (p : CP1)
    (hi : p ∈ (cp1Chart i).source) (hj : p ∈ (cp1Chart j).source) :
    transScalar (m₁ + m₂) i j p = transScalar m₁ i j p * transScalar m₂ i j p := by
  by_cases hij : i = j
  · subst hij; simp [transScalar_self]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · obtain ⟨z, hz, rfl⟩ := (mem_inter_charts_iff p).mp ⟨hi, hj⟩
    dsimp only [Fin.zero_eta, Fin.mk_one]; rw [transScalar_01, transScalar_01, transScalar_01, neg_add]; exact zpow_add₀ hz (-m₁) (-m₂)
  · obtain ⟨z, hz, rfl⟩ := (mem_inter_charts_iff p).mp ⟨hj, hi⟩
    dsimp only [Fin.zero_eta, Fin.mk_one]; rw [transScalar_10, transScalar_10, transScalar_10]; exact zpow_add₀ hz m₁ m₂
  · exact (hij rfl).elim

lemma contMDiffOn_transScalar (m : ℤ) (i j : Fin 2) :
    ContMDiffOn (complexModel 1) 𝓘(ℂ, ℂ) ∞ (transScalar m i j)
      ((cp1Chart i).source ∩ (cp1Chart j).source) := by
  have hz_cmd : ∀ k : ℤ, ContMDiffOn (complexModel 1) 𝓘(ℂ, ℂ) ∞
      (fun p : CP1 => (chart0 p 0) ^ k) ((cp1Chart 0).source ∩ (cp1Chart 1).source) := by
    intro k p hp
    obtain ⟨z, hz, rfl⟩ := (mem_inter_charts_iff p).mp hp
    have hf : ContMDiffAt (complexModel 1) 𝓘(ℂ, ℂ) ∞ (fun q : CP1 => chart0 q 0) (ofC z) :=
      ((contDiff_apply ℂ ℂ (0 : Fin 1)).contMDiff.comp_contMDiffOn contMDiffOn_chart0).contMDiffAt
        (chart0.open_source.mem_nhds (ofC_ne_infty z))
    have hpow : ContDiffAt ℂ ∞ (fun w : ℂ => w ^ k) z := by
      cases k with
      | ofNat n => exact (contDiff_id.pow n : ContDiff ℂ ∞ fun w : ℂ => w ^ n).contDiffAt
      | negSucc n => exact (contDiff_id.pow (n + 1) : ContDiff ℂ ∞ fun w : ℂ => w ^ (n + 1)).contDiffAt.inv (pow_ne_zero _ hz)
    exact (hpow.contMDiffAt.comp (ofC z) hf).contMDiffWithinAt
  by_cases hij : i = j
  · subst hij
    exact (contMDiffOn_const (c := (1 : ℂ))).congr fun p _ => transScalar_self m i p
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact (hz_cmd (-m)).congr fun p _ => rfl
  · rw [inter_comm]; exact (hz_cmd m).congr fun p _ => rfl
  · exact (hij rfl).elim

/-- `VectorBundleCore` defining `𝒪_{ℂℙ¹}(m)`. -/
noncomputable def lineCore (m : ℤ) : VectorBundleCore ℂ CP1 (ComplexSpace 1) (Fin 2) where
  baseSet i := (cp1Chart i).source
  isOpen_baseSet i := (cp1Chart i).open_source
  indexAt := idxCP1
  mem_baseSet_at := mem_cp1Chart_idx
  coordChange i j p := transScalar m i j p • ContinuousLinearMap.id ℂ (ComplexSpace 1)
  coordChange_self i p _ v := by simp [transScalar_self]
  continuousOn_coordChange i j :=
    ((contMDiffOn_transScalar m i j).continuousOn).smul continuousOn_const
  coordChange_comp i j k p h v := by
    rcases h with ⟨⟨hi, hj⟩, hk⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, transScalar_cocycle m i j k p hi hj hk]

instance instContMDiffLineCore (m : ℤ) :
    (lineCore m).IsContMDiff (complexModel 1) ∞ :=
  ⟨fun i j => (contMDiffOn_transScalar m i j).smul
    (contMDiffOn_const (c := ContinuousLinearMap.id ℂ (ComplexSpace 1)))⟩

/-- The holomorphic line bundle `𝒪_{ℂℙ¹}(m)` on `CP1`. -/
noncomputable def lineCP1 (m : ℤ) : HolVectorBundle 1 CP1 1 where
  Fiber _ := ComplexSpace 1
  topFiber _ := inferInstanceAs (TopologicalSpace (ComplexSpace 1))
  addCommGroup _ := inferInstanceAs (AddCommGroup (ComplexSpace 1))
  module _ := inferInstanceAs (Module ℂ (ComplexSpace 1))
  topTotal := (lineCore m).toTopologicalSpace
  fiberBundle := (lineCore m).fiberBundle
  vectorBundle := (lineCore m).vectorBundle
  holomorphic := (lineCore m).instContMDiffVectorBundle

/-- Coordinate function `f_i(p)` of a section `s` of `lineCP1 m` in chart `i ∈ {0, 1}`. -/
noncomputable def secCoord (m : ℤ) (i : Fin 2) (s : ∀ p : CP1, (lineCP1 m).Fiber p) (p : CP1) :
    ℂ :=
  transScalar m (idxCP1 p) i p * (s p) 0

lemma secCoord_0_ofC (m : ℤ) (s : ∀ p, (lineCP1 m).Fiber p) (z : ℂ) :
    secCoord m 0 s (ofC z) = (s (ofC z)) 0 := by
  have hidx : idxCP1 (ofC z) = 0 := if_neg (ofC_ne_infty z)
  simp [secCoord, hidx, transScalar_self]

lemma secCoord_1_infty (m : ℤ) (s : ∀ p, (lineCP1 m).Fiber p) :
    secCoord m 1 s infty = (s infty) 0 := by
  have hidx : idxCP1 infty = 1 := if_pos rfl
  simp [secCoord, hidx, transScalar_self]

lemma secCoord_0_eq_zpow_mul_1 (m : ℤ) (s : ∀ p, (lineCP1 m).Fiber p) {z : ℂ} (hz : z ≠ 0) :
    secCoord m 0 s (ofC z) = z ^ m * secCoord m 1 s (ofC z) := by
  have h01 : ofC z ∈ (cp1Chart 0).source ∩ (cp1Chart 1).source :=
    (mem_inter_charts_iff _).mpr ⟨z, hz, rfl⟩
  have hidx : idxCP1 (ofC z) = 0 := if_neg (ofC_ne_infty z)
  simp only [secCoord, hidx, transScalar_self, one_mul, transScalar_01]
  rw [← mul_assoc, ← zpow_add₀ hz, add_neg_cancel, zpow_zero, one_mul]

lemma isHolSectionOn_lineCP1_iff (m : ℤ) (U : Set CP1) (hU : IsOpen U)
    (s : ∀ p : CP1, (lineCP1 m).Fiber p) :
    IsHolSectionOn (lineCP1 m) U s ↔
      ∀ i : Fin 2, ContMDiffOn (complexModel 1) 𝓘(ℂ, ℂ) ∞ (secCoord m i s)
        (U ∩ (cp1Chart i).source) := by
  let Z := lineCore m
  let s' : ∀ p : CP1, Z.Fiber p := s
  change ContMDiffOn (complexModel 1) ((complexModel 1).prod 𝓘(ℂ, ComplexSpace 1)) ∞
    (fun q => Bundle.TotalSpace.mk' (ComplexSpace 1) q (s' q)) U ↔ _
  have htriv : ∀ (i : Fin 2) (p : CP1), p ∈ U ∩ (cp1Chart i).source →
      (ContMDiffWithinAt (complexModel 1) ((complexModel 1).prod 𝓘(ℂ, ComplexSpace 1)) ∞
        (fun q => Bundle.TotalSpace.mk' (ComplexSpace 1) q (s' q)) U p ↔
      ContMDiffWithinAt (complexModel 1) 𝓘(ℂ, ℂ) ∞ (secCoord m i s)
        (U ∩ (cp1Chart i).source) p) := by
    intro i p hp
    let e := Z.localTriv i
    have _ : MemTrivializationAtlas e := ⟨i, rfl⟩
    have hp_e : p ∈ e.baseSet := hp.2
    have hiff1 : ContMDiffWithinAt (complexModel 1) ((complexModel 1).prod 𝓘(ℂ, ComplexSpace 1)) ∞
        (fun q => Bundle.TotalSpace.mk' (ComplexSpace 1) q (s' q)) U p ↔
        ContMDiffWithinAt (complexModel 1) 𝓘(ℂ, ComplexSpace 1) ∞
          (fun q => (e (Bundle.TotalSpace.mk' (ComplexSpace 1) q (s' q))).2) U p := by
      constructor
      · intro h
        have hsrc : Bundle.TotalSpace.mk' (ComplexSpace 1) p (s' p) ∈ e.source :=
          e.mem_source.mpr hp_e
        exact _root_.contMDiff_snd.contMDiffAt.comp_contMDiffWithinAt p
          ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hsrc)).comp_contMDiffWithinAt p h)
      · intro h
        have hpair := contMDiffWithinAt_id.prodMk h
        have htgt : (p, (e (Bundle.TotalSpace.mk' (ComplexSpace 1) p (s' p))).2) ∈ e.target := by
          rw [e.target_eq]; exact ⟨hp_e, trivial⟩
        have hcomp := (e.contMDiffOn_symm.contMDiffAt
          (e.open_target.mem_nhds htgt)).comp_contMDiffWithinAt p hpair
        refine hcomp.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (e.open_baseSet.mem_nhds hp_e)] with q hq
          have hqs : Bundle.TotalSpace.mk' (ComplexSpace 1) q (s' q) ∈ e.source :=
            e.mem_source.mpr hq
          dsimp only [Function.comp_def, id_eq]
          have hfeq : (q, (e ⟨q, s' q⟩).2) = e ⟨q, s' q⟩ := Prod.ext (e.coe_fst hqs).symm rfl
          rw [hfeq]; exact (e.left_inv hqs).symm
        · have hps : Bundle.TotalSpace.mk' (ComplexSpace 1) p (s' p) ∈ e.source :=
            e.mem_source.mpr hp_e
          dsimp only [Function.comp_def, id_eq]
          have hfeq : (p, (e ⟨p, s' p⟩).2) = e ⟨p, s' p⟩ := Prod.ext (e.coe_fst hps).symm rfl
          rw [hfeq]; exact (e.left_inv hps).symm
    have hrestrict : ContMDiffWithinAt (complexModel 1) 𝓘(ℂ, ComplexSpace 1) ∞
        (fun q => (e (Bundle.TotalSpace.mk' (ComplexSpace 1) q (s' q))).2) U p ↔
        ContMDiffWithinAt (complexModel 1) 𝓘(ℂ, ComplexSpace 1) ∞
          (fun q => fun _ : Fin 1 => secCoord m i s q) (U ∩ (cp1Chart i).source) p := by
      have hev : (fun q => (e (Bundle.TotalSpace.mk' (ComplexSpace 1) q (s' q))).2) =ᶠ[𝓝 p]
          (fun q => fun _ : Fin 1 => secCoord m i s q) := by
        filter_upwards [(cp1Chart i).open_source.mem_nhds hp.2] with q _
        funext k; rw [Subsingleton.elim k 0]
        have happ : (e ⟨q, s' q⟩).2 = Z.coordChange (Z.indexAt q) i q (s' q) := congrArg Prod.snd (Z.localTriv_apply ⟨q, s' q⟩)
        rw [happ]; rfl
      exact ⟨fun h => ((h.contMDiffAt (hU.mem_nhds hp.1)).congr_of_eventuallyEq
          hev.symm).contMDiffWithinAt,
        fun h => ((h.contMDiffAt ((hU.inter (cp1Chart i).open_source).mem_nhds
          hp)).congr_of_eventuallyEq hev).contMDiffWithinAt⟩
    have hpi : ContMDiffWithinAt (complexModel 1) 𝓘(ℂ, ComplexSpace 1) ∞
        (fun q => fun _ : Fin 1 => secCoord m i s q) (U ∩ (cp1Chart i).source) p ↔
        ContMDiffWithinAt (complexModel 1) 𝓘(ℂ, ℂ) ∞ (secCoord m i s)
          (U ∩ (cp1Chart i).source) p := by
      rw [contMDiffWithinAt_pi_space]; exact ⟨fun h => h 0, fun h _ => h⟩
    exact hiff1.trans (hrestrict.trans hpi)
  constructor
  · intro hs i p hp; exact (htriv i p hp).mp (hs p hp.1)
  · intro hs p hp
    exact (htriv (idxCP1 p) p ⟨hp, mem_cp1Chart_idx p⟩).mpr
      (hs (idxCP1 p) p ⟨hp, mem_cp1Chart_idx p⟩)

/-- `VectorBundleCore` defining `𝒪(m₁, m₂)` on `CP1Prod = ℂℙ¹ × ℂℙ¹`. -/
noncomputable def lineProdCore (m₁ m₂ : ℤ) :
    VectorBundleCore ℂ CP1Prod (ComplexSpace 1) (Fin 2 × Fin 2) where
  baseSet ij := (cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source
  isOpen_baseSet ij := (cp1Chart ij.1).open_source.prod (cp1Chart ij.2).open_source
  indexAt x := (idxCP1 x.1, idxCP1 x.2)
  mem_baseSet_at x := ⟨mem_cp1Chart_idx x.1, mem_cp1Chart_idx x.2⟩
  coordChange ij kl x :=
    (transScalar m₁ ij.1 kl.1 x.1 * transScalar m₂ ij.2 kl.2 x.2) •
      ContinuousLinearMap.id ℂ (ComplexSpace 1)
  coordChange_self ij x _ v := by simp [transScalar_self]
  continuousOn_coordChange ij kl := by
    have h1 : ContinuousOn (fun x : CP1Prod => transScalar m₁ ij.1 kl.1 x.1)
        (((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source) ∩
          ((cp1Chart kl.1).source ×ˢ (cp1Chart kl.2).source)) :=
      (contMDiffOn_transScalar m₁ ij.1 kl.1).continuousOn.comp continuous_fst.continuousOn
        (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
    have h2 : ContinuousOn (fun x : CP1Prod => transScalar m₂ ij.2 kl.2 x.2)
        (((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source) ∩
          ((cp1Chart kl.1).source ×ˢ (cp1Chart kl.2).source)) :=
      (contMDiffOn_transScalar m₂ ij.2 kl.2).continuousOn.comp continuous_snd.continuousOn
        (fun _ hx => ⟨hx.1.2, hx.2.2⟩)
    exact (h1.mul h2).smul continuousOn_const
  coordChange_comp ij kl uv x h v := by
    rcases h with ⟨⟨hij, hkl⟩, huv⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_smul]
    have h1 := transScalar_cocycle m₁ ij.1 kl.1 uv.1 x.1 hij.1 hkl.1 huv.1
    have h2 := transScalar_cocycle m₂ ij.2 kl.2 uv.2 x.2 hij.2 hkl.2 huv.2
    congr 1
    calc (transScalar m₁ kl.1 uv.1 x.1 * transScalar m₂ kl.2 uv.2 x.2) *
          (transScalar m₁ ij.1 kl.1 x.1 * transScalar m₂ ij.2 kl.2 x.2)
        = (transScalar m₁ kl.1 uv.1 x.1 * transScalar m₁ ij.1 kl.1 x.1) *
          (transScalar m₂ kl.2 uv.2 x.2 * transScalar m₂ ij.2 kl.2 x.2) := by ring
      _ = _ := by rw [h1, h2]

instance instContMDiffLineProdCore (m₁ m₂ : ℤ) :
    (lineProdCore m₁ m₂).IsContMDiff (complexModel 2) ∞ := by
  refine ⟨fun ij kl => ?_⟩
  let S : Set CP1Prod := (lineProdCore m₁ m₂).baseSet ij ∩ (lineProdCore m₁ m₂).baseSet kl
  have h1 : ContMDiffOn (complexModel 2) 𝓘(ℂ, ℂ) ∞
      (fun x : CP1Prod => transScalar m₁ ij.1 kl.1 x.1) S :=
    (contMDiffOn_transScalar m₁ ij.1 kl.1).comp contMDiff_fst.contMDiffOn
      (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
  have h2 : ContMDiffOn (complexModel 2) 𝓘(ℂ, ℂ) ∞
      (fun x : CP1Prod => transScalar m₂ ij.2 kl.2 x.2) S :=
    (contMDiffOn_transScalar m₂ ij.2 kl.2).comp contMDiff_snd.contMDiffOn
      (fun _ hx => ⟨hx.1.2, hx.2.2⟩)
  exact (h1.mul h2).smul (contMDiffOn_const (c := ContinuousLinearMap.id ℂ (ComplexSpace 1)))

/-- The holomorphic line bundle `𝒪(m₁, m₂)` on `CP1Prod`. -/
noncomputable def lineProd (m₁ m₂ : ℤ) : HolVectorBundle 2 CP1Prod 1 where
  Fiber _ := ComplexSpace 1
  topFiber _ := inferInstanceAs (TopologicalSpace (ComplexSpace 1))
  addCommGroup _ := inferInstanceAs (AddCommGroup (ComplexSpace 1))
  module _ := inferInstanceAs (Module ℂ (ComplexSpace 1))
  topTotal := (lineProdCore m₁ m₂).toTopologicalSpace
  fiberBundle := (lineProdCore m₁ m₂).fiberBundle
  vectorBundle := (lineProdCore m₁ m₂).vectorBundle
  holomorphic := (lineProdCore m₁ m₂).instContMDiffVectorBundle

noncomputable def secProdCoord (m₁ m₂ : ℤ) (ij : Fin 2 × Fin 2)
    (s : ∀ x : CP1Prod, (lineProd m₁ m₂).Fiber x) (x : CP1Prod) : ℂ :=
  (transScalar m₁ (idxCP1 x.1) ij.1 x.1 * transScalar m₂ (idxCP1 x.2) ij.2 x.2) *
    (s x) 0

lemma isHolSectionOn_lineProd_iff (m₁ m₂ : ℤ) (U : Set CP1Prod) (hU : IsOpen U)
    (s : ∀ x : CP1Prod, (lineProd m₁ m₂).Fiber x) :
    IsHolSectionOn (lineProd m₁ m₂) U s ↔
      ∀ ij : Fin 2 × Fin 2, ContMDiffOn (complexModel 2) 𝓘(ℂ, ℂ) ∞ (secProdCoord m₁ m₂ ij s)
        (U ∩ ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source)) := by
  let Z := lineProdCore m₁ m₂
  let s' : ∀ x : CP1Prod, Z.Fiber x := s
  change ContMDiffOn (complexModel 2) ((complexModel 2).prod 𝓘(ℂ, ComplexSpace 1)) ∞
    (fun y => Bundle.TotalSpace.mk' (ComplexSpace 1) y (s' y)) U ↔ _
  have htriv : ∀ (ij : Fin 2 × Fin 2) (x : CP1Prod),
      x ∈ U ∩ ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source) →
      (ContMDiffWithinAt (complexModel 2) ((complexModel 2).prod 𝓘(ℂ, ComplexSpace 1)) ∞
        (fun y => Bundle.TotalSpace.mk' (ComplexSpace 1) y (s' y)) U x ↔
      ContMDiffWithinAt (complexModel 2) 𝓘(ℂ, ℂ) ∞ (secProdCoord m₁ m₂ ij s)
        (U ∩ ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source)) x) := by
    intro ij x hx
    let e := Z.localTriv ij
    have _ : MemTrivializationAtlas e := ⟨ij, rfl⟩
    have hx_e : x ∈ e.baseSet := hx.2
    have hiff1 : ContMDiffWithinAt (complexModel 2) ((complexModel 2).prod 𝓘(ℂ, ComplexSpace 1)) ∞
        (fun y => Bundle.TotalSpace.mk' (ComplexSpace 1) y (s' y)) U x ↔
        ContMDiffWithinAt (complexModel 2) 𝓘(ℂ, ComplexSpace 1) ∞
          (fun y => (e (Bundle.TotalSpace.mk' (ComplexSpace 1) y (s' y))).2) U x := by
      constructor
      · intro h
        have hsrc : Bundle.TotalSpace.mk' (ComplexSpace 1) x (s' x) ∈ e.source :=
          e.mem_source.mpr hx_e
        exact _root_.contMDiff_snd.contMDiffAt.comp_contMDiffWithinAt x
          ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hsrc)).comp_contMDiffWithinAt x h)
      · intro h
        have hpair := contMDiffWithinAt_id.prodMk h
        have htgt : (x, (e (Bundle.TotalSpace.mk' (ComplexSpace 1) x (s' x))).2) ∈ e.target := by
          rw [e.target_eq]; exact ⟨hx_e, trivial⟩
        have hcomp := (e.contMDiffOn_symm.contMDiffAt
          (e.open_target.mem_nhds htgt)).comp_contMDiffWithinAt x hpair
        refine hcomp.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (e.open_baseSet.mem_nhds hx_e)] with y hy
          have hys : Bundle.TotalSpace.mk' (ComplexSpace 1) y (s' y) ∈ e.source :=
            e.mem_source.mpr hy
          dsimp only [Function.comp_def, id_eq]
          have hfeq : (y, (e ⟨y, s' y⟩).2) = e ⟨y, s' y⟩ := Prod.ext (e.coe_fst hys).symm rfl
          rw [hfeq]; exact (e.left_inv hys).symm
        · have hxs : Bundle.TotalSpace.mk' (ComplexSpace 1) x (s' x) ∈ e.source :=
            e.mem_source.mpr hx_e
          dsimp only [Function.comp_def, id_eq]
          have hfeq : (x, (e ⟨x, s' x⟩).2) = e ⟨x, s' x⟩ := Prod.ext (e.coe_fst hxs).symm rfl
          rw [hfeq]; exact (e.left_inv hxs).symm
    have hopen_b : IsOpen ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source) :=
      (cp1Chart ij.1).open_source.prod (cp1Chart ij.2).open_source
    have hrestrict : ContMDiffWithinAt (complexModel 2) 𝓘(ℂ, ComplexSpace 1) ∞
        (fun y => (e (Bundle.TotalSpace.mk' (ComplexSpace 1) y (s' y))).2) U x ↔
        ContMDiffWithinAt (complexModel 2) 𝓘(ℂ, ComplexSpace 1) ∞
          (fun y => fun _ : Fin 1 => secProdCoord m₁ m₂ ij s y)
          (U ∩ ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source)) x := by
      have hev : (fun y => (e (Bundle.TotalSpace.mk' (ComplexSpace 1) y (s' y))).2) =ᶠ[𝓝 x]
          (fun y => fun _ : Fin 1 => secProdCoord m₁ m₂ ij s y) := by
        filter_upwards [hopen_b.mem_nhds hx.2] with y _
        funext k; rw [Subsingleton.elim k 0]
        have happ : (e ⟨y, s' y⟩).2 = Z.coordChange (Z.indexAt y) ij y (s' y) := congrArg Prod.snd (Z.localTriv_apply ⟨y, s' y⟩)
        rw [happ]; rfl
      exact ⟨fun h => ((h.contMDiffAt (hU.mem_nhds hx.1)).congr_of_eventuallyEq
          hev.symm).contMDiffWithinAt,
        fun h => ((h.contMDiffAt ((hU.inter hopen_b).mem_nhds hx)).congr_of_eventuallyEq
          hev).contMDiffWithinAt⟩
    have hpi : ContMDiffWithinAt (complexModel 2) 𝓘(ℂ, ComplexSpace 1) ∞
        (fun y => fun _ : Fin 1 => secProdCoord m₁ m₂ ij s y)
        (U ∩ ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source)) x ↔
        ContMDiffWithinAt (complexModel 2) 𝓘(ℂ, ℂ) ∞ (secProdCoord m₁ m₂ ij s)
          (U ∩ ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source)) x := by
      rw [contMDiffWithinAt_pi_space]; exact ⟨fun h => h 0, fun h _ => h⟩
    exact hiff1.trans (hrestrict.trans hpi)
  constructor
  · intro hs ij x hx; exact (htriv ij x hx).mp (hs x hx.1)
  · intro hs x hx
    exact (htriv (idxCP1 x.1, idxCP1 x.2) x ⟨hx, mem_cp1Chart_idx x.1, mem_cp1Chart_idx x.2⟩).mpr
      (hs (idxCP1 x.1, idxCP1 x.2) x ⟨hx, mem_cp1Chart_idx x.1, mem_cp1Chart_idx x.2⟩)

/-- Bilinear multiplication on `ComplexSpace 1`. -/
def c1MulBil : ComplexSpace 1 →ₗ[ℂ] ComplexSpace 1 →ₗ[ℂ] ComplexSpace 1 where
  toFun u :=
    { toFun := fun v _ => u 0 * v 0
      map_add' := fun v w => funext fun _ => mul_add (u 0) (v 0) (w 0)
      map_smul' := fun c v => funext fun _ => by dsimp; ring }
  map_add' u₁ u₂ := LinearMap.ext fun v => funext fun _ => add_mul (u₁ 0) (u₂ 0) (v 0)
  map_smul' c u := LinearMap.ext fun v => funext fun _ => by dsimp; ring

lemma c1MulBil_bijective {u : ComplexSpace 1} (hu : u ≠ 0) :
    Function.Bijective (c1MulBil u) := by
  have hu0 : u 0 ≠ 0 := fun h => hu (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  refine ⟨fun v w h => funext fun i => ?_, fun w => ⟨fun _ => (u 0)⁻¹ * w 0, funext fun j => by rw [Subsingleton.elim j 0]; exact mul_inv_cancel_left₀ hu0 (w 0)⟩⟩
  rw [Subsingleton.elim i 0]; exact mul_left_cancel₀ hu0 (congrFun h 0)

/-- `𝒪(m₁) ⊗ 𝒪(m₂) ≅ 𝒪(m₁ + m₂)` on `CP1`. -/
lemma isLineTensor_cp1 (m₁ m₂ : ℤ) :
    IsLineTensorBundle 1 CP1 1 (lineCP1 m₁) (lineCP1 m₂) (lineCP1 (m₁ + m₂)) := by
  refine ⟨fun _ => c1MulBil, fun _ _ hl => c1MulBil_bijective hl, fun U hU s t hs ht => ?_⟩
  rw [isHolSectionOn_lineCP1_iff _ U hU] at hs ht ⊢
  intro i
  refine ((hs i).mul (ht i)).congr fun p hp => ?_
  show secCoord (m₁ + m₂) i (fun q => c1MulBil (s q) (t q)) p = secCoord m₁ i s p * secCoord m₂ i t p
  unfold secCoord c1MulBil
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [transScalar_add m₁ m₂ (idxCP1 p) i p (mem_cp1Chart_idx p) hp.2]; ring

/-- `𝒪(a₁, a₂) ⊗ 𝒪(b₁, b₂) ≅ 𝒪(a₁ + b₁, a₂ + b₂)` on `CP1Prod`. -/
lemma isLineTensor_prod (a₁ a₂ b₁ b₂ : ℤ) :
    IsLineTensorBundle 2 CP1Prod 1 (lineProd a₁ a₂) (lineProd b₁ b₂)
      (lineProd (a₁ + b₁) (a₂ + b₂)) := by
  refine ⟨fun _ => c1MulBil, fun _ _ hl => c1MulBil_bijective hl, fun U hU s t hs ht => ?_⟩
  rw [isHolSectionOn_lineProd_iff _ _ U hU] at hs ht ⊢
  intro ij
  refine ((hs ij).mul (ht ij)).congr fun x hx => ?_
  show secProdCoord (a₁ + b₁) (a₂ + b₂) ij (fun y => c1MulBil (s y) (t y)) x =
    secProdCoord a₁ a₂ ij s x * secProdCoord b₁ b₂ ij t x
  unfold secProdCoord c1MulBil
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [transScalar_add a₁ b₁ (idxCP1 x.1) ij.1 x.1 (mem_cp1Chart_idx x.1) hx.2.1,
    transScalar_add a₂ b₂ (idxCP1 x.2) ij.2 x.2 (mem_cp1Chart_idx x.2) hx.2.2]; ring

/-- `π^* 𝒪(m) ≅ 𝒪(m, 0)` along `π = Prod.fst : CP1Prod → CP1`. -/
lemma isPullback_fst (m : ℤ) :
    IsPullbackBundle 2 1 1 (Prod.fst : CP1Prod → CP1) (lineCP1 m) (lineProd m 0) := by
  refine ⟨fun _ => ContinuousLinearEquiv.refl ℂ (ComplexSpace 1), fun V hV t ht => ?_⟩
  rw [isHolSectionOn_lineCP1_iff _ V hV] at ht
  rw [isHolSectionOn_lineProd_iff _ _ _ (hV.preimage continuous_fst)]
  intro ij
  refine ((ht ij.1).comp contMDiff_fst.contMDiffOn (fun _ hx => ⟨hx.1, hx.2.1⟩)).congr fun x _ => ?_
  have h0 : transScalar 0 (idxCP1 x.2) ij.2 x.2 = 1 := by simp [transScalar]
  show secProdCoord m 0 ij (fun y => t y.1) x = secCoord m ij.1 t x.1
  unfold secCoord secProdCoord; rw [h0, mul_one]

/-- `j_b^* 𝒪(m₁, m₂) ≅ 𝒪(m₂)` along the fiber inclusion `j_b(q) = (b, q)`. -/
lemma isPullback_fiber (b : CP1) (m₁ m₂ : ℤ) :
    IsPullbackBundle 1 2 1 (fun q : CP1 => (b, q)) (lineProd m₁ m₂) (lineCP1 m₂) := by
  refine ⟨fun _ => ContinuousLinearEquiv.refl ℂ (ComplexSpace 1), fun V hV t ht => ?_⟩
  rw [isHolSectionOn_lineProd_iff _ _ V hV] at ht
  rw [isHolSectionOn_lineCP1_iff _ _ (hV.preimage (Continuous.prodMk_right b))]
  intro j
  refine ((ht (idxCP1 b, j)).comp (contMDiff_fiberIncl b).contMDiffOn
    (fun q hq => ⟨hq.1, mem_cp1Chart_idx b, hq.2⟩)).congr fun q _ => ?_
  show secCoord m₂ j (fun y => t (b, y)) q = secProdCoord m₁ m₂ (idxCP1 b, j) t (b, q)
  unfold secProdCoord secCoord; dsimp only; rw [transScalar_self, one_mul]

/-- Canonical bundle isomorphism `K_{ℂℙ¹} ≅ 𝒪_{ℂℙ¹}(-2)`. -/
lemma isCanonical_cp1 : IsCanonicalBundle 1 CP1 (lineCP1 (-2)) := by
  let alt1Equiv : ∀ p : CP1,
      ComplexSpace 1 ≃L[ℂ] (TangentSpace (complexModel 1) p [⋀^Fin 1]→L[ℂ] ℂ) := fun p =>
    let sign : ℂ := if idxCP1 p = 1 then -1 else 1
    let toF : ComplexSpace 1 →L[ℂ] (TangentSpace (complexModel 1) p [⋀^Fin 1]→L[ℂ] ℂ) :=
      ContinuousLinearMap.smulRight
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)
        (ContinuousAlternatingMap.ofSubsingleton ℂ (TangentSpace (complexModel 1) p) ℂ 0
          (sign • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)))
    let invF : (TangentSpace (complexModel 1) p [⋀^Fin 1]→L[ℂ] ℂ) →L[ℂ] ComplexSpace 1 :=
      ContinuousLinearMap.pi fun _ : Fin 1 =>
        sign • (ContinuousAlternatingMap.apply ℂ (TangentSpace (complexModel 1) p) ℂ
          (fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℂ))))
    { toLinearEquiv :=
        { toFun := toF
          map_add' := toF.map_add
          map_smul' := toF.map_smul
          invFun := invF
          left_inv := fun v => funext fun i => by
            rw [Subsingleton.elim i 0]
            have hs2 : sign * sign = 1 := by
              by_cases h : idxCP1 p = 1 <;> simp [sign, h]
            change sign * (v 0 * (sign * 1)) = v 0
            linear_combination v 0 * hs2
          right_inv := fun η => by
            ext u
            have hu : u = (u 0 0) • (fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℂ))) := by
              funext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp
            have hs2 : sign * sign = 1 := by
              by_cases h : idxCP1 p = 1 <;> simp [sign, h]
            conv_rhs => rw [hu]
            have hlin : η ((u 0 0) • fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℂ)) =
                u 0 0 * η (fun _ => fun _ => 1) := by
              let e1 : Fin 1 → TangentSpace (complexModel 1) p := fun _ _ => 1
              have hm := η.map_update_smul e1 0 (u 0 0) (e1 0)
              have hupd : Function.update e1 0 (u 0 0 • e1 0) = u 0 0 • e1 :=
                funext fun a => by rw [Subsingleton.elim a 0]; rfl
              have h0 : Function.update e1 0 (e1 0) = e1 := Function.update_eq_self 0 e1
              rw [hupd, h0] at hm; exact hm
            rw [hlin]
            change (sign * η (fun _ => fun _ => 1)) * (sign * u 0 0) = _
            linear_combination η (fun _ => fun _ => 1) * u 0 0 * hs2 }
      continuous_toFun := toF.continuous
      continuous_invFun := invF.continuous }
  refine ⟨alt1Equiv, ?_⟩
  have hval : ∀ (a : Fin 2) (x : CP1), x ∈ (cp1Chart a).source →
      ∀ v : (lineCP1 (-2)).Fiber x,
        alt1Equiv x v (fun _ => mfderiv (complexModel 1) (complexModel 1)
          (cp1Chart a).symm (cp1Chart a x) (Pi.single 0 1)) =
        (if a = 1 then -1 else 1) *
          (transScalar (-2) (idxCP1 x) a x * (v) 0) := by
    intro a x hx v
    have h1 : (Pi.single 0 (1 : ℂ) : ComplexSpace 1) = fun _ => 1 :=
      funext fun i => by rw [Subsingleton.elim i 0]; rfl
    fin_cases a
    · have hidx : idxCP1 x = 0 := if_neg hx
      change v 0 * ((if idxCP1 x = 1 then -1 else 1) *
        mfderiv (complexModel 1) (complexModel 1) chart0.symm (chart0 x) (Pi.single 0 1) 0) = _
      rw [congrFun (mfderiv_chart0_symm_apply (chart0 x) (Pi.single 0 1)) 0, congrFun h1 0]
      simp [hidx, transScalar_self]
    · dsimp only [Fin.mk_one]
      rcases cp1_cases x with rfl | ⟨z, rfl⟩
      · have hidx : idxCP1 infty = 1 := if_pos rfl
        change v 0 * ((if idxCP1 infty = 1 then -1 else 1) *
          mfderiv (complexModel 1) (complexModel 1) chart1.symm (chart1 infty)
            (Pi.single 0 1) 0) = _
        have hm0 : mfderiv (complexModel 1) (complexModel 1) chart1.symm (chart1 infty)
            (Pi.single 0 1) 0 = 1 := by
          rw [chart1_infty]
          exact (congrFun (mfderiv_chart1_symm_zero_apply (Pi.single 0 1)) 0).trans (congrFun h1 0)
        rw [hm0]; simp [hidx, transScalar_self]
      · have hz : z ≠ 0 := fun h0 => by
          have hx' : ofC z ∈ chart1.source := hx
          rw [chart1_source] at hx'; exact hx' (h0 ▸ rfl)
        have hidx : idxCP1 (ofC z) = 0 := if_neg (ofC_ne_infty z)
        have hcz : chart1 (ofC z) 0 ≠ 0 := by rw [chart1_ofC_ne hz]; exact inv_ne_zero hz
        change v 0 * ((if idxCP1 (ofC z) = 1 then -1 else 1) *
          mfderiv (complexModel 1) (complexModel 1) chart1.symm (chart1 (ofC z))
            (Pi.single 0 1) 0) = _
        rw [congrFun (mfderiv_chart1_symm_ne_apply hcz (Pi.single 0 1)) 0, congrFun h1 0,
          hidx, chart1_ofC_ne hz, transScalar_01]
        simp only [zero_ne_one, ↓reduceIte, inv_pow, inv_inv, neg_neg, zpow_two]
        ring
  rintro e (rfl | rfl) U hU hUsub s
  · rw [isHolSectionOn_lineCP1_iff _ U hU]
    have hinter : U ∩ (cp1Chart 0).source = U := inter_eq_left.mpr hUsub
    have heval : ∀ x ∈ U, alt1Equiv x (s x) (fun i =>
        mfderiv (complexModel 1) (complexModel 1) chart0.symm (chart0 x) (Pi.single i 1)) =
        secCoord (-2) 0 s x := fun x hx => by
      have hfn : (fun i : Fin 1 => mfderiv (complexModel 1) (complexModel 1) chart0.symm
          (chart0 x) (Pi.single i 1)) = fun _ => mfderiv (complexModel 1) (complexModel 1)
          chart0.symm (chart0 x) (Pi.single 0 1) :=
        funext fun i => by rw [Subsingleton.elim i 0]
      rw [hfn]; exact (hval 0 x (hUsub hx) (s x)).trans (by simp [secCoord])
    constructor
    · intro hs; exact (hinter ▸ hs 0).congr fun x hx => heval x hx
    · intro hs i; fin_cases i
      · dsimp only [Fin.zero_eta]; rw [hinter]; exact hs.congr fun x hx => (heval x hx).symm
      · dsimp only [Fin.mk_one]
        have hsub01 : U ∩ (cp1Chart 1).source ⊆ (cp1Chart 0).source ∩ (cp1Chart 1).source :=
          fun x hx => ⟨hUsub hx.1, hx.2⟩
        refine (((contMDiffOn_transScalar (-2) 0 1).mono hsub01).mul
          (hs.mono inter_subset_left)).congr fun x hx => ?_
        show secCoord (-2) 1 s x = transScalar (-2) 0 1 x * alt1Equiv x (s x) _
        rw [heval x hx.1]
        simp only [secCoord, ← mul_assoc,
          transScalar_cocycle (-2) (idxCP1 x) 0 1 x (mem_cp1Chart_idx x) (hUsub hx.1) hx.2]
  · rw [isHolSectionOn_lineCP1_iff _ U hU]
    have hinter : U ∩ (cp1Chart 1).source = U := inter_eq_left.mpr hUsub
    have heval : ∀ x ∈ U, alt1Equiv x (s x) (fun i =>
        mfderiv (complexModel 1) (complexModel 1) chart1.symm (chart1 x) (Pi.single i 1)) =
        -secCoord (-2) 1 s x := fun x hx => by
      have hfn : (fun i : Fin 1 => mfderiv (complexModel 1) (complexModel 1) chart1.symm
          (chart1 x) (Pi.single i 1)) = fun _ => mfderiv (complexModel 1) (complexModel 1)
          chart1.symm (chart1 x) (Pi.single 0 1) :=
        funext fun i => by rw [Subsingleton.elim i 0]
      rw [hfn]; exact (hval 1 x (hUsub hx) (s x)).trans (by simp [secCoord])
    constructor
    · intro hs; exact (hinter ▸ hs 1).neg.congr fun x hx => heval x hx
    · intro hs i; fin_cases i
      · dsimp only [Fin.zero_eta]
        have hsub10 : U ∩ (cp1Chart 0).source ⊆ (cp1Chart 1).source ∩ (cp1Chart 0).source :=
          fun x hx => ⟨hUsub hx.1, hx.2⟩
        refine (((contMDiffOn_transScalar (-2) 1 0).mono hsub10).mul
          (hs.neg.mono inter_subset_left)).congr fun x hx => ?_
        show secCoord (-2) 0 s x = transScalar (-2) 1 0 x * -alt1Equiv x (s x) _; rw [heval x hx.1, neg_neg]
        simp only [secCoord, ← mul_assoc,
          transScalar_cocycle (-2) (idxCP1 x) 1 0 x (mem_cp1Chart_idx x) (hUsub hx.1) hx.2]
      · dsimp only [Fin.mk_one]; rw [hinter]
        exact hs.neg.congr fun x hx => by show secCoord (-2) 1 s x = -alt1Equiv x (s x) _; rw [heval x hx, neg_neg]

/-- Standard complex determinant `2`-form `dz₀ ∧ dz₁` on `ℂ²`. -/
noncomputable def det2Form : ComplexSpace 2 [⋀^Fin 2]→L[ℂ] ℂ where
  toAlternatingMap :=
    { toFun := fun u => u 0 0 * u 1 1 - u 0 1 * u 1 0
      map_update_add' := fun m i x y => by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
            Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
            Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1), Pi.add_apply] <;> ring
      map_update_smul' := fun m i c x => by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
            Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
            Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1), Pi.smul_apply,
            smul_eq_mul] <;> ring
      map_eq_zero_of_eq' := fun u i j hij hne => by
        fin_cases i <;> fin_cases j
        · exact (hne rfl).elim
        · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hij]; ring
        · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hij]; ring
        · exact (hne rfl).elim }
  cont := by fun_prop

lemma alt2_eq_smul_det2 (η : ComplexSpace 2 [⋀^Fin 2]→L[ℂ] ℂ) :
    η = η ![Pi.single 0 1, Pi.single 1 1] • det2Form := by
  ext u
  let e0 : ComplexSpace 2 := Pi.single 0 1
  let e1 : ComplexSpace 2 := Pi.single 1 1
  have hdec : ∀ w : ComplexSpace 2, w = w 0 • e0 + w 1 • e1 := fun w => by
    funext i; fin_cases i <;> simp [e0, e1]
  have hu : u = ![u 0 0 • e0 + u 0 1 • e1, u 1 0 • e0 + u 1 1 • e1] := by
    funext k; fin_cases k
    · exact hdec (u 0)
    · exact hdec (u 1)
  have s0 : ∀ a b c, η ![a • e0 + b • e1, c] = a * η ![e0, c] + b * η ![e1, c] := by
    intro a b c
    have h := (η.map_update_add ![0, c] 0 (a • e0) (b • e1)).trans
      (congrArg₂ (· + ·) (η.map_update_smul ![0, c] 0 a e0) (η.map_update_smul ![0, c] 0 b e1))
    have ue : ∀ x, Function.update (![0, c] : Fin 2 → ComplexSpace 2) 0 x = ![x, c] :=
      fun x => by funext k; fin_cases k <;> rfl
    simpa only [ue, smul_eq_mul] using h
  have s1 : ∀ c a b, η ![c, a • e0 + b • e1] = a * η ![c, e0] + b * η ![c, e1] := by
    intro c a b
    have h := (η.map_update_add ![c, 0] 1 (a • e0) (b • e1)).trans
      (congrArg₂ (· + ·) (η.map_update_smul ![c, 0] 1 a e0) (η.map_update_smul ![c, 0] 1 b e1))
    have ue : ∀ x, Function.update (![c, 0] : Fin 2 → ComplexSpace 2) 1 x = ![c, x] :=
      fun x => by funext k; fin_cases k <;> rfl
    simpa only [ue, smul_eq_mul] using h
  have h00 : η ![e0, e0] = 0 := η.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl zero_ne_one
  have h11 : η ![e1, e1] = 0 := η.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl zero_ne_one
  have h10 : η ![e1, e0] = -η ![e0, e1] := by
    have := η.map_swap ![e0, e1] (zero_ne_one : (0 : Fin 2) ≠ 1)
    have hsw : ![e0, e1] ∘ Equiv.swap (0 : Fin 2) 1 = ![e1, e0] := by
      funext k; fin_cases k <;> rfl
    rwa [hsw] at this
  conv_lhs => rw [hu]
  rw [s0, s1, s1, h00, h11, h10]
  change _ = η ![e0, e1] * (u 0 0 * u 1 1 - u 0 1 * u 1 0)
  ring

/-- Canonical bundle isomorphism `K_{ℂℙ¹ × ℂℙ¹} ≅ 𝒪(-2, -2)`. -/
lemma isCanonical_prod : IsCanonicalBundle 2 CP1Prod (lineProd (-2) (-2)) := by
  let sign1 : CP1 → ℂ := fun p => if idxCP1 p = 1 then -1 else 1
  have hsign_sq : ∀ p, sign1 p * sign1 p = 1 := fun p => by
    by_cases h : idxCP1 p = 1 <;> simp [sign1, h]
  let alt2Equiv : ∀ x : CP1Prod,
      ComplexSpace 1 ≃L[ℂ] (TangentSpace (complexModel 2) x [⋀^Fin 2]→L[ℂ] ℂ) := fun x =>
    let sg : ℂ := sign1 x.1 * sign1 x.2
    have hsg : sg * sg = 1 := by
      calc (sign1 x.1 * sign1 x.2) * (sign1 x.1 * sign1 x.2)
          = (sign1 x.1 * sign1 x.1) * (sign1 x.2 * sign1 x.2) := by ring
        _ = 1 := by rw [hsign_sq, hsign_sq, one_mul]
    let toF : ComplexSpace 1 →L[ℂ] (TangentSpace (complexModel 2) x [⋀^Fin 2]→L[ℂ] ℂ) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).smulRight (sg • det2Form)
    let invF : (TangentSpace (complexModel 2) x [⋀^Fin 2]→L[ℂ] ℂ) →L[ℂ] ComplexSpace 1 :=
      ContinuousLinearMap.pi fun _ : Fin 1 =>
        sg • ContinuousAlternatingMap.apply ℂ (TangentSpace (complexModel 2) x) ℂ
          ![Pi.single 0 1, Pi.single 1 1]
    { toLinearEquiv :=
        { toFun := toF
          map_add' := toF.map_add
          map_smul' := toF.map_smul
          invFun := invF
          left_inv := fun v => funext fun i => by
            rw [Subsingleton.elim i 0]
            have hd1 : det2Form ![Pi.single 0 1, Pi.single 1 1] = 1 := by
              change (1 : ℂ) * 1 - 0 * 0 = 1; ring
            change sg * (v 0 * (sg * det2Form ![Pi.single 0 1, Pi.single 1 1])) = v 0
            rw [hd1]; linear_combination v 0 * hsg
          right_inv := fun η => by
            ext u
            have hω := congrFun (congrArg DFunLike.coe (alt2_eq_smul_det2 η)) u
            have hηu : η u = η ![Pi.single 0 1, Pi.single 1 1] * det2Form u := hω
            rw [hηu]
            change (sg * η ![Pi.single 0 1, Pi.single 1 1]) * (sg * det2Form u) =
              η ![Pi.single 0 1, Pi.single 1 1] * det2Form u
            linear_combination η ![Pi.single 0 1, Pi.single 1 1] * det2Form u * hsg }
      continuous_toFun := toF.continuous
      continuous_invFun := invF.continuous }
  have h1d : ∀ (a : Fin 2) (p : CP1), p ∈ (cp1Chart a).source →
      sign1 p * mfderiv (complexModel 1) (complexModel 1) (cp1Chart a).symm
        (fun _ => cp1Chart a p 0) (fun _ => 1) 0 =
      (if a = 1 then -1 else 1) * transScalar (-2) (idxCP1 p) a p := by
    intro a p hp
    have heta : (fun _ : Fin 1 => cp1Chart a p 0) = cp1Chart a p :=
      funext fun i => by rw [Subsingleton.elim i 0]
    rw [heta]
    fin_cases a
    · have hidx : idxCP1 p = 0 := if_neg hp
      dsimp only [Fin.zero_eta, cp1Chart]
      exact (congrArg (sign1 p * ·) (congrFun (mfderiv_chart0_symm_apply (chart0 p) (fun _ => 1)) 0)).trans (by simp [sign1, hidx, transScalar_self])
    · dsimp only [Fin.mk_one, cp1Chart]
      rcases cp1_cases p with rfl | ⟨z, rfl⟩
      · have hidx : idxCP1 infty = 1 := if_pos rfl
        change sign1 infty * mfderiv (complexModel 1) (complexModel 1) chart1.symm
          (chart1 infty) (fun _ => 1) 0 = _
        have hm0 : mfderiv (complexModel 1) (complexModel 1) chart1.symm (chart1 infty)
            (fun _ => 1) 0 = 1 := by
          rw [chart1_infty]; exact congrFun (mfderiv_chart1_symm_zero_apply (fun _ => 1)) 0
        rw [hm0]; simp [sign1, hidx, transScalar_self]
      · have hz : z ≠ 0 := fun h0 => by have hp' : ofC z ∈ chart1.source := hp; rw [chart1_source] at hp'; exact hp' (h0 ▸ rfl)
        have hidx : idxCP1 (ofC z) = 0 := if_neg (ofC_ne_infty z)
        have hcz : chart1 (ofC z) 0 ≠ 0 := by rw [chart1_ofC_ne hz]; exact inv_ne_zero hz
        change sign1 (ofC z) * mfderiv (complexModel 1) (complexModel 1) chart1.symm
          (chart1 (ofC z)) (fun _ => 1) 0 = _
        rw [congrFun (mfderiv_chart1_symm_ne_apply hcz (fun _ => 1)) 0, chart1_ofC_ne hz]
        simp only [sign1, hidx, zero_ne_one, ↓reduceIte, transScalar_01,
          inv_pow, inv_inv, neg_neg, zpow_two]
        ring
  refine ⟨alt2Equiv, ?_⟩
  rintro _ ⟨a, b, rfl⟩ U hU hUsub s
  let c_ab : ℂ := (if a = 1 then -1 else 1) * (if b = 1 then -1 else 1)
  have hcab_sq : c_ab * c_ab = 1 := by
    fin_cases a <;> fin_cases b <;> norm_num [c_ab]
  have heval : ∀ x ∈ U, alt2Equiv x (s x) (fun i =>
      mfderiv (complexModel 2) (complexModel 2) (pairChart a b).symm
        (pairChart a b x) (Pi.single i 1)) =
      c_ab * secProdCoord (-2) (-2) (a, b) s x := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := hUsub hx
    have hzero : ∀ (c : Fin 2) (w),
        mfderiv (complexModel 1) (complexModel 1) (cp1Chart c).symm w (fun _ => 0) 0 = 0 :=
      fun c w => congrFun (mfderiv (complexModel 1) (complexModel 1) (cp1Chart c).symm w).map_zero 0
    have hv0 := mfderiv_pairChart_symm a b (pairChart a b x) (Pi.single 0 1)
    have hv1 := mfderiv_pairChart_symm a b (pairChart a b x) (Pi.single 1 1)
    have hp00 : (Pi.single 0 (1 : ℂ) : ComplexSpace 2) 0 = 1 := Pi.single_eq_same _ _
    have hp01 : (Pi.single 0 (1 : ℂ) : ComplexSpace 2) 1 = 0 := by simp
    have hp10 : (Pi.single 1 (1 : ℂ) : ComplexSpace 2) 0 = 0 := by simp
    have hp11 : (Pi.single 1 (1 : ℂ) : ComplexSpace 2) 1 = 1 := Pi.single_eq_same _ _
    rw [hp00, hp01] at hv0; rw [hp10, hp11] at hv1
    have hpa : pairChart a b x 0 = cp1Chart a x.1 0 := rfl
    have hpb : pairChart a b x 1 = cp1Chart b x.2 0 := rfl
    rw [hpa, hpb, hzero] at hv0 hv1
    let da := mfderiv (complexModel 1) (complexModel 1) (cp1Chart a).symm
      (fun _ => cp1Chart a x.1 0) (fun _ => 1) 0
    let db := mfderiv (complexModel 1) (complexModel 1) (cp1Chart b).symm
      (fun _ => cp1Chart b x.2 0) (fun _ => 1) 0
    have hdet_val : det2Form (fun i => mfderiv (complexModel 2) (complexModel 2)
        (pairChart a b).symm (pairChart a b x) (Pi.single i 1)) = da * db := by
      let F := mfderiv (complexModel 2) (complexModel 2) (pairChart a b).symm (pairChart a b x)
      have h00' : (F (Pi.single 0 1) : ComplexSpace 2) 0 = da := congrFun hv0 0
      have h01' : (F (Pi.single 0 1) : ComplexSpace 2) 1 = 0 := congrFun hv0 1
      have h10' : (F (Pi.single 1 1) : ComplexSpace 2) 0 = 0 := congrFun hv1 0
      have h11' : (F (Pi.single 1 1) : ComplexSpace 2) 1 = db := congrFun hv1 1
      change (F (Pi.single 0 1) : ComplexSpace 2) 0 * (F (Pi.single 1 1) : ComplexSpace 2) 1 -
        (F (Pi.single 0 1) : ComplexSpace 2) 1 * (F (Pi.single 1 1) : ComplexSpace 2) 0 = _
      rw [h00', h01', h10', h11']; ring
    change (s x) 0 * ((sign1 x.1 * sign1 x.2) * det2Form _) = _
    rw [hdet_val]
    have hprod : (sign1 x.1 * sign1 x.2) * (da * db) =
        (sign1 x.1 * da) * (sign1 x.2 * db) := by ring
    rw [hprod, h1d a x.1 hxa, h1d b x.2 hxb]
    simp only [c_ab, secProdCoord]; ring
  rw [isHolSectionOn_lineProd_iff _ _ U hU]
  have hinter : U ∩ ((cp1Chart a).source ×ˢ (cp1Chart b).source) = U :=
    inter_eq_left.mpr hUsub
  constructor
  · intro hs
    exact ((contMDiffOn_const (c := c_ab)).mul (hinter ▸ hs (a, b))).congr fun x hx => heval x hx
  · intro hs ij
    have hbase : ContMDiffOn (complexModel 2) 𝓘(ℂ, ℂ) ∞ (secProdCoord (-2) (-2) (a, b) s) U :=
      ((contMDiffOn_const (c := c_ab)).mul hs).congr fun x hx => by
        show secProdCoord (-2) (-2) (a, b) s x = c_ab * alt2Equiv x (s x) _
        rw [heval x hx, ← mul_assoc, hcab_sq, one_mul]
    have ht1 : ContMDiffOn (complexModel 2) 𝓘(ℂ, ℂ) ∞
        (fun x : CP1Prod => transScalar (-2) a ij.1 x.1)
        (U ∩ ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source)) :=
      (contMDiffOn_transScalar (-2) a ij.1).comp contMDiff_fst.contMDiffOn
        (fun x hx => ⟨(hUsub hx.1).1, hx.2.1⟩)
    have ht2 : ContMDiffOn (complexModel 2) 𝓘(ℂ, ℂ) ∞
        (fun x : CP1Prod => transScalar (-2) b ij.2 x.2)
        (U ∩ ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source)) :=
      (contMDiffOn_transScalar (-2) b ij.2).comp contMDiff_snd.contMDiffOn
        (fun x hx => ⟨(hUsub hx.1).2, hx.2.2⟩)
    refine ((ht1.mul ht2).mul (hbase.mono inter_subset_left)).congr fun x hx => ?_
    obtain ⟨hxa, hxb⟩ := hUsub hx.1
    show secProdCoord (-2) (-2) ij s x =
      (transScalar (-2) a ij.1 x.1 * transScalar (-2) b ij.2 x.2) *
        secProdCoord (-2) (-2) (a, b) s x
    unfold secProdCoord
    rw [← transScalar_cocycle (-2) (idxCP1 x.1) a ij.1 x.1 (mem_cp1Chart_idx x.1) hxa hx.2.1,
      ← transScalar_cocycle (-2) (idxCP1 x.2) b ij.2 x.2 (mem_cp1Chart_idx x.2) hxb hx.2.2]
    ring

/-! ### Part 4: Fubini–Study Hermitian metric on `𝒪(2)`, Chern density `2/π`, and `π`-stability -/

/-- Smooth Fubini–Study Hermitian metric `‖s‖² = |f_i(z)|² / (1 + |z|²)²` on `lineCP1 2`. -/
noncomputable def hermO2 : BundleHermitianMetric 1 CP1 1 (lineCP1 2) where
  herm p v w :=
    ((fsWeight (cp1Chart (idxCP1 p) p 0) : ℝ) : ℂ) *
      ((v) 0 * starRingEnd ℂ ((w) 0))
  add_left p v₁ v₂ w := by
    change _ * (((v₁) 0 + (v₂) 0) * _) = _; ring
  smul_left p c v w := by
    change _ * ((c * (v) 0) * _) = _; ring
  conj_symm p v w := by simp [Complex.conj_ofReal, mul_comm]
  pos_def p v hv := by
    have hv0 : (v) 0 ≠ 0 := fun h =>
      hv (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
    simp only [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    exact mul_pos (fsWeight_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hv0))
  smooth_on_sections := by
    intro U hU s₁ s₂ hs₁ hs₂ e he
    rw [isHolSectionOn_lineCP1_iff _ U hU] at hs₁ hs₂
    have heq_chart : ∀ (a : Fin 2) (p : CP1), p ∈ (cp1Chart a).source →
        ((fsWeight (cp1Chart (idxCP1 p) p 0) : ℝ) : ℂ) *
          ((s₁ p) 0 * starRingEnd ℂ ((s₂ p) 0)) =
        ((fsWeight (cp1Chart a p 0) : ℝ) : ℂ) *
          (secCoord 2 a s₁ p * starRingEnd ℂ (secCoord 2 a s₂ p)) := by
      intro a p hp
      fin_cases a
      · have hidx : idxCP1 p = 0 := if_neg hp
        simp [secCoord, hidx, cp1Chart, transScalar_self]
      · dsimp only [Fin.mk_one, cp1Chart]
        rcases cp1_cases p with rfl | ⟨z, rfl⟩
        · have hidx : idxCP1 infty = 1 := if_pos rfl
          simp [secCoord, hidx, transScalar_self]
        · have hz : z ≠ 0 := fun h0 => by have hp' : ofC z ∈ chart1.source := hp; rw [chart1_source] at hp'; exact hp' (h0 ▸ rfl)
          have hidx : idxCP1 (ofC z) = 0 := if_neg (ofC_ne_infty z)
          dsimp only [secCoord, cp1Chart]
          rw [hidx, chart0_ofC, chart1_ofC_ne hz, transScalar_01, map_mul]
          have hzz : z ^ (-2 : ℤ) * starRingEnd ℂ (z ^ (-2 : ℤ)) =
              ((‖(z ^ 2)⁻¹‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, zpow_neg]; norm_cast
          calc ((fsWeight z : ℝ) : ℂ) *
                ((s₁ (ofC z)) 0 * starRingEnd ℂ ((s₂ (ofC z)) 0))
              = ((fsWeight z⁻¹ * ‖(z ^ 2)⁻¹‖ ^ 2 : ℝ) : ℂ) *
                ((s₁ (ofC z)) 0 *
                  starRingEnd ℂ ((s₂ (ofC z)) 0)) := by
                  rw [fsWeight_inv_eq hz]
            _ = ((fsWeight z⁻¹ : ℝ) : ℂ) * ((z ^ (-2 : ℤ) * starRingEnd ℂ (z ^ (-2 : ℤ))) *
                ((s₁ (ofC z)) 0 *
                  starRingEnd ℂ ((s₂ (ofC z)) 0))) := by
                  rw [hzz, Complex.ofReal_mul]; ring
            _ = _ := by ring
    have hcase : ∀ a : Fin 2, ContDiffOn ℝ ∞
        (fun z : ComplexSpace 1 =>
          ((fsWeight ((cp1Chart (idxCP1 ((cp1Chart a).symm z))) ((cp1Chart a).symm z) 0) : ℝ) : ℂ) *
            ((s₁ ((cp1Chart a).symm z)) 0 *
              starRingEnd ℂ ((s₂ ((cp1Chart a).symm z)) 0)))
        ((cp1Chart a).target ∩ (cp1Chart a).symm ⁻¹' U) := by
      intro a
      have hsymm_cmd : ContMDiff (complexModel 1) (complexModel 1) ∞ (cp1Chart a).symm := by
        fin_cases a
        · exact contMDiff_chart0_symm
        · exact contMDiff_chart1_symm
      have hmaps : MapsTo (cp1Chart a).symm ((cp1Chart a).target ∩ (cp1Chart a).symm ⁻¹' U)
          (U ∩ (cp1Chart a).source) := fun z hz => ⟨hz.2, (cp1Chart a).map_target hz.1⟩
      have hf1 : ContDiffOn ℝ ∞ (fun z => secCoord 2 a s₁ ((cp1Chart a).symm z))
          ((cp1Chart a).target ∩ (cp1Chart a).symm ⁻¹' U) :=
        (((hs₁ a).comp hsymm_cmd.contMDiffOn hmaps).contDiffOn).restrict_scalars ℝ
      have hf2 : ContDiffOn ℝ ∞ (fun z => starRingEnd ℂ (secCoord 2 a s₂ ((cp1Chart a).symm z)))
          ((cp1Chart a).target ∩ (cp1Chart a).symm ⁻¹' U) :=
        Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
          ((((hs₂ a).comp hsymm_cmd.contMDiffOn hmaps).contDiffOn).restrict_scalars ℝ)
      have hfw : ContDiffOn ℝ ∞ (fun z : ComplexSpace 1 => ((fsWeight (z 0) : ℝ) : ℂ))
          ((cp1Chart a).target ∩ (cp1Chart a).symm ⁻¹' U) :=
        (Complex.ofRealCLM.contDiff.comp
          (contDiff_fsWeight.comp (contDiff_apply ℝ ℂ (0 : Fin 1)))).contDiffOn
      refine (hfw.mul (hf1.mul hf2)).congr fun z hz => ?_
      rw [heq_chart a ((cp1Chart a).symm z) ((cp1Chart a).map_target hz.1),
        (cp1Chart a).right_inv hz.1]
    rcases he with rfl | rfl
    · exact hcase 0
    · exact hcase 1

/-- Exact Wirtinger Hessian of `z ↦ log (‖h (z 0)‖² * fsWeight (z 0))` for holomorphic `h`
with `h (z₀ 0) ≠ 0`: equals `-2 * fsWeight (z₀ 0)`. -/
lemma wirtingerHessian_log_hol_fsWeight {h : ℂ → ℂ} {v₀ : ComplexSpace 1}
    (hopen_diff : ∃ W : Set ℂ, IsOpen W ∧ v₀ 0 ∈ W ∧ DifferentiableOn ℂ h W ∧ ∀ z ∈ W, h z ≠ 0) :
    (wirtingerHessian 1
      (fun v : ComplexSpace 1 => Real.log (Complex.normSq (h (v 0)) * fsWeight (v 0)))
      v₀) 0 0 = ((-2 * fsWeight (v₀ 0) : ℝ) : ℂ) := by
  rcases hopen_diff with ⟨W, hWopen, hv₀W, hdiffW, hneW⟩
  -- Since `h` is differentiable on the open set `W`, `h` is `C^∞` over `ℂ` on `W`!
  have hcdW : ContDiffOn ℂ ∞ h W := hdiffW.contDiffOn hWopen
  let e1 : ComplexSpace 1 := Pi.single 0 1
  let ie1 : ComplexSpace 1 := Pi.single 0 Complex.I
  let ev0 : ComplexSpace 1 →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0
  have hev_e1 : ev0 e1 = 1 := rfl
  have hev_ie1 : ev0 ie1 = Complex.I := rfl
  -- General 1-variable reduction: for any `C^2` real function `g : ℂ → ℝ` near `z₀ := v₀ 0`,
  -- compute `wirtingerHessian 1 (g ∘ ev0) v₀ 0 0`!
  let z₀ : ℂ := v₀ 0
  have hwh_of_c2 : ∀ (g : ℂ → ℝ), ContDiffAt ℝ 2 g z₀ →
      (wirtingerHessian 1 (fun v : ComplexSpace 1 => g (v 0)) v₀) 0 0 =
        (((fderiv ℝ (fun z => fderiv ℝ g z 1) z₀ 1 +
            fderiv ℝ (fun z => fderiv ℝ g z Complex.I) z₀ Complex.I : ℝ) : ℂ)) / 4 := by
    intro g hg
    have hcomp_c2 : ContDiffAt ℝ 2 (g ∘ ev0) v₀ := hg.comp v₀ ev0.contDiff.contDiffAt
    have hfd : ∀ (w),
        (fun v : ComplexSpace 1 => fderiv ℝ (fun u => g (u 0)) v w) =ᶠ[𝓝 v₀]
          (fun v : ComplexSpace 1 => fderiv ℝ g (ev0 v) (ev0 w)) := by
      intro w
      filter_upwards [ev0.continuous.continuousAt.preimage_mem_nhds (hg.eventually (by simp))]
        with v (hv : ContDiffAt ℝ 2 g (ev0 v))
      have hdg : DifferentiableAt ℝ g (ev0 v) := hv.differentiableAt (by simp)
      have hc := fderiv_comp v hdg ev0.differentiableAt
      change (fderiv ℝ (g ∘ ev0) v) w = _
      rw [hc, ContinuousLinearMap.comp_apply, ev0.fderiv]
    have hd2 : ∀ (a b : ComplexSpace 1),
        fderiv ℝ (fun v : ComplexSpace 1 => fderiv ℝ (fun u => g (u 0)) v b) v₀ a =
          fderiv ℝ (fun z : ℂ => fderiv ℝ g z (ev0 b)) z₀ (ev0 a) := by
      intro a b
      rw [(hfd b).fderiv_eq]
      have hdb : DifferentiableAt ℝ (fun z : ℂ => fderiv ℝ g z (ev0 b)) z₀ := by
        have hc1 : ContDiffAt ℝ 1 (fderiv ℝ g) z₀ := hg.fderiv_right (by norm_num)
        exact ((ContinuousLinearMap.apply ℝ ℝ (ev0 b)).contDiff.contDiffAt.comp z₀ hc1
          |>.differentiableAt one_ne_zero)
      change fderiv ℝ ((fun z => fderiv ℝ g z (ev0 b)) ∘ ev0) v₀ a = _
      rw [fderiv_comp v₀ hdb ev0.differentiableAt, ContinuousLinearMap.comp_apply, ev0.fderiv]; rfl
    -- Symmetry of second derivatives kills the imaginary part `d2 e1 ie1 - d2 ie1 e1`!
    have hsymm : fderiv ℝ (fun v => fderiv ℝ (g ∘ ev0) v ie1) v₀ e1 =
        fderiv ℝ (fun v => fderiv ℝ (g ∘ ev0) v e1) v₀ ie1 := by
      have hc1 : ContDiffAt ℝ 1 (fderiv ℝ (g ∘ ev0)) v₀ := hcomp_c2.fderiv_right (by norm_num)
      have hdf : DifferentiableAt ℝ (fderiv ℝ (g ∘ ev0)) v₀ := hc1.differentiableAt one_ne_zero
      have hlhs : fderiv ℝ (fun v => fderiv ℝ (g ∘ ev0) v ie1) v₀ e1 =
          (fderiv ℝ (fderiv ℝ (g ∘ ev0)) v₀ e1) ie1 := by
        have := ((ContinuousLinearMap.apply ℝ ℝ ie1).hasFDerivAt.comp v₀ hdf.hasFDerivAt).fderiv
        exact congrFun (congrArg DFunLike.coe this) e1
      have hrhs : fderiv ℝ (fun v => fderiv ℝ (g ∘ ev0) v e1) v₀ ie1 =
          (fderiv ℝ (fderiv ℝ (g ∘ ev0)) v₀ ie1) e1 := by
        have := ((ContinuousLinearMap.apply ℝ ℝ e1).hasFDerivAt.comp v₀ hdf.hasFDerivAt).fderiv
        exact congrFun (congrArg DFunLike.coe this) ie1
      rw [hlhs, hrhs]
      exact hcomp_c2.isSymmSndFDerivAt (by simp) e1 ie1
    dsimp only [wirtingerHessian]
    have him0 : fderiv ℝ (fun v => fderiv ℝ (fun u => g (u 0)) v ie1) v₀ e1 -
        fderiv ℝ (fun v => fderiv ℝ (fun u => g (u 0)) v e1) v₀ ie1 = 0 :=
      sub_eq_zero.mpr hsymm
    rw [him0, hd2 e1 e1, hd2 ie1 ie1, hev_e1, hev_ie1]
    simp
  -- Split `log (normSq (h z) * fsWeight z) = log (normSq (h z)) + log (fsWeight z)` on `W`!
  let g1 : ℂ → ℝ := fun z => Real.log (Complex.normSq (h z))
  let g2 : ℂ → ℝ := fun z => Real.log (fsWeight z)
  have hWnhds : W ∈ 𝓝 z₀ := hWopen.mem_nhds hv₀W
  have hh_real : ContDiffAt ℝ ∞ h z₀ := (hcdW.contDiffAt hWnhds).restrict_scalars ℝ
  have hnsq_cd : ContDiff ℝ ∞ Complex.normSq := by
    have : (Complex.normSq : ℂ → ℝ) = fun z => z.re * z.re + z.im * z.im := by
      ext z; exact Complex.normSq_apply z
    rw [this]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hg1_c2 : ContDiffAt ℝ 2 g1 z₀ :=
    ((Real.contDiffAt_log.mpr (ne_of_gt (Complex.normSq_pos.mpr (hneW z₀ hv₀W)))).comp z₀
      (hnsq_cd.contDiffAt.comp z₀ hh_real)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hg2_c2 : ContDiffAt ℝ 2 g2 z₀ :=
    ((Real.contDiffAt_log.mpr (ne_of_gt (fsWeight_pos z₀))).comp z₀
      contDiff_fsWeight.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hev_eq : (fun v : ComplexSpace 1 => Real.log (Complex.normSq (h (v 0)) * fsWeight (v 0)))
      =ᶠ[𝓝 v₀] (fun v : ComplexSpace 1 => (g1 + g2) (v 0)) := by
    filter_upwards [ev0.continuous.continuousAt.preimage_mem_nhds hWnhds] with v hv
    exact Real.log_mul (ne_of_gt (Complex.normSq_pos.mpr (hneW (v 0) hv)))
      (ne_of_gt (fsWeight_pos (v 0)))
  have hwh_congr : (wirtingerHessian 1
      (fun v => Real.log (Complex.normSq (h (v 0)) * fsWeight (v 0))) v₀) 0 0 =
      (wirtingerHessian 1 (fun v => (g1 + g2) (v 0)) v₀) 0 0 := by
    have hfd_eq : ∀ w, (fun v => fderiv ℝ
        (fun u => Real.log (Complex.normSq (h (u 0)) * fsWeight (u 0))) v w) =ᶠ[𝓝 v₀]
        (fun v => fderiv ℝ (fun u => (g1 + g2) (u 0)) v w) := fun w =>
      hev_eq.eventuallyEq_nhds.mono fun v hv => by dsimp only; rw [hv.fderiv_eq]
    simp only [wirtingerHessian, (hfd_eq _).fderiv_eq]
  rw [hwh_congr, hwh_of_c2 (g1 + g2) (hg1_c2.add hg2_c2)]
  -- Step A: Compute first and second derivatives of `g1(z) = log (normSq (h z))`:
  -- For `z ∈ W`, `fderiv ℝ g1 z w = 2 * ((h' z * w) / h z).re = 2 * Re(h'(z)/h(z) * w)`!
  let q : ℂ → ℂ := fun z => deriv h z / h z
  have hderiv_diff : DifferentiableAt ℂ (deriv h) z₀ :=
    ((hdiffW.deriv hWopen).differentiableAt hWnhds)
  have hq_diff : DifferentiableAt ℂ q z₀ :=
    hderiv_diff.div (hdiffW.differentiableAt hWnhds) (hneW z₀ hv₀W)
  have hfg1 : ∀ (w : ℂ), (fun z => fderiv ℝ g1 z w) =ᶠ[𝓝 z₀] (fun z => 2 * (q z * w).re) := by
    intro w
    filter_upwards [hWnhds] with z hz
    have hdz : HasDerivAt h (deriv h z) z := (hdiffW.differentiableAt (hWopen.mem_nhds hz)).hasDerivAt
    have hfd_h : HasFDerivAt h ((deriv h z) • ContinuousLinearMap.id ℂ ℂ) z := by
      refine hdz.hasFDerivAt.congr_fderiv ?_; ext; simp [mul_comm]
    have hfd_hr : HasFDerivAt h
        (((deriv h z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z :=
      hfd_h.restrictScalars ℝ
    have hfd_nsq : HasFDerivAt Complex.normSq
        (2 • ((h z).re • Complex.reCLM + (h z).im • Complex.imCLM)) (h z) := by
      have h1 : HasFDerivAt (fun c : ℂ => c.re * c.re + c.im * c.im)
          (((h z).re • Complex.reCLM + (h z).re • Complex.reCLM) +
            ((h z).im • Complex.imCLM + (h z).im • Complex.imCLM)) (h z) :=
        (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
          (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
      have heq : (Complex.normSq : ℂ → ℝ) = fun c => c.re * c.re + c.im * c.im := by
        ext c; exact Complex.normSq_apply c
      rw [heq]; refine h1.congr_fderiv ?_; ext c; simp; ring
    have hpos : Complex.normSq (h z) ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr (hneW z hz))
    have hlog := (Real.hasDerivAt_log hpos).comp_hasFDerivAt z (hfd_nsq.comp z hfd_hr)
    change fderiv ℝ (Real.log ∘ Complex.normSq ∘ h) z w = _
    rw [hlog.fderiv]
    have hlhs : ((Complex.normSq (h z))⁻¹ •
        ((2 • ((h z).re • Complex.reCLM + (h z).im • Complex.imCLM)).comp
          ((deriv h z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ))) w =
        (Complex.normSq (h z))⁻¹ *
          (2 * ((h z).re * (deriv h z * w).re + (h z).im * (deriv h z * w).im)) := by
      simp [smul_eq_mul]; ring
    rw [hlhs]
    have hrhs : q z * w = (deriv h z * w) / h z := div_mul_eq_mul_div _ _ _
    rw [hrhs, Complex.div_re, Complex.mul_re, Complex.mul_im]; field_simp [hpos]
  have hlap_g1 : fderiv ℝ (fun z => fderiv ℝ g1 z 1) z₀ 1 +
      fderiv ℝ (fun z => fderiv ℝ g1 z Complex.I) z₀ Complex.I = 0 := by
    rw [(hfg1 1).fderiv_eq, (hfg1 Complex.I).fderiv_eq]
    have hq' : HasFDerivAt q ((deriv q z₀ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z₀ := by
      refine hq_diff.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.congr_fderiv ?_
      ext u; simp [mul_comm]
    have h1 : HasFDerivAt (fun z => 2 * (q z * 1).re)
        ((2 : ℝ) • (Complex.reCLM.comp ((deriv q z₀ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)))
        z₀ := by
      have heq1 : (fun z => 2 * (q z * 1).re) = fun z => (2 : ℝ) * (Complex.reCLM ∘ q) z := by
        ext z; simp
      rw [heq1]; exact (Complex.reCLM.hasFDerivAt.comp z₀ hq').const_mul (2 : ℝ)
    let hmulI : ℂ →L[ℝ] ℂ :=
      (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    have h2 : HasFDerivAt (fun z => 2 * (q z * Complex.I).re)
        ((2 : ℝ) • (Complex.reCLM.comp (hmulI.comp
          ((deriv q z₀ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)))) z₀ := by
      have : (fun z => 2 * (q z * Complex.I).re) =
          fun z => (2 : ℝ) * (Complex.reCLM ∘ hmulI ∘ q) z := by
        ext z; simp [hmulI, mul_comm]
      rw [this]
      exact (Complex.reCLM.hasFDerivAt.comp z₀ (hmulI.hasFDerivAt.comp z₀ hq')).const_mul (2 : ℝ)
    rw [h1.fderiv, h2.fderiv]
    change 2 * (deriv q z₀ * 1).re + 2 * (Complex.I * (deriv q z₀ * Complex.I)).re = 0
    simp only [mul_one, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    ring
  -- Step B: Compute Laplacian of `g2(z) = log (((1 + ‖z‖²)^2)⁻¹) = -2 * log (1 + x² + y²)` = `-8 * fsWeight z₀`!
  have hfg2 : ∀ (w : ℂ), ∀ z : ℂ,
      fderiv ℝ g2 z w = (-4) * (z.re * w.re + z.im * w.im) * (1 + Complex.normSq z)⁻¹ := by
    intro w z
    have hden : 1 + Complex.normSq z ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z))
    have hg2_eq : g2 = fun c : ℂ => (-2 : ℝ) * Real.log (1 + (c.re * c.re + c.im * c.im)) := by
      ext c
      have hp : 0 < 1 + Complex.normSq c :=
        add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg c)
      simp only [g2, fsWeight, Complex.sq_norm, Real.log_inv, Real.log_pow, Complex.normSq_apply]
      ring
    have hq_fd : HasFDerivAt (fun c : ℂ => 1 + (c.re * c.re + c.im * c.im))
        (2 • (z.re • Complex.reCLM + z.im • Complex.imCLM)) z := by
      have h0 := (hasFDerivAt_const (1 : ℝ) z).add
        ((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
          (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt))
      refine h0.congr_fderiv ?_; ext c; simp; ring
    have hden' : 1 + (z.re * z.re + z.im * z.im) ≠ 0 := by
      rwa [← Complex.normSq_apply]
    have hlog := ((Real.hasDerivAt_log hden').comp_hasFDerivAt z hq_fd).const_mul (-2 : ℝ)
    have hfg2_eq : fderiv ℝ g2 z = _ := hg2_eq ▸ hlog.fderiv
    rw [hfg2_eq]
    simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Complex.normSq_apply]; ring
  have hlap_g2 : fderiv ℝ (fun z => fderiv ℝ g2 z 1) z₀ 1 +
      fderiv ℝ (fun z => fderiv ℝ g2 z Complex.I) z₀ Complex.I = -8 * fsWeight z₀ := by
    have hden : 1 + (z₀.re * z₀.re + z₀.im * z₀.im) ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
    have hq_fd : HasFDerivAt (fun c : ℂ => 1 + (c.re * c.re + c.im * c.im))
        (2 • (z₀.re • Complex.reCLM + z₀.im • Complex.imCLM)) z₀ := by
      have h0 := (hasFDerivAt_const (1 : ℝ) z₀).add
        ((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
          (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt))
      refine h0.congr_fderiv ?_; ext c; simp; ring
    have hinv_fd : HasFDerivAt (fun c : ℂ => (1 + Complex.normSq c)⁻¹)
        (-((1 + (z₀.re * z₀.re + z₀.im * z₀.im)) ^ 2)⁻¹ •
          (2 • (z₀.re • Complex.reCLM + z₀.im • Complex.imCLM))) z₀ := by
      have heq : (fun c : ℂ => (1 + Complex.normSq c)⁻¹) =
          fun c : ℂ => (1 + (c.re * c.re + c.im * c.im))⁻¹ := by
        ext c; rw [Complex.normSq_apply]
      rw [heq]
      have h0 := (hasDerivAt_inv hden).comp_hasFDerivAt z₀ hq_fd
      refine h0.congr_fderiv ?_; ext c; rfl
    have hd1 : fderiv ℝ (fun z => fderiv ℝ g2 z 1) z₀ 1 =
        (-4) * (1 + Complex.normSq z₀ - 2 * z₀.re ^ 2) * fsWeight z₀ := by
      have he1 : (fun z => fderiv ℝ g2 z 1) =
          fun z => ((-4 : ℝ) * z.re) * (1 + Complex.normSq z)⁻¹ := by
        ext z; rw [hfg2 1 z]; simp
      rw [he1]
      have hf := ((Complex.reCLM.hasFDerivAt (x := z₀)).const_mul (-4 : ℝ)).mul hinv_fd
      change fderiv ℝ ((fun z => (-4 : ℝ) * Complex.reCLM z) * (fun z => (1 + Complex.normSq z)⁻¹))
        z₀ 1 = _
      rw [hf.fderiv]
      simp only [fsWeight, Complex.sq_norm, Complex.normSq_apply, add_apply,
        smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im,
        smul_eq_mul]
      field_simp [hden]; ring
    have hd2 : fderiv ℝ (fun z => fderiv ℝ g2 z Complex.I) z₀ Complex.I =
        (-4) * (1 + Complex.normSq z₀ - 2 * z₀.im ^ 2) * fsWeight z₀ := by
      have he2 : (fun z => fderiv ℝ g2 z Complex.I) =
          fun z => ((-4 : ℝ) * z.im) * (1 + Complex.normSq z)⁻¹ := by
        ext z; rw [hfg2 Complex.I z]; simp
      rw [he2]
      have hf := ((Complex.imCLM.hasFDerivAt (x := z₀)).const_mul (-4 : ℝ)).mul hinv_fd
      change fderiv ℝ ((fun z => (-4 : ℝ) * Complex.imCLM z) * (fun z => (1 + Complex.normSq z)⁻¹))
        z₀ Complex.I = _
      rw [hf.fderiv]
      simp only [fsWeight, Complex.sq_norm, Complex.normSq_apply, add_apply,
        smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re, Complex.I_im,
        smul_eq_mul]
      field_simp [hden]; ring
    rw [hd1, hd2, Complex.normSq_apply]; ring
  -- Combine `g1 + g2`!
  have hadd_fd : ∀ w : ℂ, fderiv ℝ (fun z => fderiv ℝ (g1 + g2) z w) z₀ w =
      fderiv ℝ (fun z => fderiv ℝ g1 z w) z₀ w + fderiv ℝ (fun z => fderiv ℝ g2 z w) z₀ w := by
    intro w
    have hev : (fun z => fderiv ℝ (g1 + g2) z w) =ᶠ[𝓝 z₀]
        (fun z => fderiv ℝ g1 z w) + (fun z => fderiv ℝ g2 z w) := by
      filter_upwards [hg1_c2.eventually (by simp), hg2_c2.eventually (by simp)]
        with z (hd1 : ContDiffAt ℝ 2 g1 z) (hd2 : ContDiffAt ℝ 2 g2 z)
      change fderiv ℝ (g1 + g2) z w = fderiv ℝ g1 z w + fderiv ℝ g2 z w
      rw [fderiv_add (hd1.differentiableAt (by simp)) (hd2.differentiableAt (by simp)),
        add_apply]
    have hdiff_i : ∀ (g : ℂ → ℝ), ContDiffAt ℝ 2 g z₀ →
        DifferentiableAt ℝ (fun z => fderiv ℝ g z w) z₀ := fun g hg =>
      ((ContinuousLinearMap.apply ℝ ℝ w).contDiff.contDiffAt.comp z₀
        (hg.fderiv_right (by norm_num))).differentiableAt one_ne_zero
    rw [hev.fderiv_eq, fderiv_add (hdiff_i g1 hg1_c2) (hdiff_i g2 hg2_c2),
      add_apply]
  rw [hadd_fd 1, hadd_fd Complex.I]
  have hsum : (fderiv ℝ (fun z => fderiv ℝ g1 z 1) z₀ 1 +
      fderiv ℝ (fun z => fderiv ℝ g2 z 1) z₀ 1) +
      (fderiv ℝ (fun z => fderiv ℝ g1 z Complex.I) z₀ Complex.I +
      fderiv ℝ (fun z => fderiv ℝ g2 z Complex.I) z₀ Complex.I) = -8 * fsWeight z₀ := by
    linarith [hlap_g1, hlap_g2]
  rw [hsum]; push_cast; ring

/-- The constant function `2 / π` is the exact `ω_FS`-contracted first Chern density of
`(𝒪_{ℂℙ¹}(2), hermO2)`. -/
lemma isChernDensity_o2 :
    IsChernDensity 1 gFS (lineCP1 2) hermO2 1 ∅ (fun _ => (⊤ : Submodule ℂ (ComplexSpace 1))) (fun _ => 2 / Real.pi) := by
  have hcase : ∀ (a : Fin 2) (U : Set CP1) (fr : Fin 1 → ∀ x, (lineCP1 2).Fiber x),
      IsOpen U → U ⊆ (cp1Chart a).source →
      IsHolSectionOn (lineCP1 2) U (fr 0) →
      (∀ x ∈ U, fr 0 x ≠ (0 : ComplexSpace 1)) →
      ∀ x ∈ U, (2 : ℝ) / Real.pi = -(1 / Real.pi) *
        ((chartGram 1 gFS (cp1Chart a) (cp1Chart a x))⁻¹ *
          wirtingerHessian 1
            (fun z => Real.log ((Matrix.of fun i j : Fin 1 =>
              hermO2.herm ((cp1Chart a).symm z) (fr i ((cp1Chart a).symm z))
                (fr j ((cp1Chart a).symm z))).det.re))
            (cp1Chart a x)).trace.re := by
    intro a U fr hU hUsub hfr hne x hx
    rw [isHolSectionOn_lineCP1_iff _ U hU] at hfr
    let h : ℂ → ℂ := fun w => secCoord 2 a (fr 0) ((cp1Chart a).symm (fun _ => w))
    let W : Set ℂ := { w : ℂ | (cp1Chart a).symm (fun _ => w) ∈ U }
    have hsymm_cmd : ContMDiff (complexModel 1) (complexModel 1) ∞ (cp1Chart a).symm := by
      fin_cases a
      · exact contMDiff_chart0_symm
      · exact contMDiff_chart1_symm
    have hWopen : IsOpen W :=
      hU.preimage (hsymm_cmd.continuous.comp (continuous_pi fun _ => continuous_id))
    have hxW : cp1Chart a x 0 ∈ W := by
      change (cp1Chart a).symm (fun _ => cp1Chart a x 0) ∈ U
      have : (fun _ : Fin 1 => cp1Chart a x 0) = cp1Chart a x :=
        funext fun i => by rw [Subsingleton.elim i 0]
      rw [this, (cp1Chart a).left_inv (hUsub hx)]; exact hx
    have hdiffW : DifferentiableOn ℂ h W := by
      have hinc : ContMDiff 𝓘(ℂ, ℂ) (complexModel 1) ∞ (fun w : ℂ => (fun _ : Fin 1 => w)) :=
        (contDiff_pi.mpr fun _ => contDiff_id).contMDiff
      have hmaps : MapsTo (fun w : ℂ => (cp1Chart a).symm (fun _ => w)) W
          (U ∩ (cp1Chart a).source) := fun w hw =>
        ⟨hw, (cp1Chart a).map_target (by rw [cp1Chart_target]; trivial)⟩
      have hcmd : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ h W :=
        (hfr a).comp (hsymm_cmd.comp hinc).contMDiffOn hmaps
      exact hcmd.contDiffOn.differentiableOn smooth_ne_zero
    have hneW : ∀ w ∈ W, h w ≠ 0 := by
      intro w hw
      have hp : (cp1Chart a).symm (fun _ => w) ∈ (cp1Chart a).source :=
        (cp1Chart a).map_target (by rw [cp1Chart_target]; trivial)
      have hts := transScalar_ne_zero 2 (idxCP1 ((cp1Chart a).symm (fun _ => w))) a _
        (mem_cp1Chart_idx _) hp
      have hs0 : (fr 0 ((cp1Chart a).symm (fun _ => w))) 0 ≠ 0 := fun h0 =>
        hne _ hw (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)
      exact mul_ne_zero hts hs0
    have hdet_eq : ∀ z : ComplexSpace 1,
        (Matrix.of fun i j : Fin 1 =>
          hermO2.herm ((cp1Chart a).symm z) (fr i ((cp1Chart a).symm z))
            (fr j ((cp1Chart a).symm z))).det.re =
        Complex.normSq (h (z 0)) * fsWeight (z 0) := by
      intro z
      simp only [Matrix.det_fin_one, Matrix.of_apply]
      have heta : (fun _ : Fin 1 => z 0) = z := funext fun i => by rw [Subsingleton.elim i 0]
      let p := (cp1Chart a).symm z
      have hp : p ∈ (cp1Chart a).source :=
        (cp1Chart a).map_target (by rw [cp1Chart_target]; trivial)
      have hcz : cp1Chart a p 0 = z 0 :=
        congrFun ((cp1Chart a).right_inv (by rw [cp1Chart_target]; trivial)) 0
      dsimp only [h, secCoord]
      rw [heta]
      change (((fsWeight (cp1Chart (idxCP1 p) p 0) : ℝ) : ℂ) *
        ((fr 0 p) 0 * starRingEnd ℂ ((fr 0 p) 0))).re =
        Complex.normSq (transScalar 2 (idxCP1 p) a p * (fr 0 p) 0) * fsWeight (z 0)
      simp only [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, map_mul]
      fin_cases a
      · have hidx : idxCP1 p = 0 := if_neg hp
        dsimp only [Fin.zero_eta, cp1Chart] at hcz ⊢
        rw [hidx, transScalar_self, map_one, one_mul]; dsimp only [cp1Chart]; rw [hcz, mul_comm]
      · dsimp only [Fin.mk_one, cp1Chart] at hp hcz ⊢
        rcases cp1_cases p with hpi | ⟨w, hw⟩
        · have hidx : idxCP1 infty = 1 := if_pos rfl
          rw [hpi, hidx, transScalar_self, map_one, one_mul]
          dsimp only [cp1Chart]; rw [← hpi, hcz, mul_comm]
        · have hw0 : w ≠ 0 := fun h0 => by rw [chart1_source] at hp; exact hp (hw.trans (h0 ▸ rfl))
          have hidx : idxCP1 (ofC w) = 0 := if_neg (ofC_ne_infty w)
          rw [hw, hidx, transScalar_01]; dsimp only [cp1Chart]
          have hcw : chart1 (ofC w) 0 = w⁻¹ := by rw [chart1_ofC_ne hw0]
          have hz_eq : z 0 = w⁻¹ := hcz.symm.trans (hw ▸ hcw)
          rw [chart0_ofC, hz_eq, Complex.normSq_eq_norm_sq (w ^ (-2 : ℤ)), zpow_neg, zpow_two]
          calc fsWeight w * Complex.normSq ((fr 0 (ofC w)) 0)
              = (fsWeight w⁻¹ * ‖(w ^ 2)⁻¹‖ ^ 2) *
                Complex.normSq ((fr 0 (ofC w)) 0) := by rw [fsWeight_inv_eq hw0]
            _ = _ := by ring
    simp_rw [hdet_eq]
    have hwh := wirtingerHessian_log_hol_fsWeight (v₀ := cp1Chart a x)
      ⟨W, hWopen, hxW, hdiffW, hneW⟩
    have hgram00 : chartGram 1 gFS (cp1Chart a) (cp1Chart a x) 0 0 =
        ((fsWeight (cp1Chart a x 0) : ℝ) : ℂ) := by
      refine (fsHerm_chart_symm (cp1Chart a) (cp1Chart_mem_atlas a) (cp1Chart a x)
        (Pi.single 0 1) (Pi.single 0 1)).trans ?_
      have : (Pi.single 0 (1 : ℂ) : ComplexSpace 1) 0 = 1 := rfl
      rw [this]; simp
    have hinv00 : (chartGram 1 gFS (cp1Chart a) (cp1Chart a x))⁻¹ 0 0 =
        (((fsWeight (cp1Chart a x 0))⁻¹ : ℝ) : ℂ) := by
      rw [Matrix.inv_def, Matrix.det_fin_one, hgram00]
      simp [Matrix.adjugate_fin_one, Complex.ofReal_inv]
    simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, hinv00, hwh, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hpos : fsWeight (cp1Chart a x 0) ≠ 0 := ne_of_gt (fsWeight_pos _)
    field_simp [hpos, Real.pi_ne_zero]
  rintro e (rfl | rfl) U fr hU hUsub hfr hlin x hx
  · exact hcase 0 U fr hU (fun y hy => (hUsub hy).1) (hfr 0)
      (fun y hy => by let _ := (lineCP1 2).addCommGroup; let _ := (lineCP1 2).module; exact (hlin y hy).1.ne_zero 0) x hx
  · exact hcase 1 U fr hU (fun y hy => (hUsub hy).1) (hfr 0)
      (fun y hy => by let _ := (lineCP1 2).addCommGroup; let _ := (lineCP1 2).module; exact (hlin y hy).1.ne_zero 0) x hx

/-- `lineCP1 2 = 𝒪_{ℂℙ¹}(2)` is `μ_{ω_FS}`-stable on `(CP1, gFS)`. -/
lemma isSlopeStable_o2 : IsSlopeStable 1 CP1 gFS 1 (lineCP1 2) :=
  ⟨Nat.one_pos, muFS, hermO2, fun _ => 2 / Real.pi, isKahlerVolume_muFS, isChernDensity_o2,
    fun _ hs0 hs1 => (by omega)⟩

/-- `E = lineProd 1 2 = 𝒪(1, 2)` is `π`-stable along `π = Prod.fst : (CP1Prod, gProd) → CP1`. -/
lemma isPiStable_o12 : IsPiStable 2 gProd (Prod.fst : CP1Prod → CP1) 1 (lineProd 1 2) := by
  dsimp only [IsPiStable, HasSlopeStableFiber, Nat.reduceSub]
  refine ⟨Nat.one_pos, ∅, fun b _ => ⟨?_, ?_⟩⟩
  · intro x _ w
    let w' : ComplexSpace 1 := w
    refine ⟨![w' 0, 0], ?_⟩
    exact (mfderiv_fst x ![w' 0, 0]).trans (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  · refine ⟨CP1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      fun q => (b, q), gFS, lineCP1 2, contMDiff_fiberIncl b,
      fun _ _ h => (Prod.mk.inj h).2, ?_, ?_, ?_, isPullback_fiber b 1 2, isSlopeStable_o2⟩
    · ext ⟨p, q⟩; simp [eq_comm]
    · intro y u₁ u₂ h
      funext i; rw [Subsingleton.elim i 0]
      have := congrFun h 1
      rwa [mfderiv_fiberIncl, mfderiv_fiberIncl, Matrix.cons_val_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val_fin_one] at this
    · intro y u v
      rw [mfderiv_fiberIncl, mfderiv_fiberIncl]
      change fsHerm y u v = fsHerm b 0 0 + fsHerm y (fun _ => u 0) (fun _ => v 0)
      have hu : (fun _ : Fin 1 => u 0) = u := funext fun i => by rw [Subsingleton.elim i 0]
      have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hu, hv]; change _ = ((fsWeight _) : ℂ) * (0 * starRingEnd ℂ 0) + fsHerm y u v; simp

/-! ### Part 5: Direct image `π_*(𝒪(1, 0)) ≅ 𝒪(1)` and double dual `𝒪(1)** ≅ 𝒪(1)` -/

lemma isHolSectionOn_zero (m : ℤ) (U : Set CP1) (hU : IsOpen U) :
    IsHolSectionOn (lineCP1 m) U (fun _ : CP1 => (fun _ : Fin 1 => (0 : ℂ))) := by
  refine (isHolSectionOn_lineCP1_iff m U hU _).mpr fun i => ?_
  exact (contMDiffOn_const (c := (0 : ℂ))).congr fun p _ => by simp [secCoord]

lemma isHolSectionOn_add (m : ℤ) (U : Set CP1) (hU : IsOpen U)
    {s₁ s₂ : ∀ p, (lineCP1 m).Fiber p}
    (h₁ : IsHolSectionOn (lineCP1 m) U s₁) (h₂ : IsHolSectionOn (lineCP1 m) U s₂) :
    IsHolSectionOn (lineCP1 m) U (fun p _ => s₁ p 0 + s₂ p 0) := by
  rw [isHolSectionOn_lineCP1_iff m U hU] at h₁ h₂
  refine (isHolSectionOn_lineCP1_iff m U hU _).mpr fun i => ?_
  exact ((h₁ i).add (h₂ i)).congr fun p _ => by
    show secCoord m i (fun q _ => s₁ q 0 + s₂ q 0) p = secCoord m i s₁ p + secCoord m i s₂ p
    simp [secCoord, mul_add]

lemma isHolSectionOn_smul (m : ℤ) (U : Set CP1) (hU : IsOpen U)
    {g : CP1 → ℂ} (hg : ContMDiffOn (complexModel 1) 𝓘(ℂ, ℂ) ∞ g U)
    {s : ∀ p, (lineCP1 m).Fiber p} (hs : IsHolSectionOn (lineCP1 m) U s) :
    IsHolSectionOn (lineCP1 m) U (fun p _ => g p * s p 0) := by
  rw [isHolSectionOn_lineCP1_iff m U hU] at hs
  refine (isHolSectionOn_lineCP1_iff m U hU _).mpr fun i => ?_
  exact ((hg.mono inter_subset_left).mul (hs i)).congr fun p _ => by
    show secCoord m i (fun q _ => g q * s q 0) p = g p * secCoord m i s p
    simp only [secCoord]; ring

/-- The sheaf `𝒪_{ℂℙ¹}(1)` of holomorphic sections of `lineCP1 1` as an `OModule CP1`. -/
noncomputable def o1Mod : OModule CP1 where
  Sec U := HolSec (lineCP1 1) U.1
  zero U := ⟨fun _ _ => 0, ⟨fun _ _ => 0, isHolSectionOn_zero 1 U.1 U.2, fun _ => rfl⟩⟩
  add U s₁ s₂ := ⟨fun y _ => s₁.1 y 0 + s₂.1 y 0,
    Exists.elim s₁.2 fun t₁ h₁ => Exists.elim s₂.2 fun t₂ h₂ =>
      ⟨fun p _ => t₁ p 0 + t₂ p 0, isHolSectionOn_add 1 U.1 U.2 h₁.1 h₂.1,
        fun y => funext fun _ => congrArg₂ (· + ·) (congrFun (h₁.2 y) 0) (congrFun (h₂.2 y) 0)⟩⟩
  smul U f s := ⟨fun y _ => f.1 y * s.1 y 0,
    Exists.elim f.2 fun g hg => Exists.elim s.2 fun t ht =>
      ⟨fun p _ => g p * t p 0, isHolSectionOn_smul 1 U.1 U.2 hg.1 ht.1,
        fun y => funext fun _ => congrArg₂ (· * ·) (hg.2 y) (congrFun (ht.2 y) 0)⟩⟩
  res h s := ⟨fun y => s.1 ⟨y.1, h y.2⟩,
    Exists.elim s.2 fun t ht => ⟨t, by let _ := (lineCP1 1).topFiber; let _ := (lineCP1 1).topTotal; let _ := (lineCP1 1).fiberBundle; exact ht.1.mono h, fun y => ht.2 ⟨y.1, h y.2⟩⟩⟩

/-- Direct image isomorphism `π_*(𝒪(1, 0)) ≅ 𝒪_{ℂℙ¹}(1)` by fiberwise constancy on `ℂℙ¹`. -/
lemma isPushforward_o10 :
    IsPushforwardOModule 2 1 (Prod.fst : CP1Prod → CP1) (lineProd 1 0) o1Mod := by
  have hpull : ∀ (U : TopologicalSpace.Opens CP1) (t : ∀ p, (lineCP1 1).Fiber p),
      IsHolSectionOn (lineCP1 1) U.1 t →
      IsHolSectionOn (lineProd 1 0) ((Prod.fst : CP1Prod → CP1) ⁻¹' U.1) (fun x => t x.1) := by
    intro U t ht
    rw [isHolSectionOn_lineCP1_iff 1 U.1 U.2] at ht
    refine (isHolSectionOn_lineProd_iff 1 0 _ (U.2.preimage continuous_fst) _).mpr fun ij => ?_
    refine ((ht ij.1).comp contMDiff_fst.contMDiffOn (fun _ hx => ⟨hx.1, hx.2.1⟩)).congr
      fun x _ => ?_
    have h0 : transScalar 0 (idxCP1 x.2) ij.2 x.2 = 1 := by simp [transScalar]
    show secProdCoord 1 0 ij (fun y => t y.1) x = secCoord 1 ij.1 t x.1
    unfold secProdCoord secCoord; rw [h0, mul_one]
  have hslice : ∀ (U : TopologicalSpace.Opens CP1) (τ : ∀ x, (lineProd 1 0).Fiber x),
      IsHolSectionOn (lineProd 1 0) ((Prod.fst : CP1Prod → CP1) ⁻¹' U.1) τ →
      IsHolSectionOn (lineCP1 1) U.1 (fun b => τ (b, ofC 0)) := by
    intro U τ hτ
    rw [isHolSectionOn_lineProd_iff 1 0 _ (U.2.preimage continuous_fst)] at hτ
    refine (isHolSectionOn_lineCP1_iff 1 U.1 U.2 _).mpr fun i => ?_
    have hsec : ContMDiff (complexModel 1) (complexModel 2) ∞ (fun b : CP1 => (b, ofC 0)) := by
      intro b
      rw [contMDiffAt_iff]
      refine ⟨(Continuous.prodMk_left (ofC 0)).continuousAt, ?_⟩
      have heq : (extChartAt (complexModel 2) (b, ofC 0) ∘ (fun y => (y, ofC 0)) ∘
          (extChartAt (complexModel 1) b).symm) =
          fun v : ComplexSpace 1 => ![v 0, cp1Chart (idxCP1 (ofC 0)) (ofC 0) 0] := by
        ext v k; fin_cases k
        · simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
            OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm, id_eq, chartAt_eq_cp1Chart]
          exact congrFun ((cp1Chart (idxCP1 b)).right_inv (by rw [cp1Chart_target]; trivial)) 0
        · rfl
      rw [heq]
      refine (contDiff_pi.mpr fun k => ?_).contDiffAt.contDiffWithinAt
      fin_cases k
      · exact contDiff_apply ℂ ℂ (0 : Fin 1)
      · exact contDiff_const
    refine ((hτ (i, 0)).comp hsec.contMDiffOn
      (fun b hb => ⟨hb.1, hb.2, ofC_ne_infty 0⟩)).congr fun b _ => ?_
    have hidx0 : idxCP1 (ofC 0) = 0 := if_neg (ofC_ne_infty 0)
    show secCoord 1 i (fun y => τ (y, ofC 0)) b = secProdCoord 1 0 (i, 0) τ (b, ofC 0)
    unfold secCoord secProdCoord; dsimp only; rw [hidx0, transScalar_self, mul_one]
  have hconst : ∀ (U : TopologicalSpace.Opens CP1) (τ : ∀ x, (lineProd 1 0).Fiber x),
      IsHolSectionOn (lineProd 1 0) ((Prod.fst : CP1Prod → CP1) ⁻¹' U.1) τ →
      ∀ b ∈ U.1, ∀ q : CP1, τ (b, q) = τ (b, ofC 0) := by
    intro U τ hτ b hb q
    rw [isHolSectionOn_lineProd_iff 1 0 _ (U.2.preimage continuous_fst)] at hτ
    let g : CP1 → ℂ := fun y => τ (b, y) 0
    have hmd : MDifferentiable (complexModel 1) 𝓘(ℂ, ℂ) g := by
      intro y
      let ij : Fin 2 × Fin 2 := (idxCP1 b, idxCP1 y)
      have hopen : IsOpen (((Prod.fst : CP1Prod → CP1) ⁻¹' U.1) ∩
          ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source)) :=
        (U.2.preimage continuous_fst).inter
          ((cp1Chart ij.1).open_source.prod (cp1Chart ij.2).open_source)
      have hmem : (b, y) ∈ ((Prod.fst : CP1Prod → CP1) ⁻¹' U.1) ∩
          ((cp1Chart ij.1).source ×ˢ (cp1Chart ij.2).source) :=
        ⟨hb, mem_cp1Chart_idx b, mem_cp1Chart_idx y⟩
      have h1 : ContMDiffAt (complexModel 1) 𝓘(ℂ, ℂ) ∞
          (fun y' => secProdCoord 1 0 ij τ (b, y')) y :=
        ((hτ ij).contMDiffAt (hopen.mem_nhds hmem)).comp y (contMDiff_fiberIncl b).contMDiffAt
      have heq : (fun y' => secProdCoord 1 0 ij τ (b, y')) = g := by
        ext y'
        have h0 : transScalar 0 (idxCP1 y') ij.2 y' = 1 := by simp [transScalar]
        simp only [secProdCoord, ij, transScalar_self, h0, mul_one, one_mul, g]
      rw [heq] at h1
      exact h1.mdifferentiableAt smooth_ne_zero
    obtain ⟨c, hc⟩ := hmd.exists_eq_const_of_compactSpace
    funext k; rw [Subsingleton.elim k 0]
    exact (congrFun hc q).trans (congrFun hc (ofC 0)).symm
  let equivU : ∀ U : TopologicalSpace.Opens CP1,
      o1Mod.Sec U ≃ HolSec (lineProd 1 0) ((Prod.fst : CP1Prod → CP1) ⁻¹' U.1) := fun U =>
    { toFun := fun (s : HolSec (lineCP1 1) U.1) => ⟨fun x => s.1 ⟨x.1.1, x.2⟩,
        Exists.elim s.2 fun t ht =>
          ⟨fun x => t x.1, hpull U t ht.1, fun x => ht.2 ⟨x.1.1, x.2⟩⟩⟩
      invFun := fun σ => (⟨fun y => σ.1 ⟨(y.1, ofC 0), y.2⟩,
        Exists.elim σ.2 fun τ hτ =>
          ⟨fun b => τ (b, ofC 0), hslice U τ hτ.1, fun y => hτ.2 ⟨(y.1, ofC 0), y.2⟩⟩⟩ : HolSec (lineCP1 1) U.1)
      left_inv := fun _ => Subtype.ext (funext fun _ => rfl)
      right_inv := fun σ => Subtype.ext (funext fun x => by
        rcases σ.2 with ⟨τ, hτ, hστ⟩
        dsimp only
        rw [hστ ⟨(x.1.1, ofC 0), x.2⟩, hστ x, ← hconst U τ hτ x.1.1 x.2 x.1.2]) }
  exact ⟨equivU, fun _ _ => rfl,
    fun _ _ _ _ => funext fun k => by rw [Subsingleton.elim k 0]; rfl,
    fun _ _ _ _ => funext fun k => by rw [Subsingleton.elim k 0]; rfl,
    fun _ _ _ _ _ => rfl⟩

/-- Chart open subset `U ∩ (cp1Chart a).source` as a `TopologicalSpace.Opens CP1`. -/
noncomputable def chartOpen (U : TopologicalSpace.Opens CP1) (a : Fin 2) :
    TopologicalSpace.Opens CP1 :=
  ⟨U.1 ∩ (cp1Chart a).source, U.2.inter (cp1Chart a).open_source⟩

/-- Nowhere-vanishing local holomorphic frame `e_a` of `o1Mod` on `U ∩ (cp1Chart a).source`. -/
noncomputable def o1Frame (U : TopologicalSpace.Opens CP1) (a : Fin 2) :
    HolSec (lineCP1 1) (chartOpen U a).1 :=
  let t : ∀ p, (lineCP1 1).Fiber p := fun p _ => transScalar 1 a (idxCP1 p) p
  ⟨fun y => t y.1, ⟨t, by
    rw [isHolSectionOn_lineCP1_iff 1 (chartOpen U a).1 (chartOpen U a).2]
    intro i
    have hsub : (chartOpen U a).1 ∩ (cp1Chart i).source ⊆
        (cp1Chart a).source ∩ (cp1Chart i).source := fun _ hp => ⟨hp.1.2, hp.2⟩
    refine ((contMDiffOn_transScalar 1 a i).mono hsub).congr fun p hp => ?_
    show secCoord 1 i t p = transScalar 1 a i p
    exact transScalar_cocycle 1 a (idxCP1 p) i p hp.1.2 (mem_cp1Chart_idx p) hp.2,
    fun _ => rfl⟩⟩

/-- Dual local functional `e_a* ∈ (dualOModule o1Mod)(U ∩ (cp1Chart a).source)`. -/
noncomputable def o1DualFrame (U : TopologicalSpace.Opens CP1) (a : Fin 2) :
    (dualOModule o1Mod).Sec (chartOpen U a) where
  app V hV (s : HolSec (lineCP1 1) V.1) := ⟨fun y => transScalar 1 (idxCP1 y.1) a y.1 * s.1 y 0, by
    rcases s.2 with ⟨t, ht, hst⟩
    rw [isHolSectionOn_lineCP1_iff 1 V.1 V.2] at ht
    have hinter : V.1 ∩ (cp1Chart a).source = V.1 :=
      inter_eq_left.mpr fun p hp => (hV hp).2
    exact ⟨secCoord 1 a t, hinter ▸ ht a, fun y => by
      dsimp only [secCoord]; rw [hst y]⟩⟩
  map_zero _ _ := Subtype.ext (funext fun _ => mul_zero _)
  map_add _ _ (s₁ : HolSec (lineCP1 1) _) (s₂ : HolSec (lineCP1 1) _) := Subtype.ext (funext fun y => mul_add _ (s₁.1 y 0) (s₂.1 y 0))
  map_smul _ _ f (s : HolSec (lineCP1 1) _) := Subtype.ext (funext fun y => by
    show transScalar 1 (idxCP1 y.1) a y.1 * (f.1 y * s.1 y 0) =
      f.1 y * (transScalar 1 (idxCP1 y.1) a y.1 * s.1 y 0)
    ring)
  natural _ _ _ _ _ := Subtype.ext (funext fun _ => rfl)

lemma o1_frame_expand (U : TopologicalSpace.Opens CP1) (a : Fin 2)
    (W : TopologicalSpace.Opens CP1) (hW : W ≤ chartOpen U a) (s : HolSec (lineCP1 1) W.1) :
    s = o1Mod.smul W ((o1DualFrame U a).app W hW s) (o1Mod.res hW (o1Frame U a)) := by
  show s = (_ : HolSec (lineCP1 1) W.1)
  refine Subtype.ext (funext fun y => funext fun k => ?_)
  rw [Subsingleton.elim k 0]
  have hya : y.1 ∈ (cp1Chart a).source := (hW y.2).2
  have hc := transScalar_cocycle 1 a (idxCP1 y.1) a y.1 hya (mem_cp1Chart_idx y.1) hya
  rw [transScalar_self] at hc
  show s.1 y 0 = (transScalar 1 (idxCP1 y.1) a y.1 * s.1 y 0) * transScalar 1 a (idxCP1 y.1) y.1
  have : (transScalar 1 (idxCP1 y.1) a y.1 * s.1 y 0) * transScalar 1 a (idxCP1 y.1) y.1 =
      (transScalar 1 (idxCP1 y.1) a y.1 * transScalar 1 a (idxCP1 y.1) y.1) * s.1 y 0 := by ring
  rw [this, hc, one_mul]

lemma localOHom_ext {F G : OModule CP1} {U : TopologicalSpace.Opens CP1}
    {φ₁ φ₂ : LocalOHom F G U}
    (h : ∀ (V : TopologicalSpace.Opens CP1) (hV : V ≤ U) (s : F.Sec V),
      φ₁.app V hV s = φ₂.app V hV s) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; congr; funext V hV s; exact h V hV s

lemma o1_dual_expand (U : TopologicalSpace.Opens CP1) (a : Fin 2)
    (V : TopologicalSpace.Opens CP1) (hV : V ≤ chartOpen U a)
    (lam : (dualOModule o1Mod).Sec V) :
    lam = (dualOModule o1Mod).smul V (lam.app V le_rfl (o1Mod.res hV (o1Frame U a)))
      ((dualOModule o1Mod).res hV (o1DualFrame U a)) := by
  refine localOHom_ext fun W hWV s => Subtype.ext (funext fun y => ?_)
  have hexp := o1_frame_expand U a W (hWV.trans hV) s
  have h1 : (lam.app W hWV s).1 y =
      ((o1DualFrame U a).app W (hWV.trans hV) s).1 y *
        (lam.app W hWV (o1Mod.res (hWV.trans hV) (o1Frame U a))).1 y := by
    conv_lhs => rw [hexp]
    exact congrArg (fun g : HolFunc CP1 W => g.1 y) (lam.map_smul W hWV _ _)
  have hnat : (lam.app W hWV (o1Mod.res (hWV.trans hV) (o1Frame U a))).1 y =
      (lam.app V le_rfl (o1Mod.res hV (o1Frame U a))).1 ⟨y.1, hWV y.2⟩ :=
    (congrArg (fun g : HolFunc CP1 W => g.1 y)
      (lam.natural V W hWV le_rfl (o1Mod.res hV (o1Frame U a)))).symm
  exact (h1.trans (congrArg (_ * ·) hnat)).trans (mul_comm _ _)

/-- Canonical double-dual evaluation `𝒪(1)(U) → 𝒪(1)**(U)`. -/
noncomputable def o1Eval (U : TopologicalSpace.Opens CP1) (s : o1Mod.Sec U) :
    (doubleDualOModule o1Mod).Sec U where
  app V hVU lam := lam.app V le_rfl (o1Mod.res hVU s)
  map_zero _ _ := rfl
  map_add _ _ _ _ := rfl
  map_smul _ _ _ _ := rfl
  natural V W hWV hVU lam := lam.natural V W hWV le_rfl (o1Mod.res hVU s)

lemma o1Eval_bijective (U : TopologicalSpace.Opens CP1) : Function.Bijective (o1Eval U) := by
  have hUa : ∀ a : Fin 2, chartOpen U a ≤ U := fun _ _ hp => hp.1
  refine ⟨?_, ?_⟩
  · intro (s₁ : HolSec (lineCP1 1) U.1) (s₂ : HolSec (lineCP1 1) U.1) heq
    refine Subtype.ext (funext fun y => funext fun k => ?_)
    rw [Subsingleton.elim k 0]
    let a := idxCP1 y.1
    have hy : y.1 ∈ (chartOpen U a).1 := ⟨y.2, mem_cp1Chart_idx y.1⟩
    have hval := congrArg
      (fun Φ : (doubleDualOModule o1Mod).Sec U =>
        (Φ.app (chartOpen U a) (hUa a) (o1DualFrame U a)).1 ⟨y.1, hy⟩) heq
    simpa only [o1Eval, o1DualFrame, o1Mod, a, transScalar_self, one_mul] using hval
  · intro Φ
    let g : ∀ a : Fin 2, HolFunc CP1 (chartOpen U a) :=
      fun a => Φ.app (chartOpen U a) (hUa a) (o1DualFrame U a)
    -- Compatibility on `U ∩ chart0.source ∩ chart1.source`: `g 0 (ofC z) = z * g 1 (ofC z)`!
    let U01 : TopologicalSpace.Opens CP1 :=
      ⟨U.1 ∩ ((cp1Chart 0).source ∩ (cp1Chart 1).source),
        U.2.inter ((cp1Chart 0).open_source.inter (cp1Chart 1).open_source)⟩
    have h01_0 : U01 ≤ chartOpen U 0 := fun _ hp => ⟨hp.1, hp.2.1⟩
    have h01_1 : U01 ≤ chartOpen U 1 := fun _ hp => ⟨hp.1, hp.2.2⟩
    let zHol : HolFunc CP1 U01 := ⟨fun y => chart0 y.1 0,
      ⟨fun p => chart0 p 0,
        ((contDiff_apply ℂ ℂ (0 : Fin 1)).contMDiff.comp_contMDiffOn contMDiffOn_chart0).mono
          (fun _ hp => hp.2.1),
        fun _ => rfl⟩⟩
    have hdual01 : (dualOModule o1Mod).res h01_0 (o1DualFrame U 0) =
        (dualOModule o1Mod).smul U01 zHol ((dualOModule o1Mod).res h01_1 (o1DualFrame U 1)) := by
      refine localOHom_ext fun W hW (s : HolSec (lineCP1 1) W.1) => Subtype.ext (funext fun y => ?_)
      obtain ⟨z, hz, hyz⟩ := (mem_inter_charts_iff y.1).mp (hW y.2).2
      have hidx : idxCP1 y.1 = 0 := by rw [hyz]; exact if_neg (ofC_ne_infty z)
      show transScalar 1 (idxCP1 y.1) 0 y.1 * s.1 y 0 =
        chart0 y.1 0 * (transScalar 1 (idxCP1 y.1) 1 y.1 * s.1 y 0)
      rw [hidx, hyz, transScalar_self, one_mul, chart0_ofC, transScalar_01, zpow_neg_one,
        ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have hg01 : ∀ (z : ℂ) (hz : z ≠ 0) (hzU : ofC z ∈ U.1),
        (g 0).1 ⟨ofC z, hzU, ofC_ne_infty z⟩ =
          z * (g 1).1 ⟨ofC z, hzU, (mem_inter_charts_iff _).mpr ⟨z, hz, rfl⟩ |>.2⟩ := by
      intro z hz hzU
      have hmem01 : ofC z ∈ U01.1 := ⟨hzU, (mem_inter_charts_iff _).mpr ⟨z, hz, rfl⟩⟩
      have hn0 := congrArg (fun q : HolFunc CP1 U01 => q.1 ⟨ofC z, hmem01⟩)
        (Φ.natural (chartOpen U 0) U01 h01_0 (hUa 0) (o1DualFrame U 0))
      have hn1 := congrArg (fun q : HolFunc CP1 U01 => q.1 ⟨ofC z, hmem01⟩)
        (Φ.natural (chartOpen U 1) U01 h01_1 (hUa 1) (o1DualFrame U 1))
      have hsm := congrArg (fun q : HolFunc CP1 U01 => q.1 ⟨ofC z, hmem01⟩)
        (Φ.map_smul U01 (h01_1.trans (hUa 1)) zHol
          ((dualOModule o1Mod).res h01_1 (o1DualFrame U 1)))
      exact hn0.trans ((congrArg
        (fun lam => (Φ.app U01 (h01_0.trans (hUa 0)) lam).1 ⟨ofC z, hmem01⟩) hdual01).trans
        (hsm.trans (congrArg (z * ·) hn1.symm)))
    -- Glue `g 0` and `g 1` into a holomorphic section `s : o1Mod.Sec U`!
    let _ := Classical.propDecidable
    let t : ∀ p, (lineCP1 1).Fiber p := fun p _ =>
      if h : p ∈ U.1 then (g (idxCP1 p)).1 ⟨p, h, mem_cp1Chart_idx p⟩ else 0
    have hg_idx : ∀ (p : CP1) (hp : p ∈ U.1) (a : Fin 2) (ha : idxCP1 p = a)
        (hpa : p ∈ (cp1Chart a).source),
        (g (idxCP1 p)).1 ⟨p, hp, mem_cp1Chart_idx p⟩ = (g a).1 ⟨p, hp, hpa⟩ := by
      rintro p hp _ rfl _; rfl
    have ht_hol : IsHolSectionOn (lineCP1 1) U.1 t := by
      refine (isHolSectionOn_lineCP1_iff 1 U.1 U.2 _).mpr fun a => ?_
      rcases (g a).2 with ⟨ga, hga, hga_eq⟩
      refine hga.congr fun p hp => ?_
      rw [← hga_eq ⟨p, hp⟩]
      show transScalar 1 (idxCP1 p) a p * t p 0 = (g a).1 ⟨p, hp⟩
      fin_cases a
      · have hidx : idxCP1 p = 0 := if_neg hp.2
        have hts : transScalar 1 (idxCP1 p) 0 p = 1 := by rw [hidx, transScalar_self]
        dsimp only [Fin.zero_eta, t]
        rw [dif_pos hp.1, hts, one_mul]
        exact hg_idx p hp.1 0 hidx hp.2
      · dsimp only [Fin.mk_one, t]
        rcases cp1_cases p with rfl | ⟨z, rfl⟩
        · have hidx : idxCP1 infty = 1 := if_pos rfl
          have hts : transScalar 1 (idxCP1 infty) 1 infty = 1 := by rw [hidx, transScalar_self]
          rw [dif_pos hp.1, hts, one_mul]
          exact hg_idx infty hp.1 1 hidx hp.2
        · have hz : z ≠ 0 := fun h0 => by
            have hp' : ofC z ∈ chart1.source := hp.2
            rw [chart1_source] at hp'; exact hp' (h0 ▸ rfl)
          have hidx : idxCP1 (ofC z) = 0 := if_neg (ofC_ne_infty z)
          rw [dif_pos hp.1]
          have hts : transScalar 1 (idxCP1 (ofC z)) 1 (ofC z) = z⁻¹ := by
            rw [hidx, transScalar_01, zpow_neg_one]
          rw [hts, hg_idx (ofC z) hp.1 0 hidx (ofC_ne_infty z), hg01 z hz hp.1,
            inv_mul_cancel_left₀ hz]
    let s : HolSec (lineCP1 1) U.1 := ⟨fun y => t y.1, ⟨t, ht_hol, fun _ => rfl⟩⟩
    refine ⟨s, ?_⟩
    -- Prove `o1Eval U s = Φ` locally on `V ∩ (cp1Chart (idxCP1 y)).source`!
    refine localOHom_ext fun V hVU lam => Subtype.ext (funext fun y => ?_)
    let a := idxCP1 y.1
    let Va := chartOpen V a
    have hVaV : Va ≤ V := fun _ hp => hp.1
    have hVaUa : Va ≤ chartOpen U a := fun _ hp => ⟨hVU hp.1, hp.2⟩
    have hyVa : y.1 ∈ Va.1 := ⟨y.2, mem_cp1Chart_idx y.1⟩
    let y' : Va := ⟨y.1, hyVa⟩
    have hrhs1 : (Φ.app V hVU lam).1 y =
        (Φ.app Va (hVaV.trans hVU) ((dualOModule o1Mod).res hVaV lam)).1 y' :=
      congrArg (fun q : HolFunc CP1 Va => q.1 y') (Φ.natural V Va hVaV hVU lam)
    have hlam_exp := o1_dual_expand U a Va hVaUa ((dualOModule o1Mod).res hVaV lam)
    have hrhs2 : (Φ.app Va (hVaV.trans hVU) ((dualOModule o1Mod).res hVaV lam)).1 y' =
        (lam.app Va hVaV (o1Mod.res hVaUa (o1Frame U a))).1 y' *
          (g a).1 ⟨y.1, hVaUa hyVa⟩ := by
      rw [hlam_exp]
      have h1 := congrArg (fun q : HolFunc CP1 Va => q.1 y')
        (Φ.map_smul Va (hVaV.trans hVU) (lam.app Va hVaV (o1Mod.res hVaUa (o1Frame U a)))
          ((dualOModule o1Mod).res hVaUa (o1DualFrame U a)))
      have h2 := congrArg (fun q : HolFunc CP1 Va => q.1 y')
        (Φ.natural (chartOpen U a) Va hVaUa (hUa a) (o1DualFrame U a))
      exact h1.trans (congrArg (_ * ·) h2.symm)
    have hlhs1 : (lam.app V le_rfl (o1Mod.res hVU s)).1 y =
        (lam.app Va hVaV (o1Mod.res (hVaV.trans hVU) s)).1 y' :=
      congrArg (fun q : HolFunc CP1 Va => q.1 y')
        (lam.natural V Va hVaV le_rfl (o1Mod.res hVU s))
    have hs_exp := o1_frame_expand U a Va hVaUa (o1Mod.res (hVaV.trans hVU) s)
    have hlhs2 : (lam.app Va hVaV (o1Mod.res (hVaV.trans hVU) s)).1 y' =
        ((o1DualFrame U a).app Va hVaUa (o1Mod.res (hVaV.trans hVU) s)).1 y' *
          (lam.app Va hVaV (o1Mod.res hVaUa (o1Frame U a))).1 y' := by
      conv_lhs => rw [hs_exp]
      exact congrArg (fun q : HolFunc CP1 Va => q.1 y') (lam.map_smul Va hVaV _ _)
    have hcoord_y : ((o1DualFrame U a).app Va hVaUa (o1Mod.res (hVaV.trans hVU) s)).1 y' =
        (g a).1 ⟨y.1, hVaUa hyVa⟩ := by
      show transScalar 1 (idxCP1 y.1) a y.1 * t y.1 0 = (g a).1 ⟨y.1, hVaUa hyVa⟩
      have hts : transScalar 1 (idxCP1 y.1) a y.1 = 1 := transScalar_self 1 a y.1
      rw [hts, one_mul]
      exact dif_pos (hVU y.2)
    show (lam.app V le_rfl (o1Mod.res hVU s)).1 y = (Φ.app V hVU lam).1 y
    rw [hlhs1, hlhs2, hcoord_y, hrhs1, hrhs2, mul_comm]

/-- `lineCP1 1 = 𝒪_{ℂℙ¹}(1)` represents the double dual `o1Mod**`. -/
lemma represents_doubleDual_o1 : RepresentsOModule 1 (lineCP1 1) (doubleDualOModule o1Mod) := by
  let e : ∀ U : TopologicalSpace.Opens CP1,
      (doubleDualOModule o1Mod).Sec U ≃ HolSec (lineCP1 1) (id ⁻¹' U.1) :=
    fun U => (Equiv.ofBijective (o1Eval U) (o1Eval_bijective U)).symm
  have happ : ∀ U (s : o1Mod.Sec U), e U (o1Eval U s) = s := fun U s =>
    (Equiv.ofBijective (o1Eval U) (o1Eval_bijective U)).symm_apply_apply s
  have hev_zero : ∀ U, o1Eval U (o1Mod.zero U) = (doubleDualOModule o1Mod).zero U := fun _ =>
    localOHom_ext fun V _ lam => lam.map_zero V le_rfl
  have hev_add : ∀ U s₁ s₂, o1Eval U (o1Mod.add U s₁ s₂) =
      (doubleDualOModule o1Mod).add U (o1Eval U s₁) (o1Eval U s₂) := fun _ s₁ s₂ =>
    localOHom_ext fun V hVU lam =>
      Subtype.ext (funext fun y => congrArg (fun g : HolFunc CP1 V => g.1 y)
        (lam.map_add V le_rfl (o1Mod.res hVU s₁) (o1Mod.res hVU s₂)))
  have hev_smul : ∀ U f s, o1Eval U (o1Mod.smul U f s) =
      (doubleDualOModule o1Mod).smul U f (o1Eval U s) := fun _ f s =>
    localOHom_ext fun V hVU lam =>
      Subtype.ext (funext fun y => congrArg (fun g : HolFunc CP1 V => g.1 y)
        (lam.map_smul V le_rfl ((structOModule CP1).res hVU f) (o1Mod.res hVU s)))
  have hev_res : ∀ (U V : TopologicalSpace.Opens CP1) (h : V ≤ U) s,
      o1Eval V (o1Mod.res h s) = (doubleDualOModule o1Mod).res h (o1Eval U s) :=
    fun _ _ _ _ => rfl
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro U x; rw [← hev_zero U, happ]; rfl
  · intro U Φ₁ Φ₂ x
    obtain ⟨s₁, rfl⟩ := (o1Eval_bijective U).2 Φ₁
    obtain ⟨s₂, rfl⟩ := (o1Eval_bijective U).2 Φ₂
    rw [← hev_add, happ, happ, happ]
    funext k; rw [Subsingleton.elim k 0]; rfl
  · intro U f Φ x
    obtain ⟨s, rfl⟩ := (o1Eval_bijective U).2 Φ
    rw [← hev_smul, happ, happ]
    funext k; rw [Subsingleton.elim k 0]; rfl
  · intro U V h Φ x
    obtain ⟨s, rfl⟩ := (o1Eval_bijective U).2 Φ
    rw [← hev_res, happ, happ]; rfl

/-! ### Part 6: Vanishing of `H⁰(ℂℙ¹, 𝒪(-k))` (`k ≥ 1`) and disproof of MO 267660 -/

/-- By Liouville's theorem, an entire function `f₀ : ℂ → ℂ` satisfying `f₀(z) = z^{-k} f₁(z⁻¹)`
for `z ≠ 0`, with `k ≥ 1` and `f₁` continuous at `0`, vanishes identically. -/
lemma liouville_vanish {k : ℕ} (hk : 0 < k) {f₀ f₁ : ℂ → ℂ}
    (hf₀ : Differentiable ℂ f₀) (hf₁ : ContinuousAt f₁ 0)
    (htrans : ∀ z : ℂ, z ≠ 0 → f₀ z = (z ^ k)⁻¹ * f₁ z⁻¹) :
    f₀ = 0 := by
  have hlim : Tendsto f₀ (Bornology.cobounded ℂ) (𝓝 0) := by
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded
    have hpow : Tendsto (fun z : ℂ => (z ^ k)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
      have : (fun z : ℂ => (z ^ k)⁻¹) = fun z : ℂ => (z⁻¹) ^ k := by ext z; rw [inv_pow]
      rw [this]
      simpa only [zero_pow hk.ne'] using hinv.pow k
    have hprod : Tendsto (fun z : ℂ => (z ^ k)⁻¹ * f₁ z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
      have hm := hpow.mul (hf₁.tendsto.comp hinv); rw [zero_mul] at hm; exact hm
    refine hprod.congr' ?_
    have hne : {z : ℂ | z ≠ 0} ∈ Bornology.cobounded ℂ := by
      change Bornology.IsCobounded {z : ℂ | z ≠ 0}
      rw [← Bornology.isBounded_compl_iff]
      simp
    filter_upwards [hne] with z hz using (htrans z hz).symm
  -- `f₀` is bounded on `ℂ`, hence constant by Liouville's theorem!
  have hev1 : {z : ℂ | ‖f₀ z‖ < 1} ∈ Bornology.cobounded ℂ :=
    (hlim.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun _ hz => by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hbd_out : Bornology.IsBounded ({z : ℂ | ‖f₀ z‖ < 1}ᶜ) :=
    Bornology.isBounded_compl_iff.mpr hev1
  obtain ⟨R, hR⟩ := hbd_out.subset_closedBall (0 : ℂ)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) R).image hf₀.continuous).isBounded.exists_norm_le
  have hbdd : Bornology.IsBounded (range f₀) := by
    refine Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr ⟨max M 1, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖f₀ z‖ < 1
    · simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans (le_of_lt hz) (le_max_right M 1)
    · simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans (hM (f₀ z) ⟨z, hR hz, rfl⟩) (le_max_left M 1)
  have hconst : ∀ z : ℂ, f₀ z = f₀ 0 := fun z => hf₀.apply_eq_apply_of_bounded hbdd z 0
  have hnat : Tendsto (fun n : ℕ => ((n : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_natCast_atTop_atTop.congr fun n => ?_
    rw [Complex.norm_real, Real.norm_natCast]
  have hseq : Tendsto (fun _ : ℕ => f₀ 0) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hconst] using hlim.comp hnat
  have hf00 : f₀ 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hseq
  ext z; exact (hconst z).trans hf00

/-- `H⁰(ℂℙ¹, 𝒪(-1)) = 0`: every global holomorphic section of `lineCP1 (-1)` is zero. -/
lemma global_section_o_neg1_eq_zero {s : ∀ p, (lineCP1 (-1)).Fiber p}
    (hs : IsHolSection (lineCP1 (-1)) s) :
    ∀ p : CP1, (let _ := (lineCP1 (-1)).addCommGroup p; s p = 0) := by
  let _ := (lineCP1 (-1)).addCommGroup
  unfold IsHolSection at hs; rw [isHolSectionOn_lineCP1_iff (-1) univ isOpen_univ] at hs
  let f₀ : ℂ → ℂ := fun z => secCoord (-1) 0 s (ofC z)
  let f₁ : ℂ → ℂ := fun w => secCoord (-1) 1 s (chart1.symm (fun _ => w))
  have hinc : ContMDiff 𝓘(ℂ, ℂ) (complexModel 1) ∞ (fun z : ℂ => (fun _ : Fin 1 => z)) :=
    (contDiff_pi.mpr fun _ => contDiff_id).contMDiff
  have hf₀ : Differentiable ℂ f₀ := by
    have hcmd : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f₀ :=
      contMDiffOn_univ.mp ((hs 0).comp (contMDiff_chart0_symm.comp hinc).contMDiffOn
        (fun z _ => ⟨trivial, ofC_ne_infty z⟩))
    exact hcmd.contDiff.differentiable smooth_ne_zero
  have hf₁_cmd : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f₁ :=
    contMDiffOn_univ.mp ((hs 1).comp (contMDiff_chart1_symm.comp hinc).contMDiffOn
      (fun w _ => ⟨trivial, chart1.map_target trivial⟩))
  have htrans : ∀ z : ℂ, z ≠ 0 → f₀ z = (z ^ 1)⁻¹ * f₁ z⁻¹ := by
    intro z hz
    have hcs : chart1.symm (fun _ => z⁻¹) = ofC z := by
      rw [chart1_symm, invCP1_ofC_ne (inv_ne_zero hz), inv_inv]
    dsimp only [f₀, f₁]
    rw [pow_one, hcs, secCoord_0_eq_zpow_mul_1 (-1) s hz, zpow_neg_one]
  have hf₀_zero : f₀ = 0 := liouville_vanish Nat.one_pos hf₀ hf₁_cmd.continuous.continuousAt htrans
  have hofC : ∀ z : ℂ, s (ofC z) = 0 := fun z => funext fun i => by
    rw [Subsingleton.elim i 0, ← secCoord_0_ofC (-1) s z]
    exact congrFun hf₀_zero z
  intro p
  rcases cp1_cases p with rfl | ⟨z, rfl⟩
  · funext i; rw [Subsingleton.elim i 0]
    have h1_zero : ∀ w : ℂ, w ≠ 0 → f₁ w = 0 := by
      intro w hw
      have hcs : chart1.symm (fun _ => w) = ofC w⁻¹ := invCP1_ofC_ne hw
      dsimp only [f₁]; rw [hcs]; unfold secCoord; rw [hofC w⁻¹]; exact mul_zero _
    have htend : Tendsto f₁ (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw => (h1_zero w hw).symm)
    have hne : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
    have hf10 : f₁ 0 = 0 :=
      tendsto_nhds_unique (hf₁_cmd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        htend
    have hinf : f₁ 0 = s infty 0 := by
      dsimp only [f₁]
      have : chart1.symm (fun _ => (0 : ℂ)) = infty := invCP1_zero
      rw [this]; exact secCoord_1_infty (-1) s
    change s infty 0 = (0 : ℂ)
    exact hinf.symm.trans hf10
  · exact hofC z

/-- Any rank-`r` holomorphic vector bundle `V` on `CP1` has fiber `V.Fiber b` continuously
`ℂ`-linearly isomorphic to `ComplexSpace r`. -/
noncomputable def fiberCLE {r : ℕ} (V : HolVectorBundle 1 CP1 r) (b : CP1) :
    let _ := V.topFiber b; let _ := V.addCommGroup b; let _ := V.module b
    V.Fiber b ≃L[ℂ] ComplexSpace r :=
  let _ := V.topFiber
  let _ := V.addCommGroup
  let _ := V.module
  let _ := V.topTotal
  let _ := V.fiberBundle
  let _ := V.vectorBundle
  let _ : (trivializationAt (ComplexSpace r) V.Fiber b).IsLinear ℂ :=
    V.vectorBundle.1 (trivializationAt (ComplexSpace r) V.Fiber b)
  (trivializationAt (ComplexSpace r) V.Fiber b).continuousLinearEquivAt ℂ b
    (mem_baseSet_trivializationAt (ComplexSpace r) V.Fiber b)

/-- A rank-`1` holomorphic vector bundle `A` holomorphically isomorphic to `lineCP1 (-1)` is NOT
semi-ample. -/
lemma not_semiAmple_of_iso_o_neg1 (A : HolVectorBundle 1 CP1 1)
    (ψ : ∀ b : CP1,
      @LinearEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ (ComplexSpace 1) (A.Fiber b)
        inferInstance (A.addCommGroup b).toAddCommMonoid inferInstance (A.module b))
    (hto : ∀ U : Set CP1, IsOpen U → ∀ s : ∀ p, (lineCP1 (-1)).Fiber p,
      IsHolSectionOn (lineCP1 (-1)) U s → IsHolSectionOn A U (fun b => ψ b (s b)))
    (hfrom : ∀ U : Set CP1, IsOpen U → ∀ t : ∀ b, A.Fiber b,
      IsHolSectionOn A U t → IsHolSectionOn (lineCP1 (-1)) U
        (fun b => @LinearEquiv.invFun ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _
          (ComplexSpace 1) (A.Fiber b) inferInstance (A.addCommGroup b).toAddCommMonoid
          inferInstance (A.module b) (ψ b) (t b))) :
    ¬ IsSemiAmple A := by
  let _ := (lineCP1 (-1)).topFiber
  let _ := (lineCP1 (-1)).addCommGroup
  let _ := (lineCP1 (-1)).module
  let _ := A.topFiber
  let _ := A.addCommGroup
  let _ := A.module
  let _ := A.topTotal
  let _ := A.fiberBundle
  let _ := A.vectorBundle
  -- Upgrade `ψ b` to a continuous `ℂ`-linear equivalence using `fiberCLE A b`!
  let ψL : ∀ b : CP1, ComplexSpace 1 ≃L[ℂ] A.Fiber b := fun b =>
    let eA : A.Fiber b ≃L[ℂ] ComplexSpace 1 := fiberCLE A b
    let compE : ComplexSpace 1 ≃ₗ[ℂ] ComplexSpace 1 := (ψ b).trans eA.toLinearEquiv
    { toLinearEquiv := ψ b
      continuous_toFun :=
        (eA.symm.continuous.comp compE.toLinearMap.continuous_of_finiteDimensional).congr
          fun v => eA.symm_apply_apply (ψ b v)
      continuous_invFun :=
        (compE.symm.toLinearMap.continuous_of_finiteDimensional.comp eA.continuous).congr
          fun w => by
            show (ψ b).symm (eA.symm (eA w)) = (ψ b).symm w
            rw [eA.symm_apply_apply] }
  -- Build global-fiber trivializations `triv a` of `A` over `(cp1Chart a).source` for `a = 0, 1`!
  let _ := Classical.propDecidable
  let scaleCLE : ∀ {c : ℂ}, c ≠ 0 → (ComplexSpace 1 ≃L[ℂ] ComplexSpace 1) := fun {c} hc =>
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℂ (ComplexSpace 1) c hc
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  let triv : ∀ (a : Fin 2) (b : CP1), A.Fiber b ≃L[ℂ] ComplexSpace 1 := fun a b =>
    if hb : b ∈ (cp1Chart a).source then
      (ψL b).symm.trans (scaleCLE (transScalar_ne_zero (-1) (idxCP1 b) a b
        (mem_cp1Chart_idx b) hb))
    else (ψL b).symm
  have htriv_iff : ∀ (a : Fin 2) (t : ∀ b, A.Fiber b),
      IsHolSectionOn A (cp1Chart a).source t ↔
        ContMDiffOn (complexModel 1) 𝓘(ℂ, ComplexSpace 1) ∞
          (fun b => triv a b (t b)) (cp1Chart a).source := by
    intro a t
    have hiso : IsHolSectionOn A (cp1Chart a).source t ↔
        IsHolSectionOn (lineCP1 (-1)) (cp1Chart a).source (fun b => (ψ b).invFun (t b)) :=
      ⟨hfrom _ (cp1Chart a).open_source t, fun h => by
        have h' := hto _ (cp1Chart a).open_source _ h
        have heq : (fun b => ψ b ((ψ b).invFun (t b))) = t :=
          funext fun b => (ψ b).right_inv (t b)
        rwa [heq] at h'⟩
    refine hiso.trans ((isHolSectionOn_lineCP1_iff (-1) _ (cp1Chart a).open_source
      (fun b => (ψ b).invFun (t b))).trans ?_)
    have hcoord : ∀ b ∈ (cp1Chart a).source,
        triv a b (t b) 0 = secCoord (-1) a (fun q => (ψ q).invFun (t q)) b := by
      intro b hb; dsimp only [triv, scaleCLE, ψL, secCoord]; rw [dif_pos hb]; rfl
    have hinter : (cp1Chart a).source ∩ (cp1Chart a).source = (cp1Chart a).source :=
      inter_self _
    constructor
    · intro ht
      refine contMDiffOn_pi_space.mpr fun k => ?_; rw [Subsingleton.elim k 0]
      exact (hinter ▸ ht a).congr hcoord
    · intro ht i
      have hta : ContMDiffOn (complexModel 1) 𝓘(ℂ, ℂ) ∞
          (secCoord (-1) a (fun q => (ψ q).invFun (t q))) (cp1Chart a).source :=
        ((contDiff_apply ℂ ℂ (0 : Fin 1)).contMDiff.comp_contMDiffOn ht).congr
          fun b hb => (hcoord b hb).symm
      refine ((contMDiffOn_transScalar (-1) a i).mul (hta.mono inter_subset_left)).congr
        fun b hb => ?_
      show secCoord (-1) i (fun q => (ψ q).invFun (t q)) b =
        transScalar (-1) a i b * secCoord (-1) a (fun q => (ψ q).invFun (t q)) b
      unfold secCoord
      rw [← mul_assoc,
        transScalar_cocycle (-1) (idxCP1 b) a i b (mem_cp1Chart_idx b) hb.1 hb.2]
  -- Derive contradiction from `IsSemiAmple A`!
  rintro ⟨k, hk, hgen⟩
  let b₀ : CP1 := ofC 0
  let v₀ : A.Fiber b₀ := ψL b₀ (fun _ => 1)
  let _ : ContinuousSMul ℂ (A.Fiber b₀) :=
    ⟨((ψL b₀).continuous.comp (continuous_fst.smul
      ((ψL b₀).symm.continuous.comp continuous_snd))).congr fun p => by
      show ψL b₀ (p.1 • (ψL b₀).symm p.2) = p.1 • p.2
      rw [(ψL b₀).map_smul, ContinuousLinearEquiv.apply_symm_apply]⟩
  let evCLM : (A.Fiber b₀ →L[ℂ] ℂ) →L[ℂ] ℂ :=
    { toFun := fun α => α v₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_eval_const v₀ }
  let P : DualMultilinear A k b₀ :=
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap (fun _ : Fin k => evCLM)
  have hP_apply : ∀ α : Fin k → (A.Fiber b₀ →L[ℂ] ℂ), P α = ∏ i : Fin k, α i v₀ := fun α => by
    simp [P, evCLM, Fin.prod_ofFn]
  have hPsym : IsSymmetricForm P := fun σ α => by
    rw [hP_apply, hP_apply]
    exact Equiv.prod_comp σ (fun i => α i v₀)
  obtain ⟨s, ⟨_, hs_hol⟩, hsb₀⟩ := hgen b₀ P hPsym
  let α_of : ∀ (a : Fin 2) (b : CP1), Fin k → (A.Fiber b →L[ℂ] ℂ) := fun a b _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
      (triv a b).toContinuousLinearMap
  have hca : ∀ a : Fin 2, ContMDiffOn (complexModel 1) 𝓘(ℂ, ℂ) ∞
      (fun b => s b (α_of a b)) (cp1Chart a).source :=
    fun a => hs_hol (cp1Chart a).source (triv a) (cp1Chart a).open_source (htriv_iff a)
      (fun _ => 0)
  let f₀ : ℂ → ℂ := fun z => s (ofC z) (α_of 0 (ofC z))
  let f₁ : ℂ → ℂ := fun w => s (chart1.symm (fun _ => w)) (α_of 1 (chart1.symm (fun _ => w)))
  have hinc : ContMDiff 𝓘(ℂ, ℂ) (complexModel 1) ∞ (fun z : ℂ => (fun _ : Fin 1 => z)) :=
    (contDiff_pi.mpr fun _ => contDiff_id).contMDiff
  have hf₀ : Differentiable ℂ f₀ :=
    (contMDiffOn_univ.mp ((hca 0).comp (contMDiff_chart0_symm.comp hinc).contMDiffOn
      (fun z _ => ofC_ne_infty z))).contDiff.differentiable smooth_ne_zero
  have hf₁_cmd : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f₁ :=
    contMDiffOn_univ.mp ((hca 1).comp (contMDiff_chart1_symm.comp hinc).contMDiffOn
      (fun _ _ => chart1.map_target trivial))
  have htrans : ∀ z : ℂ, z ≠ 0 → f₀ z = (z ^ k)⁻¹ * f₁ z⁻¹ := by
    intro z hz
    have hcs : chart1.symm (fun _ => z⁻¹) = ofC z := by
      rw [chart1_symm, invCP1_ofC_ne (inv_ne_zero hz), inv_inv]
    have h0mem : ofC z ∈ (cp1Chart 0).source := ofC_ne_infty z
    have h1mem : ofC z ∈ (cp1Chart 1).source :=
      ((mem_inter_charts_iff _).mpr ⟨z, hz, rfl⟩).2
    have hidx : idxCP1 (ofC z) = 0 := if_neg h0mem
    have hα_eq : α_of 0 (ofC z) = fun i : Fin k => z⁻¹ • α_of 1 (ofC z) i := by
      funext i; ext w
      have hl : α_of 0 (ofC z) i w =
          transScalar (-1) (idxCP1 (ofC z)) 0 (ofC z) * (ψL (ofC z)).symm w 0 := by
        dsimp only [α_of, triv, scaleCLE]; rw [dif_pos h0mem]; rfl
      have hr : (z⁻¹ • α_of 1 (ofC z) i) w =
          z⁻¹ * (transScalar (-1) (idxCP1 (ofC z)) 1 (ofC z) * (ψL (ofC z)).symm w 0) := by
        change z⁻¹ * α_of 1 (ofC z) i w = _
        dsimp only [α_of, triv, scaleCLE]; rw [dif_pos h1mem]; rfl
      rw [hl, hr, hidx, transScalar_self, transScalar_01, neg_neg, zpow_one, one_mul,
        inv_mul_cancel_left₀ hz]
    dsimp only [f₀, f₁]
    rw [hcs, hα_eq, (s (ofC z)).map_smul_univ]
    simp [Finset.prod_const]
  have hf₀_zero : f₀ = 0 := liouville_vanish hk hf₀ hf₁_cmd.continuous.continuousAt htrans
  have h0_eq : f₀ 0 = 0 := congrFun hf₀_zero 0
  have h1_eq : f₀ 0 = 1 := by
    dsimp only [f₀]
    change s b₀ (α_of 0 b₀) = 1
    rw [hsb₀, hP_apply]
    have hb0_mem : b₀ ∈ (cp1Chart 0).source := ofC_ne_infty 0
    have hidx0 : idxCP1 b₀ = 0 := if_neg hb0_mem
    have hev : ∀ i : Fin k, α_of 0 b₀ i v₀ = 1 := fun _ => by
      dsimp only [α_of, triv, scaleCLE]; rw [dif_pos hb0_mem]
      change transScalar (-1) (idxCP1 b₀) 0 b₀ * ((ψL b₀).symm v₀ 0) = 1
      rw [hidx0, transScalar_self, one_mul, ContinuousLinearEquiv.symm_apply_apply]
    exact (Finset.prod_congr rfl fun i _ => hev i).trans Finset.prod_const_one
  exact one_ne_zero (h1_eq.symm.trans h0_eq)

/-- `lineCP1 (-1) = 𝒪_{ℂℙ¹}(-1)` admits NO decomposition `𝔸 ⊕ 𝔹` with `𝔸` semi-ample and `𝔹`
effective. -/
lemma not_decomp_o_neg1 :
    ¬ ∃ (rA rB : ℕ) (A : HolVectorBundle 1 CP1 rA) (B' : HolVectorBundle 1 CP1 rB),
        IsDirectSumIso (lineCP1 (-1)) A B' ∧ IsSemiAmple A ∧ IsEffective B' := by
  let _ := (lineCP1 (-1)).topFiber
  let _ := (lineCP1 (-1)).addCommGroup
  let _ := (lineCP1 (-1)).module
  rintro ⟨rA, rB, A, B', ⟨φ, hto, hfromA, hfromB⟩, hSA, hEff⟩
  by_cases hrB : 0 < rB
  · obtain ⟨sB, hsB, b₁, hb₁⟩ := hEff hrB
    let _ := A.addCommGroup
    let _ := B'.addCommGroup
    have hs : IsHolSection (lineCP1 (-1)) (fun b => (φ b).symm (0, sB b)) :=
      hfromB univ isOpen_univ sB hsB
    have h0 := global_section_o_neg1_eq_zero hs b₁
    have hpair : ((0 : A.Fiber b₁), sB b₁) = 0 := by
      have := congrArg (φ b₁) h0
      rwa [LinearEquiv.apply_symm_apply, map_zero] at this
    exact hb₁ (congrArg Prod.snd hpair)
  · have hrB0 : rB = 0 := Nat.eq_zero_of_not_pos hrB
    subst hrB0
    have hsubB : ∀ b : CP1, Subsingleton (B'.Fiber b) := fun b =>
      let _ := B'.topFiber b; let _ := B'.addCommGroup b; let _ := B'.module b
      (fiberCLE B' b).toEquiv.subsingleton
    have hrA1 : rA = 1 := by
      let b₀ : CP1 := ofC 0
      let _ := A.topFiber b₀; let _ := A.addCommGroup b₀; let _ := A.module b₀
      let _ := B'.topFiber b₀; let _ := B'.addCommGroup b₀; let _ := B'.module b₀
      let eAll : (lineCP1 (-1)).Fiber b₀ ≃ₗ[ℂ] ComplexSpace rA :=
        { toFun := fun v => fiberCLE A b₀ ((φ b₀ v).1)
          map_add' := fun u v => by rw [(φ b₀).map_add]; exact (fiberCLE A b₀).map_add _ _
          map_smul' := fun c u => by rw [(φ b₀).map_smul]; exact (fiberCLE A b₀).map_smul _ _
          invFun := fun w => (φ b₀).symm ((fiberCLE A b₀).symm w, 0)
          left_inv := fun v => by
            have h2 : (0 : B'.Fiber b₀) = (φ b₀ v).2 := (hsubB b₀).elim _ _
            dsimp only
            rw [ContinuousLinearEquiv.symm_apply_apply, h2, Prod.mk.eta,
              LinearEquiv.symm_apply_apply]
          right_inv := fun w => by
            dsimp only
            rw [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] }
      have hfr := eAll.finrank_eq
      have h1 : Module.finrank ℂ ((lineCP1 (-1)).Fiber b₀) = 1 := Module.finrank_fin_fun ℂ
      have h2 : Module.finrank ℂ (ComplexSpace rA) = rA := Module.finrank_fin_fun ℂ
      omega
    subst hrA1
    let _ := A.addCommGroup; let _ := A.module
    let _ := B'.addCommGroup; let _ := B'.module
    let ψ : ∀ b : CP1, ComplexSpace 1 ≃ₗ[ℂ] A.Fiber b := fun b =>
      { toFun := fun v => (φ b v).1
        map_add' := fun u v => congrArg Prod.fst ((φ b).map_add u v)
        map_smul' := fun c u => congrArg Prod.fst ((φ b).map_smul c u)
        invFun := fun w => (φ b).symm (w, 0)
        left_inv := fun v => by
          have h2 : (φ b v).2 = 0 := (hsubB b).elim _ _
          have hη : ((φ b v).1, (0 : B'.Fiber b)) = φ b v := Prod.ext rfl h2.symm
          dsimp only; rw [hη]; exact (φ b).symm_apply_apply v
        right_inv := fun w => by simp }
    exact not_semiAmple_of_iso_o_neg1 A ψ
      (fun U hU s hs => (hto U hU s hs).1)
      (fun U hU t ht => hfromA U hU t ht)
      hSA

/-- Disproof of MathOverflow 267660: on the product Kähler fibration
`π = fst : ℂℙ¹ × ℂℙ¹ → ℂℙ¹` with the very ample `π`-stable holomorphic line bundle
`E = 𝒪(1, 2)`, we have `K_{X/B} ⊗ E ≅ 𝒪(1, 0)`, `π_*(K_{X/B} ⊗ E)** ≅ 𝒪_{ℂℙ¹}(1)`, and
`K_B ⊗ π_*(K_{X/B} ⊗ E)** ≅ 𝒪_{ℂℙ¹}(-1)`, which admits no holomorphic splitting `𝔸 ⊕ 𝔹` with `𝔸`
semi-ample and `𝔹` effective. -/
theorem disproof_main : ¬ (type_of% @OMA.S_mo_267660.main) := by
  intro hmain
  have h1 : IsLineTensorBundle 2 CP1Prod 1 (lineProd (-2) 0) (lineProd 0 (-2))
      (lineProd (-2) (-2)) := by
    simpa using isLineTensor_prod (-2) 0 0 (-2)
  have h2 : IsLineTensorBundle 2 CP1Prod 1 (lineProd 0 (-2)) (lineProd 1 2)
      (lineProd 1 0) := by
    simpa using isLineTensor_prod 0 (-2) 1 2
  have h3 : IsLineTensorBundle 1 CP1 1 (lineCP1 (-2)) (lineCP1 1) (lineCP1 (-1)) := by
    simpa using isLineTensor_cp1 (-2) 1
  exact not_decomp_o_neg1 (hmain 2 le_rfl CP1Prod gProd CP1 isProjectiveCurve_cp1
    Prod.fst isHolomorphicFibration_fst 1 (lineProd 1 2) isPiStable_o12
    (lineProd (-2) (-2)) (lineCP1 (-2)) (lineProd (-2) 0) (lineProd 0 (-2)) (lineProd 1 0)
    o1Mod 1 (lineCP1 1) (lineCP1 (-1))
    isCanonical_prod isCanonical_cp1 (isPullback_fst (-2)) h1 h2
    isPushforward_o10 represents_doubleDual_o1 h3)

end Mo267660

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267660.main) :=
  Mo267660.disproof_main
