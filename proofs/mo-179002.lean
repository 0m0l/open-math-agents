import OMAStatements.S_mo_179002

-- Problem: Ostaszewski space's construction Lemma
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_179002.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open Filter Topology TopologicalSpace

namespace Mo179002

universe u v

theorem sum_locallyCompact (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] : LocallyCompactSpace (X ⊕ Y) := by
  refine ⟨fun x n hn => ?_⟩
  rcases x with a | b
  · obtain ⟨s, hs, hsn, hsc⟩ := local_compact_nhds (continuous_inl.continuousAt hn)
    exact ⟨Sum.inl '' s, isOpenMap_inl.image_mem_nhds hs,
      by rintro _ ⟨y, hy, rfl⟩; exact hsn hy, hsc.image continuous_inl⟩
  · obtain ⟨s, hs, hsn, hsc⟩ := local_compact_nhds (continuous_inr.continuousAt hn)
    exact ⟨Sum.inr '' s, isOpenMap_inr.image_mem_nhds hs,
      by rintro _ ⟨y, hy, rfl⟩; exact hsn hy, hsc.image continuous_inr⟩

theorem sum_metrizable (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] : MetrizableSpace (X ⊕ Y) := by
  let _ := metrizableSpaceMetric X
  let _ := metrizableSpaceMetric Y
  let _ := Metric.metricSpaceSum (X := X) (Y := Y)
  infer_instance

theorem sum_clopenBasis {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsTopologicalBasis {s : Set X | IsClopen s})
    (hY : IsTopologicalBasis {s : Set Y | IsClopen s}) :
    IsTopologicalBasis {s : Set (X ⊕ Y) | IsClopen s} := by
  refine (hX.sum hY).of_isOpen_of_subset (fun s hs => hs.isOpen) ?_
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
  · exact ⟨isClosedMap_inl _ hs.isClosed, isOpenMap_inl _ hs.isOpen⟩
  · exact ⟨isClosedMap_inr _ hs.isClosed, isOpenMap_inr _ hs.isOpen⟩

theorem subtype_clopenBasis {X : Type u} [TopologicalSpace X]
    (hX : IsTopologicalBasis {s : Set X | IsClopen s}) (U : Set X) :
    IsTopologicalBasis {s : Set U | IsClopen s} := by
  refine (hX.isInducing IsInducing.subtypeVal).of_isOpen_of_subset (fun s hs => hs.isOpen) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hs.preimage continuous_subtype_val

theorem exists_compact_clopen {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X]
    (hX : IsTopologicalBasis {s : Set X | IsClopen s}) {x : X} {O : Set X} (hO : IsOpen O)
    (hx : x ∈ O) : ∃ K, IsCompact K ∧ IsClopen K ∧ x ∈ K ∧ K ⊆ O := by
  obtain ⟨C, hC, hCO, hCc⟩ := local_compact_nhds (hO.mem_nhds hx)
  obtain ⟨s, hs, hxs, hsC⟩ :=
    hX.exists_subset_of_mem_open (mem_interior_iff_mem_nhds.2 hC) isOpen_interior
  exact ⟨s, hCc.of_isClosed_subset hs.isClosed (hsC.trans interior_subset), hs, hxs,
    (hsC.trans interior_subset).trans hCO⟩

section OP

variable {W : Type u} [TopologicalSpace W] [T2Space W] (K : ℕ → Set W)

theorem op_nhds_infty (hKo : ∀ n, IsOpen (K n)) (hcov : ⋃ n, K n = Set.univ)
    {s : Set (OnePoint W)} (hs : IsOpen s) (h : OnePoint.infty ∈ s) :
    ∃ t : Finset ℕ, ((OnePoint.some : W → OnePoint W) '' ⋃ n ∈ t, K n)ᶜ ⊆ s := by
  obtain ⟨-, hcp⟩ := (OnePoint.isOpen_iff_of_mem h).1 hs
  obtain ⟨t, ht⟩ := hcp.elim_finite_subcover K hKo (by rw [hcov]; exact Set.subset_univ _)
  refine ⟨t, fun y hy => ?_⟩
  induction y using OnePoint.rec with
  | infty => exact h
  | coe x =>
    by_contra hx
    exact hy ⟨x, ht hx, rfl⟩

theorem op_L_clopen (hKc : ∀ n, IsCompact (K n)) (hKo : ∀ n, IsOpen (K n)) (t : Finset ℕ) :
    IsClopen ((OnePoint.some : W → OnePoint W) '' ⋃ n ∈ t, K n)ᶜ := by
  have hc : IsCompact (⋃ n ∈ t, K n) := t.isCompact_biUnion (fun n _ => hKc n)
  refine ⟨?_, OnePoint.isOpen_compl_image_coe.2 ⟨hc.isClosed, hc⟩⟩
  rw [isClosed_compl_iff, OnePoint.isOpen_image_coe]
  exact isOpen_biUnion (fun n _ => hKo n)

theorem op_clopenBasis (hKc : ∀ n, IsCompact (K n)) (hKo : ∀ n, IsOpen (K n))
    (hcov : ⋃ n, K n = Set.univ) (hW : IsTopologicalBasis {s : Set W | IsClopen s}) :
    IsTopologicalBasis {s : Set (OnePoint W) | IsClopen s} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun s hs => hs.isOpen) ?_
  intro a u hau hu
  induction a using OnePoint.rec with
  | infty =>
    obtain ⟨t, ht⟩ := op_nhds_infty K hKo hcov hu hau
    exact ⟨_, op_L_clopen K hKc hKo t, OnePoint.infty_notMem_image_coe, ht⟩
  | coe x =>
    obtain ⟨n, hn⟩ : ∃ n, x ∈ K n := by
      have : x ∈ ⋃ n, K n := by rw [hcov]; trivial
      exact Set.mem_iUnion.1 this
    have ho : IsOpen ((OnePoint.some : W → OnePoint W) ⁻¹' u ∩ K n) :=
      (hu.preimage OnePoint.continuous_coe).inter (hKo n)
    obtain ⟨s, hs, hxs, hsu⟩ := hW.exists_subset_of_mem_open
      (show x ∈ (OnePoint.some : W → OnePoint W) ⁻¹' u ∩ K n from ⟨hau, hn⟩) ho
    have hsc : IsCompact s :=
      (hKc n).of_isClosed_subset hs.isClosed (hsu.trans Set.inter_subset_right)
    refine ⟨OnePoint.some '' s, ⟨OnePoint.isClosed_image_coe.2 ⟨hs.isClosed, hsc⟩,
      OnePoint.isOpen_image_coe.2 hs.isOpen⟩, ⟨x, hxs, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hsu hy).1

theorem op_secondCountable (hKc : ∀ n, IsCompact (K n)) (hKo : ∀ n, IsOpen (K n))
    (hcov : ⋃ n, K n = Set.univ) [SecondCountableTopology W] :
    SecondCountableTopology (OnePoint W) := by
  let B : Set (Set (OnePoint W)) :=
    (fun b => (OnePoint.some : W → OnePoint W) '' b) '' countableBasis W ∪
      Set.range (fun t : Finset ℕ => ((OnePoint.some : W → OnePoint W) '' ⋃ n ∈ t, K n)ᶜ)
  have hB : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ (⟨b, hb, rfl⟩ | ⟨t, rfl⟩)
      · exact OnePoint.isOpen_image_coe.2 (isOpen_of_mem_countableBasis hb)
      · exact (op_L_clopen K hKc hKo t).isOpen
    · intro a u hau hu
      induction a using OnePoint.rec with
      | infty =>
        obtain ⟨t, ht⟩ := op_nhds_infty K hKo hcov hu hau
        exact ⟨_, Or.inr ⟨t, rfl⟩, OnePoint.infty_notMem_image_coe, ht⟩
      | coe x =>
        obtain ⟨b, hb, hxb, hbu⟩ := (isBasis_countableBasis W).exists_subset_of_mem_open
          (show x ∈ (OnePoint.some : W → OnePoint W) ⁻¹' u from hau)
          (hu.preimage OnePoint.continuous_coe)
        exact ⟨_, Or.inl ⟨b, hb, rfl⟩, ⟨x, hxb, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hbu hy⟩
  exact hB.secondCountableTopology
    (((countable_countableBasis W).image _).union (Set.countable_range _))

end OP

theorem not_accPt_nhds {X : Type u} [TopologicalSpace X] {x : X} {S : Set X}
    (h : ¬ AccPt x (𝓟 S)) : ∃ V ∈ 𝓝 x, ∀ y ∈ V, y ∈ S → y = x := by
  rw [accPt_iff_nhds] at h
  push Not at h
  obtain ⟨V, hV, h⟩ := h
  exact ⟨V, hV, fun y hy hyS => h y ⟨hy, hyS⟩⟩

theorem exists_U {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [MetrizableSpace X]
    (hX : IsTopologicalBasis {s : Set X | IsClopen s}) (D : Set X) (hDc : D.Countable)
    (hDne : D.Nonempty) (hD : ∀ x : X, ∃ V ∈ 𝓝 x, ∀ y ∈ V, y ∈ D → y = x) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, IsClopen (K n)) ∧ D ⊆ ⋃ n, K n ∧
      IsClosed (⋃ n, K n) := by
  let _ := metrizableSpaceMetric X
  obtain ⟨f, hf⟩ := hDc.exists_eq_range hDne
  have hex : ∀ n, ∃ K, IsCompact K ∧ IsClopen K ∧ f n ∈ K ∧
      K ⊆ Metric.ball (f n) (1 / ((n : ℝ) + 1)) := fun n =>
    exists_compact_clopen hX Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
  choose K hKc hKcl hfK hKb using hex
  refine ⟨K, hKc, hKcl, ?_, ?_⟩
  · rw [hf]; rintro _ ⟨n, rfl⟩; exact Set.mem_iUnion.2 ⟨n, hfK n⟩
  · refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨V, hV, hVD⟩ := hD x
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    by_contra hxU
    have hcl : IsClosed (⋃ n ∈ Finset.range (N + 1), K n) :=
      (Finset.isCompact_biUnion _ (fun n _ => hKc n)).isClosed
    have hxF : x ∉ ⋃ n ∈ Finset.range (N + 1), K n := fun h => hxU (by
      obtain ⟨n, -, hn⟩ := Set.mem_iUnion₂.1 h
      exact Set.mem_iUnion.2 ⟨n, hn⟩)
    have hW : Metric.ball x (ε / 2) ∩ (⋃ n ∈ Finset.range (N + 1), K n)ᶜ ∈ 𝓝 x :=
      inter_mem (Metric.ball_mem_nhds x (half_pos hε)) (hcl.isOpen_compl.mem_nhds hxF)
    obtain ⟨y, ⟨hy1, hy2⟩, hyU⟩ := mem_closure_iff_nhds.1 hx _ hW
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hyU
    have hnN : N < n := by
      by_contra hle
      exact hy2 (Set.mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (by omega), hn⟩)
    have h1 : dist y (f n) < ε / 2 := by
      have h0 := hKb n hn
      rw [Metric.mem_ball] at h0
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ n := by exact_mod_cast hnN.le
        linarith
      linarith
    have h3 : dist (f n) x < ε := by
      have h4 := dist_triangle (f n) y x
      rw [Metric.mem_ball] at hy1
      rw [dist_comm] at h1
      linarith
    have hfn : f n = x := hVD _ (hεV (Metric.mem_ball.2 h3)) (hf ▸ Set.mem_range_self n)
    exact hxU (Set.mem_iUnion.2 ⟨n, hfn ▸ hfK n⟩)

theorem build {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [MetrizableSpace X]
    (hX : IsTopologicalBasis {s : Set X | IsClopen s}) (A B : Set X) (hAi : A.Infinite)
    (hBi : B.Infinite) (hA : ∀ x : X, ¬ AccPt x (𝓟 A)) (hB : ∀ x : X, ¬ AccPt x (𝓟 B))
    (K : ℕ → Set X) (hKc : ∀ n, IsCompact (K n)) (hKcl : ∀ n, IsClopen (K n))
    (U : Set X) (hU : U = ⋃ n, K n) (hUcl : IsClosed U) (hAU : A ⊆ U) (hBU : B ⊆ U) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (e : X → Y),
      IsEmbedding e ∧
      (Set.range e)ᶜ.Countable ∧
      (Set.range e)ᶜ.Nonempty ∧
      (∀ y : Y, ¬ AccPt y (𝓟 (Set.range e)ᶜ)) ∧
      LocallyCompactSpace Y ∧
      MetrizableSpace Y ∧
      IsTopologicalBasis {s : Set Y | IsClopen s} ∧
      ∀ y ∈ (Set.range e)ᶜ, AccPt y (𝓟 (e '' A)) ∧ AccPt y (𝓟 (e '' B)) := by
  classical
  have hKU : ∀ n, K n ⊆ U := fun n => by rw [hU]; exact Set.subset_iUnion K n
  have hUo : IsOpen U := by rw [hU]; exact isOpen_iUnion (fun n => (hKcl n).isOpen)
  let K' : ℕ → Set U := fun n => Subtype.val ⁻¹' K n
  have hK'o : ∀ n, IsOpen (K' n) := fun n => (hKcl n).isOpen.preimage continuous_subtype_val
  have hK'c : ∀ n, IsCompact (K' n) := fun n => by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have : Subtype.val '' (K' n) = K n := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, h, rfl⟩; exact h
      · intro hx; exact ⟨⟨x, hKU n hx⟩, hx, rfl⟩
    rw [this]; exact hKc n
  have hcov : ⋃ n, K' n = Set.univ := by
    ext ⟨x, hx⟩
    simp only [K', Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    rw [hU] at hx
    exact Set.mem_iUnion.1 hx
  have : LocallyCompactSpace U := hUo.locallyCompactSpace
  have : LocallyCompactSpace (Uᶜ : Set X) := hUo.isClosed_compl.locallyCompactSpace
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.1
    (by rw [hU]; exact isSigmaCompact_iUnion_of_isCompact K hKc)
  have : SecondCountableTopology U := by
    let _ := metrizableSpaceMetric X
    infer_instance
  have : SecondCountableTopology (OnePoint U) := op_secondCountable K' hK'c hK'o hcov
  have : MetrizableSpace (OnePoint U) := metrizableSpace_of_t3_secondCountable _
  have : LocallyCompactSpace ((Uᶜ : Set X) ⊕ OnePoint U) := sum_locallyCompact _ _
  have : MetrizableSpace ((Uᶜ : Set X) ⊕ OnePoint U) := sum_metrizable _ _
  let e : X → (Uᶜ : Set X) ⊕ OnePoint U := fun x =>
    if h : x ∈ U then Sum.inr (OnePoint.some ⟨x, h⟩) else Sum.inl ⟨x, h⟩
  have he1 : ∀ x (h : x ∈ U), e x = Sum.inr (OnePoint.some ⟨x, h⟩) := fun x h => dif_pos h
  have he2 : ∀ x (h : x ∉ U), e x = Sum.inl ⟨x, h⟩ := fun x h => dif_neg h
  have hcont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x ∈ U
    · have hc : ContinuousOn e U := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : U.domRestrict e = fun x => Sum.inr (OnePoint.some x) := by
          funext ⟨x, hx⟩; exact he1 x hx
        rw [this]; exact continuous_inr.comp OnePoint.continuous_coe
      exact hc.continuousAt (hUo.mem_nhds h)
    · have hc : ContinuousOn e Uᶜ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (Uᶜ).domRestrict e = fun x => Sum.inl x := by
          funext ⟨x, hx⟩; exact he2 x hx
        rw [this]; exact continuous_inl
      exact hc.continuousAt (hUcl.isOpen_compl.mem_nhds h)
  have hinj : Function.Injective e := by
    intro x y hxy
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · rw [he1 x hx, he1 y hy] at hxy
      exact congrArg Subtype.val (OnePoint.coe_injective (Sum.inr_injective hxy))
    · rw [he1 x hx, he2 y hy] at hxy; exact absurd hxy (by simp)
    · rw [he2 x hx, he1 y hy] at hxy; exact absurd hxy (by simp)
    · rw [he2 x hx, he2 y hy] at hxy
      exact congrArg Subtype.val (Sum.inl_injective hxy)
  have hopen : IsOpenMap e := by
    intro O hO
    rw [isOpen_sum_iff]
    constructor
    · have : Sum.inl ⁻¹' (e '' O) = (Subtype.val ⁻¹' O : Set (Uᶜ : Set X)) := by
        ext ⟨x, hx⟩
        constructor
        · rintro ⟨y, hy, hey⟩
          by_cases h : y ∈ U
          · rw [he1 y h] at hey; exact absurd hey (by simp)
          · rw [he2 y h] at hey
            have hyx : y = x := congrArg Subtype.val (Sum.inl_injective hey)
            show x ∈ O
            rw [← hyx]; exact hy
        · intro hxO; exact ⟨x, hxO, he2 x hx⟩
      rw [this]; exact hO.preimage continuous_subtype_val
    · have : Sum.inr ⁻¹' (e '' O) = OnePoint.some '' (Subtype.val ⁻¹' O : Set U) := by
        ext z
        constructor
        · rintro ⟨y, hy, hey⟩
          by_cases h : y ∈ U
          · rw [he1 y h] at hey; exact ⟨⟨y, h⟩, hy, Sum.inr_injective hey⟩
          · rw [he2 y h] at hey; exact absurd hey (by simp)
        · rintro ⟨⟨x, hx⟩, hxO, rfl⟩; exact ⟨x, hxO, he1 x hx⟩
      rw [this, OnePoint.isOpen_image_coe]; exact hO.preimage continuous_subtype_val
  have hrange : (Set.range e)ᶜ = {Sum.inr OnePoint.infty} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · intro hy
      rcases y with ⟨x, hx⟩ | z
      · exact absurd ⟨x, he2 x hx⟩ hy
      · induction z using OnePoint.rec with
        | infty => rfl
        | coe x => exact absurd ⟨x.1, he1 x.1 x.2⟩ hy
    · rintro rfl ⟨x, hx⟩
      by_cases h : x ∈ U
      · rw [he1 x h] at hx; exact OnePoint.coe_ne_infty _ (Sum.inr_injective hx)
      · rw [he2 x h] at hx; exact absurd hx (by simp)
  have hacc : ∀ S : Set X, S.Infinite → (∀ x, ¬ AccPt x (𝓟 S)) → S ⊆ U →
      AccPt (Sum.inr OnePoint.infty : (Uᶜ : Set X) ⊕ OnePoint U) (𝓟 (e '' S)) := by
    intro S hSi hS hSU
    rw [accPt_iff_nhds]
    intro V hV
    obtain ⟨s, hsV, hso, hs⟩ := mem_nhds_iff.1 (continuous_inr.continuousAt hV)
    obtain ⟨-, hcp⟩ := (OnePoint.isOpen_iff_of_mem hs).1 hso
    have hcp' : IsCompact (Subtype.val '' ((OnePoint.some : U → OnePoint U) ⁻¹' s)ᶜ) :=
      hcp.image continuous_subtype_val
    have hns : ¬ S ⊆ Subtype.val '' ((OnePoint.some : U → OnePoint U) ⁻¹' s)ᶜ := fun hsub => by
      obtain ⟨x, -, hx⟩ := hSi.exists_accPt_of_subset_isCompact hcp' hsub
      exact hS x hx
    obtain ⟨a, haS, ha⟩ := Set.not_subset.1 hns
    have haU := hSU haS
    have has : OnePoint.some (⟨a, haU⟩ : U) ∈ s := by
      by_contra h
      exact ha ⟨⟨a, haU⟩, h, rfl⟩
    refine ⟨e a, ⟨?_, a, haS, rfl⟩, ?_⟩
    · rw [he1 a haU]; exact hsV has
    · rw [he1 a haU]; intro h; exact OnePoint.coe_ne_infty _ (Sum.inr_injective h)
  have hnoacc : ∀ y, ¬ AccPt y
      (𝓟 ({Sum.inr OnePoint.infty} : Set ((Uᶜ : Set X) ⊕ OnePoint U))) := by
    intro y hy
    rw [accPt_iff_nhds] at hy
    by_cases h : y = Sum.inr OnePoint.infty
    · obtain ⟨z, ⟨-, hz⟩, hzy⟩ := hy Set.univ univ_mem
      exact hzy (hz.trans h.symm)
    · obtain ⟨z, ⟨hz1, hz⟩, hzy⟩ :=
        hy {Sum.inr OnePoint.infty}ᶜ (isOpen_compl_singleton.mem_nhds h)
      exact hz1 hz
  refine ⟨(Uᶜ : Set X) ⊕ OnePoint U, inferInstance, e,
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen).isEmbedding,
    ?_, ?_, ?_, inferInstance, inferInstance,
    sum_clopenBasis (subtype_clopenBasis hX _)
      (op_clopenBasis K' hK'c hK'o hcov (subtype_clopenBasis hX _)), ?_⟩
  · rw [hrange]; exact Set.countable_singleton _
  · rw [hrange]; exact Set.singleton_nonempty _
  · rw [hrange]; exact hnoacc
  · intro y hy
    rw [hrange] at hy
    obtain rfl := Set.mem_singleton_iff.1 hy
    exact ⟨hacc A hAi hA hAU, hacc B hBi hB hBU⟩

end Mo179002

theorem OMA.solution : type_of% @OMA.S_mo_179002.main := by
  intro X _ _ _ hX A B hAi hAc hBi hBc hA hB
  have hD : ∀ x : X, ∃ V ∈ 𝓝 x, ∀ y ∈ V, y ∈ A ∪ B → y = x := by
    intro x
    obtain ⟨V1, hV1, h1⟩ := Mo179002.not_accPt_nhds (hA x)
    obtain ⟨V2, hV2, h2⟩ := Mo179002.not_accPt_nhds (hB x)
    exact ⟨V1 ∩ V2, inter_mem hV1 hV2, fun y hy hyD => hyD.elim (h1 y hy.1) (h2 y hy.2)⟩
  obtain ⟨K, hKc, hKcl, hDU, hUcl⟩ := Mo179002.exists_U hX (A ∪ B) (hAc.union hBc)
    (hAi.nonempty.mono Set.subset_union_left) hD
  exact Mo179002.build hX A B hAi hBi hA hB K hKc hKcl _ rfl hUcl
    (Set.subset_union_left.trans hDU) (Set.subset_union_right.trans hDU)
