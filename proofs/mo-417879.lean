import OMAStatements.S_mo_417879
import Mathlib

open Set Filter Topology OMA.S_mo_417879

namespace OMA.P_mo_417879

private theorem localHomeomorph_pullback_fst
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {s : A → C} {r : B → C} (hs : Continuous s) (hr : IsLocalHomeomorph r) :
    IsLocalHomeomorph (fun p : {p : A × B // r p.2 = s p.1} => p.1.1) := by
  let P := {p : A × B // r p.2 = s p.1}
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro p
  let e := hr.localInverseAt p.1.2
  let U : Set P := (fun q : P => q.1.2) ⁻¹' e.target
  let V : Set A := s ⁻¹' e.source
  have hU : IsOpen U := e.open_target.preimage (continuous_snd.comp continuous_subtype_val)
  have hV : IsOpen V := e.open_source.preimage hs
  refine ⟨U, hU.mem_nhds (hr.self_mem_localInverseAt_target (x := p.1.2)), ?_⟩
  have intoV (q : U) : q.1.1.1 ∈ V := by
    change s q.1.1.1 ∈ e.source
    rw [← q.1.2, ← congrFun (hr.localInverseAt_symm p.1.2)]
    exact e.map_target q.2
  have section_eq (a : V) : r (e (s a)) = s a :=
    hr.apply_localInverseAt_of_mem (x := p.1.2) a.2
  let homeo : U ≃ₜ V := {
    toFun := fun q => ⟨q.1.1.1, intoV q⟩
    invFun := fun a => ⟨⟨(a, e (s a)), section_eq a⟩, e.map_source a.2⟩
    left_inv := by
      intro q
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      · change e (s q.1.1.1) = q.1.1.2
        rw [← q.1.2, ← congrFun (hr.localInverseAt_symm p.1.2)]
        exact e.right_inv q.2
    right_inv := fun _ => Subtype.ext rfl
    continuous_toFun :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := by
      have hc : Continuous (fun a : V => e (s a)) :=
        e.continuousOn.comp_continuous (hs.comp continuous_subtype_val) fun a => a.2
      exact ((continuous_subtype_val.prodMk hc).subtype_mk _).subtype_mk _
  }
  exact hV.isOpenEmbedding_subtypeVal.comp homeo.isOpenEmbedding

private theorem finite_compact_fiber
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {m : X → Y} (hm : IsLocalHomeomorph m)
    {K : Set X} (hK : IsCompact K) (y : Y) :
    (K ∩ m ⁻¹' {y}).Finite := by
  refine (hK.inter_right (isClosed_singleton.preimage hm.continuous)).finite ?_
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
  obtain ⟨U, hU, hxU, hinj⟩ := hm.isLocallyInjective x
  refine ⟨U, hU, ?_⟩
  ext z
  constructor
  · intro hz
    exact mem_singleton_iff.mpr (hinj hz.1 hxU (hz.2.2.trans hx.2.symm))
  · intro hz
    have hzx : z = x := mem_singleton_iff.mp hz
    subst z
    exact ⟨hxU, hx⟩

private theorem continuous_finsum_on_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {m : X → Y} (hm : IsLocalHomeomorph m)
    {K : Set X} (hK : IsCompact K) {h : X → ℂ} (hh : Continuous h)
    (hs : Function.support h ⊆ K) :
    Continuous (fun y => ∑ᶠ x : {x : X // m x = y}, h x) := by
  classical
  rw [continuous_iff_continuousAt]
  intro y₀
  let E := K ∩ m ⁻¹' {y₀}
  let : Fintype E := (finite_compact_fiber hm hK y₀).fintype
  let chart (i : E) := hm.localInverseAt i.1
  have center (i : E) : m i.1 = y₀ := i.2.2
  have source_mem (i : E) : y₀ ∈ (chart i).source := by
    rw [← center i]
    exact hm.apply_self_mem_localInverseAt_source (x := i.1)
  have at_center (i : E) : chart i y₀ = i.1 := by
    rw [← center i]
    exact hm.localInverseAt_apply_self (x := i.1)
  have chart_cont (i : E) : ContinuousAt (chart i) y₀ :=
    ((chart i).continuousOn y₀ (source_mem i)).continuousAt
      ((chart i).open_source.mem_nhds (source_mem i))
  have source_eventually : ∀ᶠ y in 𝓝 y₀, ∀ i : E, y ∈ (chart i).source :=
    Filter.eventually_all.mpr fun i => (chart i).open_source.mem_nhds (source_mem i)
  have distinct_eventually :
      ∀ᶠ y in 𝓝 y₀, ∀ i j : E, i ≠ j → chart i y ≠ chart j y := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hne => (hne hij).elim
    · have hsep : chart i y₀ ≠ chart j y₀ := by
        rw [at_center, at_center]
        exact fun he => hij (Subtype.ext he)
      have hcont : ContinuousAt (fun y => (chart i y, chart j y)) y₀ :=
        (chart_cont i).prodMk (chart_cont j)
      have hmem : (chart i y₀, chart j y₀) ∈ (diagonal X)ᶜ := hsep
      exact (hcont.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds hmem)).mono
        fun _ hne _ => hne
  let U := ⋃ i : E, (chart i).target
  have hU : IsOpen U := isOpen_iUnion fun i => (chart i).open_target
  have cover_eventually : ∀ᶠ y in 𝓝 y₀, y ∉ m '' (K \ U) := by
    have hclosed := ((hK.diff hU).image hm.continuous).isClosed
    apply hclosed.isOpen_compl.mem_nhds
    rintro ⟨x, hx, he⟩
    let i : E := ⟨x, hx.1, he⟩
    exact hx.2 (mem_iUnion.mpr ⟨i, hm.self_mem_localInverseAt_target⟩)
  have hsum_cont : ContinuousAt (fun y => ∑ i : E, h (chart i y)) y₀ := by
    exact tendsto_finsetSum Finset.univ fun i _ => hh.continuousAt.comp (chart_cont i)
  apply hsum_cont.congr
  filter_upwards [source_eventually, distinct_eventually, cover_eventually] with y hy hdistinct hcover
  let branch : E ↪ {x : X // m x = y} := {
    toFun := fun i => ⟨chart i y, hm.apply_localInverseAt_of_mem (hy i)⟩
    inj' := by
      intro i j he
      by_contra hne
      exact hdistinct i j hne (congrArg Subtype.val he)
  }
  symm
  rw [finsum_eq_finsetSum_of_support_subset _ (s := Finset.univ.map branch)]
  · rw [Finset.sum_map]
    rfl
  · intro q hq
    have hqK : q.1 ∈ K := hs hq
    have hqU : q.1 ∈ U := by
      by_contra hnot
      exact hcover ⟨q.1, ⟨hqK, hnot⟩, q.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hqU
    refine Finset.mem_map.mpr ⟨i, Finset.mem_univ _, Subtype.ext ?_⟩
    have he : chart i (m q.1) = q.1 := by
      rw [← congrFun (hm.localInverseAt_symm i.1)]
      exact (chart i).right_inv hi
    exact (congrArg (fun z => chart i z) q.2).symm.trans he

end OMA.P_mo_417879

open OMA.P_mo_417879 in
theorem OMA.solution : type_of% @OMA.S_mo_417879.main := by
  intro O groupoid objectTopology arrowTopology hausdorff hs hr hunit _ hm f g hf hg hcf hcg
  have hfst : IsLocalHomeomorph (fun p : Composable O => p.1.1) :=
    localHomeomorph_pullback_fst hs.continuous hr
  have hcomp : IsLocalHomeomorph ((target : Arrow O → O) ∘ multiply) := by
    change IsLocalHomeomorph (target ∘ fun p : Composable O => p.1.1)
    exact hr.comp hfst
  have hmul : IsLocalHomeomorph (multiply : Composable O → Arrow O) :=
    IsLocalHomeomorph.of_comp hcomp hr hm
  let K := (Subtype.val : Composable O → Arrow O × Arrow O) ⁻¹' (tsupport f ×ˢ tsupport g)
  have hclosed : IsClosed {p : Arrow O × Arrow O | target p.2 = source p.1} := by
    have : T2Space O :=
      (Topology.IsEmbedding.of_leftInverse (f := source) (g := unit) (fun _ => rfl)
        hs.continuous hunit).t2Space
    exact isClosed_eq (hr.continuous.comp continuous_snd) (hs.continuous.comp continuous_fst)
  have hK : IsCompact K :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (IsCompact.prod hcf hcg)
  unfold convolution
  refine continuous_finsum_on_fibers hmul hK
    (h := fun p => f p.1.1 * g p.1.2) ?_ ?_
  · exact (hf.comp (continuous_fst.comp continuous_subtype_val)).mul
      (hg.comp (continuous_snd.comp continuous_subtype_val))
  · intro p hp
    change f p.1.1 * g p.1.2 ≠ 0 at hp
    exact ⟨subset_tsupport f (fun he => hp (by rw [he, zero_mul])),
      subset_tsupport g (fun he => hp (by rw [he, mul_zero]))⟩
