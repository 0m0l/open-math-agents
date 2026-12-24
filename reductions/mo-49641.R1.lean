import OMAStatements.S_mo_49641

-- Credit: @bigdegenenergy
namespace OMA.R_mo_49641_R1

open Set
open scoped Manifold ContDiff
open OMA.S_mo_49641 (Plurisubharmonic SteinOn)

/-- A holomorphic selector makes the base a retract of the strip. This case
needs neither plurisubharmonicity nor an a priori Hausdorff assumption. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (a b : X → EReal),
    SteinOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ))
      {q : ℂ × X | a q.2 < (q.1.im : EReal) ∧ (q.1.im : EReal) < -b q.2} →
    (∃ g : X → ℂ, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ g ∧
      ∀ p, a p < ((g p).im : EReal) ∧ ((g p).im : EReal) < -b p) →
    SteinOn 𝓘(ℂ, Fin n → ℂ) (univ : Set X)

/-- Without a selector, Hausdorffness is a separate obligation. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    (a b : X → EReal),
    Plurisubharmonic (E := Fin n → ℂ) a →
    Plurisubharmonic (E := Fin n → ℂ) b →
    (∀ p, a p < -b p) →
    SteinOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ))
      {q : ℂ × X | a q.2 < (q.1.im : EReal) ∧ (q.1.im : EReal) < -b q.2} →
    (¬ ∃ g : X → ℂ, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ g ∧
      ∀ p, a p < ((g p).im : EReal) ∧ ((g p).im : EReal) < -b p) →
    T2Space X

/-- Global holomorphic functions must separate points in the Hausdorff
no-selector case. -/
def H3 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    (a b : X → EReal),
    Plurisubharmonic (E := Fin n → ℂ) a →
    Plurisubharmonic (E := Fin n → ℂ) b →
    (∀ p, a p < -b p) →
    SteinOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ))
      {q : ℂ × X | a q.2 < (q.1.im : EReal) ∧ (q.1.im : EReal) < -b q.2} →
    (¬ ∃ g : X → ℂ, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ g ∧
      ∀ p, a p < ((g p).im : EReal) ∧ ((g p).im : EReal) < -b p) →
    T2Space X →
    ∀ x y : X, x ≠ y →
      ∃ f : X → ℂ, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ f ∧ f x ≠ f y

/-- Compactness of the base hull in the Hausdorff no-selector case, without
assuming holomorphic separation. -/
def H4 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    (a b : X → EReal),
    Plurisubharmonic (E := Fin n → ℂ) a →
    Plurisubharmonic (E := Fin n → ℂ) b →
    (∀ p, a p < -b p) →
    SteinOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ))
      {q : ℂ × X | a q.2 < (q.1.im : EReal) ∧ (q.1.im : EReal) < -b q.2} →
    (¬ ∃ g : X → ℂ, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ g ∧
      ∀ p, a p < ((g p).im : EReal) ∧ ((g p).im : EReal) < -b p) →
    T2Space X →
    ∀ K : Set X, IsCompact K → IsCompact
      {x : X | ∀ f : X → ℂ, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ f →
        ∃ y ∈ K, ‖f x‖ ≤ ‖f y‖}

lemma holomorphic_retract_case : H1 := by
  intro n X _ _ a b hΩ hsel
  let Ω : Set (ℂ × X) :=
    {q | a q.2 < (q.1.im : EReal) ∧ (q.1.im : EReal) < -b q.2}
  change SteinOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ)) Ω at hΩ
  obtain ⟨_, hTΩ, hSepΩ, hHullΩ⟩ := hΩ
  obtain ⟨g, hg, hgmem⟩ := hsel
  let G : X → ℂ × X := fun p => (g p, p)
  have hG : ContMDiff 𝓘(ℂ, Fin n → ℂ) (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ)) ∞ G :=
    hg.prodMk contMDiff_id
  have hGmem (p : X) : G p ∈ Ω := hgmem p
  have hGinj : Function.Injective G := fun _ _ h => congrArg Prod.snd h
  letI : T2Space Ω := hTΩ
  letI : T2Space X := T2Space.of_injective_continuous
    (f := fun p => (⟨G p, hGmem p⟩ : Ω))
    (fun _ _ h => hGinj (congrArg Subtype.val h))
    (hG.continuous.subtype_mk hGmem)
  refine ⟨isOpen_univ, inferInstance, ?_, ?_⟩
  · intro x _ y _ hxy
    obtain ⟨F, hF, hFxy⟩ := hSepΩ (G x) (hGmem x) (G y) (hGmem y)
      (fun h => hxy (hGinj h))
    exact ⟨F ∘ G, (hF.comp_contMDiff hG hGmem).contMDiffOn, hFxy⟩
  · intro K _ hK
    have hGK : G '' K ⊆ Ω := by
      rintro _ ⟨x, _, rfl⟩
      exact hGmem x
    let L : Set (ℂ × X) :=
      {q ∈ Ω | ∀ F : ℂ × X → ℂ,
        ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ) ∞ F Ω →
        ∃ r ∈ G '' K, ‖F q‖ ≤ ‖F r‖}
    have hL : IsCompact L := hHullΩ _ hGK (hK.image hG.continuous)
    -- The graph equation vanishes on the compact graph image, hence on its hull.
    have hGraph (q : ℂ × X) (hq : q ∈ L) : q = G q.2 := by
      let D : ℂ × X → ℂ := fun r => r.1 - g r.2
      have hD : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ) ∞ D Ω :=
        (contMDiff_fst.sub (hg.comp contMDiff_snd)).contMDiffOn
      obtain ⟨r, ⟨y, _, rfl⟩, hr⟩ := hq.2 D hD
      have hzero : ‖D q‖ ≤ 0 := by simpa [D, G] using hr
      have heq : q.1 = g q.2 :=
        sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))
      exact Prod.ext heq rfl
    -- Pullback along snd and restriction along G identify the two hulls.
    have hImage : Prod.snd '' L =
        {x ∈ (univ : Set X) | ∀ f : X → ℂ,
          ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ f univ →
          ∃ y ∈ K, ‖f x‖ ≤ ‖f y‖} := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨mem_univ _, ?_⟩
        intro f hf
        have hF : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ) ∞
            (f ∘ Prod.snd) Ω :=
          ((contMDiffOn_univ.mp hf).comp contMDiff_snd).contMDiffOn
        obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ := hq.2 _ hF
        exact ⟨y, hy, hr⟩
      · intro hx
        refine ⟨G x, ⟨hGmem x, ?_⟩, rfl⟩
        intro F hF
        obtain ⟨y, hy, hyF⟩ := hx.2 (F ∘ G) (hF.comp_contMDiff hG hGmem).contMDiffOn
        exact ⟨G y, ⟨y, hy, rfl⟩, hyF⟩
    rw [← hImage]
    exact hL.image continuous_snd

private lemma combine (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (n : ℕ) (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    (a b : X → EReal) (ha : Plurisubharmonic (E := Fin n → ℂ) a)
    (hb : Plurisubharmonic (E := Fin n → ℂ) b) (hab : ∀ p, a p < -b p)
    (hΩ : SteinOn (𝓘(ℂ).prod 𝓘(ℂ, Fin n → ℂ))
      {q : ℂ × X | a q.2 < (q.1.im : EReal) ∧ (q.1.im : EReal) < -b q.2}) :
    SteinOn 𝓘(ℂ, Fin n → ℂ) (univ : Set X) := by
  by_cases hs : ∃ g : X → ℂ, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ g ∧
      ∀ p, a p < ((g p).im : EReal) ∧ ((g p).im : EReal) < -b p
  · exact h1 n X a b hΩ hs
  · have : T2Space X := h2 n X a b ha hb hab hΩ hs
    refine ⟨isOpen_univ, inferInstance, ?_, ?_⟩
    · intro x _ y _ hxy
      obtain ⟨f, hf, hfxy⟩ := h3 n X a b ha hb hab hΩ hs inferInstance x y hxy
      exact ⟨f, hf.contMDiffOn, hfxy⟩
    · intro K _ hK
      simpa only [mem_univ, true_and, contMDiffOn_univ] using
        h4 n X a b ha hb hab hΩ hs inferInstance K hK

-- Second countability supplies a countable chart cover, hence a small copy
-- of the base. No separation axiom is used in constructing that copy.
private lemma small_of_charts {H : Type} {X : Type*} [TopologicalSpace H]
    [TopologicalSpace X] [SecondCountableTopology X] [ChartedSpace H X] : Small.{0} X := by
  classical
  let U : X → Set X := fun x => (chartAt H x).source
  obtain ⟨s, hs, hcover⟩ := LindelofSpace.elim_nhds_subcover U
    (fun x => (chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  have : Countable s := hs
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat s
  have hex (x : X) : ∃ i : s, x ∈ U i := by
    have hx : x ∈ ⋃ i ∈ s, U i := hcover.symm ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨his, hxi⟩ := mem_iUnion.mp hi
    exact ⟨⟨i, his⟩, hxi⟩
  let i (x : X) : s := (hex x).choose
  refine small_of_injective (f := fun x => (j (i x), chartAt H (i x : X) x)) ?_
  intro x y h
  have hi : i x = i y := hj (congrArg Prod.fst h)
  have hx : x ∈ (chartAt H (i x : X)).source := (hex x).choose_spec
  have hy : y ∈ (chartAt H (i y : X)).source := (hex y).choose_spec
  rw [← hi] at hy
  have hxy : chartAt H (i x : X) x = chartAt H (i y : X) y := congrArg Prod.snd h
  rw [← hi] at hxy
  exact (chartAt H (i x : X)).injOn hx hy hxy

private lemma pullback_psh {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
    {e : Y → X} (he : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ e)
    {a : X → EReal} (ha : Plurisubharmonic (E := Fin n → ℂ) a) :
    Plurisubharmonic (E := Fin n → ℂ) (a ∘ e) := by
  refine ⟨fun y => ha.1 (e y), UpperSemicontinuous.comp ha.2.1 he.continuous, ?_⟩
  intro d hd hd' h hh hh' hbound z hz
  exact ha.2.2 (e ∘ d) (he.continuous.comp_continuousOn hd) (he.comp_contMDiffOn hd')
    h hh hh' hbound z hz

private lemma pullback_stein {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H X] [ChartedSpace H Y] {I : ModelWithCorners ℂ E H}
    (e : Y ≃ₜ X) (he : ContMDiff I I ∞ e) (he' : ContMDiff I I ∞ e.symm)
    {s : Set X} (hs : SteinOn I s) : SteinOn I (e ⁻¹' s) := by
  obtain ⟨ho, ht, hsep, hconv⟩ := hs
  have : T2Space s := ht
  refine ⟨ho.preimage e.continuous, (e.sets rfl).isEmbedding.t2Space, ?_, ?_⟩
  · intro y hy z hz hyz
    obtain ⟨f, hf, hfy⟩ := hsep (e y) hy (e z) hz (fun h => hyz (e.injective h))
    exact ⟨f ∘ e, hf.comp he.contMDiffOn (fun _ h => h), hfy⟩
  · intro K hK hc
    let L : Set X := {x ∈ s | ∀ f : X → ℂ, ContMDiffOn I 𝓘(ℂ) ∞ f s →
      ∃ z ∈ e '' K, ‖f x‖ ≤ ‖f z‖}
    have hL : IsCompact L := hconv _ (image_subset_iff.mpr hK) (hc.image e.continuous)
    have hEq : e ⁻¹' L = {y ∈ e ⁻¹' s | ∀ f : Y → ℂ,
        ContMDiffOn I 𝓘(ℂ) ∞ f (e ⁻¹' s) → ∃ z ∈ K, ‖f y‖ ≤ ‖f z‖} := by
      ext y
      constructor
      · intro hy
        refine ⟨hy.1, ?_⟩
        intro f hf
        have hf' : ContMDiffOn I 𝓘(ℂ) ∞ (f ∘ e.symm) s :=
          hf.comp he'.contMDiffOn (fun x hx => by simpa using hx)
        obtain ⟨_, ⟨z, hz, rfl⟩, hle⟩ := hy.2 _ hf'
        exact ⟨z, hz, by simpa only [Function.comp_apply, e.symm_apply_apply] using hle⟩
      · intro hy
        refine ⟨hy.1, ?_⟩
        intro f hf
        obtain ⟨z, hz, hle⟩ := hy.2 (f ∘ e) (hf.comp he.contMDiffOn (fun _ h => h))
        exact ⟨e z, mem_image_of_mem _ hz, hle⟩
    rw [← hEq]
    exact e.isCompact_preimage.mpr hL

-- Transport the given complex atlas, then apply the geometric reduction on
-- the small copy. The target itself retains its original universe.
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_49641.main := by
  intro h1 h2 h3 h4 n X _ _ _ _ a b ha hb hab hΩ
  let E := Fin n → ℂ
  let I := 𝓘(ℂ, Fin n → ℂ)
  letI : Small.{0} X := small_of_charts (H := E)
  let Y := Shrink.{0} X
  let equiv : Y ≃ X := (equivShrink X).symm
  letI : TopologicalSpace Y := equiv.topologicalSpace
  let e : Y ≃ₜ X := equiv.homeomorph
  have : SecondCountableTopology Y := e.secondCountableTopology
  let transport := e.transOpenPartialHomeomorph (Z := E)
  letI : ChartedSpace E Y :=
    { atlas := transport '' atlas E X
      chartAt := fun y => transport (chartAt E (e y))
      mem_chart_source := fun y => mem_chart_source E (e y)
      chart_mem_atlas := fun y => mem_image_of_mem _ (chart_mem_atlas E (e y)) }
  have hcancel : e.symm.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph =
      OpenPartialHomeomorph.refl X := by
    rw [← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self]
    rfl
  have hGroup : HasGroupoid Y (contDiffGroupoid ∞ I) := by
    constructor
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    change (e.transOpenPartialHomeomorph c).symm.trans (e.transOpenPartialHomeomorph d) ∈ _
    rw [Homeomorph.transOpenPartialHomeomorph_eq_trans,
      Homeomorph.transOpenPartialHomeomorph_eq_trans,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm]
    change c.symm.trans ((e.symm.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph).trans d) ∈ _
    rw [hcancel, OpenPartialHomeomorph.refl_trans]
    exact HasGroupoid.compatible hc hd
  have : IsManifold I ∞ Y := { hGroup with }
  have he : ContMDiff I I ∞ e := by
    intro y
    let c := chartAt E (e y)
    let d := chartAt E y
    have hy : y ∈ d.source := mem_chart_source E y
    have hcy : c (e y) ∈ c.target := c.map_source (mem_chart_source E (e y))
    have hd : ContMDiffAt I I ∞ d y := contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hy)
    have hc : ContMDiffAt I I ∞ c.symm (d y) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hcy)
    apply (hc.comp y hd).congr_of_eventuallyEq
    filter_upwards [d.open_source.mem_nhds hy] with y' hy'
    exact (c.left_inv hy').symm
  have he' : ContMDiff I I ∞ e.symm := by
    intro x
    let c := chartAt E x
    let d := chartAt E (e.symm x)
    have hx : x ∈ c.source := mem_chart_source E x
    have hcx : c x ∈ d.target := by
      change c x ∈ (chartAt E (e (e.symm x))).target
      rw [e.apply_symm_apply]
      exact c.map_source hx
    have hc : ContMDiffAt I I ∞ c x := contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
    have hd : ContMDiffAt I I ∞ d.symm (c x) :=
      contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds hcx)
    apply (hd.comp x hc).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hx] with x' hx'
    change e.symm (x') = e.symm ((chartAt E (e (e.symm x))).symm (c x'))
    rw [e.apply_symm_apply]
    exact congrArg e.symm (c.left_inv hx').symm
  let ep := (Homeomorph.refl ℂ).prodCongr e
  have hep : ContMDiff (𝓘(ℂ).prod I) (𝓘(ℂ).prod I) ∞ ep :=
    contMDiff_fst.prodMk (he.comp contMDiff_snd)
  have hep' : ContMDiff (𝓘(ℂ).prod I) (𝓘(ℂ).prod I) ∞ ep.symm :=
    contMDiff_fst.prodMk (he'.comp contMDiff_snd)
  have hY := combine h1 h2 h3 h4 n Y (a ∘ e) (b ∘ e) (pullback_psh he ha)
    (pullback_psh he hb) (fun y => hab (e y)) (pullback_stein ep hep hep' hΩ)
  have hX : SteinOn I (univ : Set X) :=
    pullback_stein e.symm he' he (s := univ) hY
  have : T2Space (univ : Set X) := hX.2.1
  exact ⟨fun _ => hX, T2Space.of_injective_continuous
    (f := fun x => (⟨x, mem_univ x⟩ : (univ : Set X)))
    (fun _ _ h => congrArg Subtype.val h) (continuous_id.subtype_mk mem_univ)⟩

end OMA.R_mo_49641_R1
