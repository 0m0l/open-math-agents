import OMAReductions.R_mo_318788_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_318788 Set Filter
open Function (Surjective Injective)
open scoped Topology ContDiff

private noncomputable abbrev coord : Cn 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ

private def graph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : OpenPartialHomeomorph X Y) : Set (X × Y) := {p | p.1 ∈ f.source ∧ f p.1 = p.2}

private theorem graph_swap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : OpenPartialHomeomorph X Y) (x : X) (y : Y) :
    (y, x) ∈ closure (graph f.symm) ↔ (x, y) ∈ closure (graph f) := by
  have h : (Homeomorph.prodComm X Y) '' graph f = graph f.symm := by
    ext ⟨b, a⟩
    constructor
    · rintro ⟨⟨a', b'⟩, ⟨ha', hab⟩, h⟩
      change (b', a') = (b, a) at h
      cases h
      change f a = b at hab
      change b ∈ f.target ∧ f.symm b = a
      rw [← hab]
      exact ⟨f.map_source ha', f.left_inv ha'⟩
    · rintro ⟨hb, hba⟩
      change f.symm b = a at hba
      subst a
      exact ⟨(f.symm b, b), ⟨f.map_target hb, f.right_inv hb⟩, rfl⟩
  rw [← h, ← (Homeomorph.prodComm X Y).image_closure]
  constructor
  · rintro ⟨⟨a, b⟩, hm, he⟩
    change (b, a) = (y, x) at he
    cases he
    exact hm
  · intro hm
    exact ⟨(x, y), hm, rfl⟩

private theorem graph_on_source {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (f : OpenPartialHomeomorph X Y) {x : X} {y : Y}
    (hx : x ∈ f.source) (h : (x,y) ∈ closure (graph f)) : f x = y := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hne
  have hf := f.continuousOn.continuousAt (f.open_source.mem_nhds hx)
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp
    (inter_mem (f.open_source.mem_nhds hx) (hf.preimage_mem_nhds (hU.mem_nhds hxU)))
  obtain ⟨⟨a,b⟩, hab, ⟨ha, he⟩⟩ := mem_closure_iff.mp h (W ×ˢ V) (hW.prod hV) ⟨hxW, hyV⟩
  exact (disjoint_left.mp hd) (hWsub hab.1).2 (he.symm ▸ hab.2)

private theorem chart_nhds {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (e : OpenPartialHomeomorph X E) {x : X} (hx : x ∈ e.source)
    {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    IsOpen (e.target ∩ e.symm ⁻¹' U) ∧ e x ∈ e.target ∩ e.symm ⁻¹' U := by
  exact ⟨e.symm.continuousOn.isOpen_inter_preimage e.open_target hU,
    e.map_source hx, by simpa only [mem_preimage, e.left_inv hx]⟩

private theorem local_isolation {X : Type} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (Cn 1)) {x : X} (hx : x ∈ e.source) {S : Set X}
    (hloc : LocalZeros e.target (e.symm ⁻¹' S))
    (hinter : ∀ U : Set X, IsOpen U → x ∈ U → ¬ U ⊆ S) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ∩ S ⊆ {x} := by
  obtain ⟨W, r, F, hW, hxW, hWt, hF, hzero⟩ := hloc (e x) (e.map_source hx)
  let z := coord (e x)
  let G : ℂ → Cn r := F ∘ coord.symm
  have hz : coord.symm z = e x := coord.symm_apply_apply _
  have hG : AnalyticAt ℂ G z := by
    have hF' : AnalyticAt ℂ F (coord.symm z) := by
      rw [hz]
      exact ((hF _ hxW).contDiffAt (hW.mem_nhds hxW)).analyticAt
    exact hF'.comp (x := z) (by exact coord.symm.toContinuousLinearMap.analyticAt z)
  have hno : ¬ ∀ᶠ w in 𝓝 z, G w = 0 := by
    intro hv
    obtain ⟨U, hUs, hU, hzU⟩ := mem_nhds_iff.mp hv
    let T : Set (Cn 1) := W ∩ coord ⁻¹' U
    have hT : IsOpen T := hW.inter (hU.preimage coord.continuous)
    have ht : T ⊆ e.target := fun _ hw => hWt hw.1
    have hzT : e x ∈ T := ⟨hxW, hzU⟩
    apply hinter (e.symm '' T) (e.symm.isOpen_image_of_subset_source hT ht)
    · exact ⟨e x, hzT, e.left_inv hx⟩
    · rintro _ ⟨w, hw, rfl⟩
      apply (hzero w hw.1).mpr
      have hh : G (coord w) = 0 := hUs hw.2
      simpa only [G, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hh
  have hh := hG.eventually_eq_zero_or_eventually_ne_zero.resolve_left hno
  obtain ⟨U, hUz, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hh
  obtain ⟨D, hDU, hD, hzD⟩ := mem_nhds_iff.mp hUz
  let T : Set (Cn 1) := W ∩ coord ⁻¹' D
  have hT : IsOpen T := hW.inter (hD.preimage coord.continuous)
  have ht : T ⊆ e.target := fun _ hw => hWt hw.1
  refine ⟨e.symm '' T, e.symm.isOpen_image_of_subset_source hT ht,
    ⟨e x, ⟨hxW, hzD⟩, e.left_inv hx⟩, ?_⟩
  rintro _ ⟨⟨w, hw, rfl⟩, hwS⟩
  have he : coord w = z := by
    by_contra hn
    have hne := hUs (show coord w ∈ U ∩ {z}ᶜ from ⟨hDU hw.2, hn⟩)
    apply hne
    simpa only [G, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using (hzero w hw.1).mp hwS
  have : w = e x := coord.injective he
  subst w
  simpa only [mem_singleton_iff] using e.left_inv hx

private theorem one_opens_not_singleton {X : Type} [TopologicalSpace X]
    {m : ℕ} {e : Charts X 1 m} (he : ComplexAtlas e) {x : X} :
    ¬ IsOpen ({x} : Set X) := by
  intro h
  obtain ⟨i, hi⟩ := he.1 x
  have ho := (chart_nhds (e i) hi h (mem_singleton x)).1
  have heq : (e i).target ∩ (e i).symm ⁻¹' {x} = {e i x} := by
    ext w
    constructor
    · intro hw
      have hh : (e i).symm w = x := hw.2
      rw [← hh, (e i).right_inv hw.1]
      exact mem_singleton _
    · rintro (rfl : w = e i x)
      exact (chart_nhds (e i) hi h (mem_singleton x)).2
  rw [heq] at ho
  have hopen := coord.toHomeomorph.isOpenMap _ ho
  rw [image_singleton] at hopen
  exact (not_isOpen_singleton (_ : ℂ)) hopen

private theorem punctured_ball (z : Cn 1) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball z r \ {z}) := by
  let b := OpenPartialHomeomorph.univBall z r
  have hs : b.source = univ := OpenPartialHomeomorph.univBall_source z r
  have ht : b.target = Metric.ball z r := OpenPartialHomeomorph.univBall_target z hr
  have hz : b 0 = z := OpenPartialHomeomorph.univBall_apply_zero z r
  have hrank : 1 < Module.rank ℝ (Cn 1) := by
    rw [(coord.toLinearEquiv.restrictScalars ℝ).rank_eq, Complex.rank_real_complex]
    norm_num
  have him : b '' ({0}ᶜ : Set (Cn 1)) = Metric.ball z r \ {z} := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ b.source := by simp [hs]
      refine ⟨ht ▸ b.map_source ha', ?_⟩
      intro h
      exact ha (b.injOn ha' (by simp [hs]) (h.trans hz.symm))
    · rintro ⟨hw, hwz⟩
      have hw' : w ∈ b.target := ht.symm ▸ hw
      refine ⟨b.symm w, ?_, b.right_inv hw'⟩
      intro he
      exact hwz (by rw [← b.right_inv hw', show b.symm w = 0 from he, hz]; exact mem_singleton _)
  rw [← him]
  exact (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected.image _
    (OpenPartialHomeomorph.continuous_univBall z r).continuousOn

private theorem source_preconnected {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {m l : ℕ} {e : Charts X 1 m} {g : Charts Y 1 l} (he : ComplexAtlas e)
    {f : OpenPartialHomeomorph X Y} (hf : HolomorphicOffAnalyticSet e g f)
    (x : X) (U : Set X) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPreconnected (V ∩ f.source) := by
  obtain ⟨i, hi⟩ := he.1 x
  let c := e i
  obtain ⟨W, hW, hxW, hWs⟩ := local_isolation c hi (hf.2 i).1 (by
    intro D hD hxD hDS
    obtain ⟨a, haD, ha⟩ := hf.1.inter_open_nonempty D hD ⟨x, hxD⟩
    exact (hDS haD) ha)
  classical
  let A := if x ∈ f.source then (U ∩ W) ∩ f.source else U ∩ W
  have hA : IsOpen A := by
    dsimp [A]; split_ifs
    · exact (hU.inter hW).inter f.open_source
    · exact hU.inter hW
  have hxA : x ∈ A := by
    dsimp [A]; split_ifs with h
    · exact ⟨⟨hxU, hxW⟩, h⟩
    · exact ⟨hxU, hxW⟩
  obtain ⟨hO, hxO⟩ := chart_nhds c hi hA hxA
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp hO (c x) hxO
  let B := Metric.ball (c x) r
  let V := c.symm '' B
  have hBt : B ⊆ c.target := fun _ hw => (hrt hw).1
  have hVA : V ⊆ A := by rintro _ ⟨w, hw, rfl⟩; exact (hrt hw).2
  have hAUW : A ⊆ U ∩ W := by
    dsimp [A]; split_ifs
    · exact inter_subset_left
    · exact Subset.rfl
  refine ⟨V, c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBt,
    ⟨c x, Metric.mem_ball_self hr, c.left_inv hi⟩, fun a ha => (hAUW (hVA ha)).1, ?_⟩
  by_cases hs : x ∈ f.source
  · have hVs : V ⊆ f.source := fun a ha => (show a ∈ (U ∩ W) ∩ f.source from by
      simpa [A, hs] using hVA ha).2
    rw [inter_eq_left.mpr hVs]
    exact (IsPathConnected.isConnected (Metric.isPathConnected_ball (x := c x) hr)).isPreconnected.image
      _ (c.symm.continuousOn.mono hBt)
  · have heq : V ∩ f.source = c.symm '' (B \ {c x}) := by
      ext a
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, ha⟩
        refine ⟨w, ⟨hw, ?_⟩, rfl⟩
        rintro (rfl : w = c x)
        exact hs (c.left_inv hi ▸ ha)
      · rintro ⟨w, ⟨hw, hwx⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, ?_⟩
        by_contra hn
        have he : c.symm w = x := hWs ⟨(hAUW (hVA ⟨w, hw, rfl⟩)).2, hn⟩
        exact hwx (by rw [← he, c.right_inv (hBt hw)]; exact mem_singleton _)
    rw [heq]
    exact (punctured_ball (c x) hr).image _ (c.symm.continuousOn.mono (diff_subset.trans hBt))

private theorem fiber_isolation {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] {m l : ℕ} {e : Charts X 1 m} {g : Charts Y 1 l}
    (he : ComplexAtlas e) (hg : ComplexAtlas g) (f : OpenPartialHomeomorph X Y)
    (hd : Dense f.target)
    (ha : ∀ i j, LocalZeros ((e i).target ×ˢ (g j).target)
        {p | ((e i).symm p.1, (g j).symm p.2) ∈ closure (graph f)})
    (x : X) (y : Y) : ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      V ∩ {b | (x,b) ∈ closure (graph f)} ⊆ {y} := by
  obtain ⟨i, hi⟩ := he.1 x
  obtain ⟨j, hj⟩ := hg.1 y
  apply local_isolation (g j) hj
  · intro z hz
    obtain ⟨W, r, F, hW, hzW, hWT, hF, heq⟩ := ha i j ((e i) x,z) ⟨(e i).map_source hi,hz⟩
    let L : Cn 1 → Cn 1 × Cn 1 := fun w => (e i x,w)
    have hL : ContDiff ℂ ω L := contDiff_const.prodMk contDiff_id
    refine ⟨L ⁻¹' W, r, F ∘ L, hW.preimage hL.continuous, hzW,
      fun _ hw => (hWT hw).2, hF.comp hL.contDiffOn (fun _ h => h), ?_⟩
    intro w hw
    simpa [L, (e i).left_inv hi] using heq (L w) hw
  · intro U hU hyU hUS
    obtain ⟨b, hbU, hbt⟩ := hd.inter_open_nonempty U hU ⟨y, hyU⟩
    have hb : f.symm b = x := graph_on_source f.symm hbt ((graph_swap f x b).mpr (hUS hbU))
    have heq : U ∩ f.target = {b} := by
      ext a
      constructor
      · rintro ⟨haU, hat⟩
        have hax : f.symm a = x := graph_on_source f.symm hat ((graph_swap f x a).mpr (hUS haU))
        exact f.symm.injOn hat hbt (hax.trans hb.symm)
      · rintro (rfl : a = b)
        exact ⟨hbU, hbt⟩
    exact one_opens_not_singleton hg (heq ▸ hU.inter f.open_target)

private theorem graph_unique {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] (f : OpenPartialHomeomorph X Y)
    (hc : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ V : Set X,
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPreconnected (V ∩ f.source))
    (hi : ∀ (x : X) (y : Y), ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
      W ∩ {b | (x,b) ∈ closure (graph f)} ⊆ {y})
    {x : X} {y z : Y} (hy : (x,y) ∈ closure (graph f)) (hz : (x,z) ∈ closure (graph f)) : y = z := by
  obtain ⟨W, hW, hyW, hWi⟩ := hi x y
  obtain ⟨D, hD, hyD, hDW⟩ := normal_exists_closure_subset isClosed_singleton hW
    (singleton_subset_iff.mpr hyW)
  have hyD : y ∈ D := hyD (mem_singleton y)
  let K := closure D \ D
  have hK : IsClosed K := isClosed_closure.inter hD.isClosed_compl
  let U := (Prod.fst '' (closure (graph f) ∩ Prod.snd ⁻¹' K))ᶜ
  have hU : IsOpen U := (isClosedMap_fst_of_compactSpace _
    (isClosed_closure.inter (hK.preimage continuous_snd))).isOpen_compl
  have hxU : x ∈ U := by
    rintro ⟨⟨a,b⟩, ⟨hab,hb⟩, rfl⟩
    have he : b = y := hWi ⟨hDW hb.1, hab⟩
    exact hb.2 (he.symm ▸ hyD)
  obtain ⟨V, hV, hxV, hVU, hVs⟩ := hc x U hU hxU
  let I := f '' (V ∩ f.source)
  have hI : IsPreconnected I := hVs.image _ (f.continuousOn.mono inter_subset_right)
  have hID : (I ∩ D).Nonempty := by
    obtain ⟨⟨a,b⟩, hab, ⟨ha, he⟩⟩ := mem_closure_iff.mp hy (V ×ˢ D) (hV.prod hD) ⟨hxV, hyD⟩
    exact ⟨b, ⟨a, ⟨hab.1, ha⟩, he⟩, hab.2⟩
  have hsub : I ⊆ D := hI.subset_of_closure_inter_subset hD hID (by
    rintro b ⟨hb, ⟨a, ⟨haV, has⟩, rfl⟩⟩
    by_contra hbad
    exact hVU haV ⟨(a,f a), ⟨subset_closure ⟨has,rfl⟩, hb, hbad⟩, rfl⟩)
  have hzD : z ∈ closure D := by
    by_contra hbad
    obtain ⟨⟨a,b⟩, hab, ⟨ha, he⟩⟩ := mem_closure_iff.mp hz (V ×ˢ (closure D)ᶜ)
      (hV.prod isClosed_closure.isOpen_compl) ⟨hxV,hbad⟩
    exact hab.2 (subset_closure (hsub ⟨a,⟨hab.1,ha⟩,he⟩))
  exact (hWi ⟨hDW hzD,hz⟩).symm

private theorem first_projection {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [CompactSpace X] [CompactSpace Y] (f : OpenPartialHomeomorph X Y)
    (hd : Dense f.source)
    (hu : ∀ {x : X} {y z : Y}, (x,y) ∈ closure (graph f) → (x,z) ∈ closure (graph f) → y = z) :
    Nonempty ((closure (graph f) : Set (X × Y)) ≃ₜ X) := by
  let P : (closure (graph f) : Set (X × Y)) → X := fun p => p.1.1
  have hP : Continuous P := continuous_fst.comp continuous_subtype_val
  have hsur : Surjective P := by
    intro x
    have ht : f.source ⊆ Prod.fst '' closure (graph f) := fun a ha =>
      ⟨(a,f a), subset_closure ⟨ha,rfl⟩, rfl⟩
    have hh := closure_minimal ht (isClosedMap_fst_of_compactSpace _ isClosed_closure)
    obtain ⟨p, hp, he⟩ := hh (hd x)
    exact ⟨⟨p,hp⟩, he⟩
  have hinj : Injective P := by
    rintro ⟨⟨x,y⟩,hxy⟩ ⟨⟨x',z⟩,hxz⟩ (hh : x = x')
    subst x'
    have he := hu hxy hxz
    subst z
    rfl
  letI : CompactSpace (closure (graph f) : Set (X × Y)) :=
    isCompact_iff_compactSpace.mp (isClosed_closure.isCompact)
  exact ⟨(show Continuous (Equiv.ofBijective P ⟨hinj,hsur⟩) from hP).homeoOfEquivCompactToT2⟩

private theorem zero_full {X : Type} [TopologicalSpace X] {m : ℕ}
    {e : Charts X 0 m} (he : ComplexAtlas e) {S : Set X} (hs : Dense S) : S = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := he.1 x
  obtain ⟨a, ha, haS⟩ := hs.inter_open_nonempty _ (e i).open_source ⟨x, hi⟩
  have : a = x := (e i).injOn ha hi (Subsingleton.elim _ _)
  exact this ▸ haS

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_318788_R1.H1 := by
  classical
  intro n m l X Y _ _ _ _ _ _ e g hn he hg hb
  obtain ⟨f, hf, hfs, hgraph⟩ := hb
  have hh : n = 0 ∨ n = 1 := by omega
  rcases hh with h | h <;> subst n
  · have h1 := zero_full he hf.1
    have h2 := zero_full hg hfs.1
    exact ⟨f.toHomeomorphOfSourceEqUnivTargetEqUniv h1 h2⟩
  · have hgraph' : ∀ j i, LocalZeros ((g j).target ×ˢ (e i).target)
        {p | ((g j).symm p.1, (e i).symm p.2) ∈ closure (graph f.symm)} := by
      intro j i p hp
      obtain ⟨W,r,F,hW,hpW,hWt,hF,hz⟩ := hgraph i j p.swap ⟨hp.2,hp.1⟩
      have hd : ContDiff ℂ ω (Prod.swap : Cn 1 × Cn 1 → Cn 1 × Cn 1) := contDiff_snd.prodMk contDiff_fst
      refine ⟨Prod.swap ⁻¹' W,r,F ∘ Prod.swap,hW.preimage hd.continuous,hpW,
        fun _ hw => ⟨(hWt hw).2,(hWt hw).1⟩, hF.comp hd.contDiffOn (fun _ hw => hw), ?_⟩
      intro w hw
      exact (graph_swap f _ _).trans (hz w.swap hw)
    obtain ⟨a⟩ := first_projection f hf.1
      (fun h₁ h₂ => graph_unique f (source_preconnected he hf) (fiber_isolation he hg f hfs.1 hgraph) h₁ h₂)
    obtain ⟨b⟩ := first_projection f.symm hfs.1
      (fun h₁ h₂ => graph_unique f.symm (source_preconnected hg hfs) (fiber_isolation hg he f.symm hf.1 hgraph') h₁ h₂)
    have hsw : (Homeomorph.prodComm X Y) '' closure (graph f) = closure (graph f.symm) := by
      ext ⟨y,x⟩
      constructor
      · rintro ⟨⟨u,v⟩, huv, h⟩
        change (v,u) = (y,x) at h
        cases h
        exact (graph_swap f x y).mpr huv
      · intro hm
        exact ⟨(x,y), (graph_swap f x y).mp hm, rfl⟩
    exact ⟨a.symm.trans (((Homeomorph.prodComm X Y).image _).trans ((Homeomorph.setCongr hsw).trans b))⟩
