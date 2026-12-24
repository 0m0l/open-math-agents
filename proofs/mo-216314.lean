import OMAStatements.S_mo_216314

open OMA.S_mo_216314 Set TopologicalSpace Topology Filter
universe u v

private theorem compactD (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T1Space X] : IsDSpace X := by
  classical
  intro N hN
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (N x : Set X))
    (fun x => (N x).isOpen) (by intro x hx; exact mem_iUnion.mpr ⟨x, hN x⟩)
  refine ⟨t, t.isClosed, t.finite_toSet.isDiscrete, ?_⟩
  intro x
  obtain ⟨d, hd, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨d, hd, hx⟩

private theorem cofiniteCont {A B : Type*} [TopologicalSpace A]
    (f : A → CofiniteTopology B)
    (h : ∀ b, IsClosed (f ⁻¹' {b})) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  rcases CofiniteTopology.isClosed_iff.mp hs with rfl | hs
  · simp
  · have he : f ⁻¹' s = ⋃ b ∈ s, f ⁻¹' {b} := by ext x; simp
    rw [he]
    exact hs.isClosed_biUnion fun b _ => h b

private theorem compactOfD (Y : Type*) [TopologicalSpace Y]
    (hY : IsDSpace Y) (hc : IsCountablyCompact (univ : Set Y)) :
    IsCompact (univ : Set Y) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hU hcov
  choose k hk using fun y : Y => mem_iUnion.mp (hcov (mem_univ y))
  obtain ⟨D, hD, hd, hcover⟩ := hY (fun y => ⟨U (k y), hU _⟩) hk
  have hf : D.Finite := by
    by_contra hn
    obtain ⟨a, _, ha⟩ := hc.exists_accPt_of_infinite (subset_univ D) hn
    exact (show ¬ Disjoint (𝓝[≠] a) (𝓟 D) from by
      simpa [AccPt, disjoint_iff, neBot_iff] using ha) (isClosed_and_discrete_iff.mp ⟨hD, hd⟩ a)
  refine ⟨hf.toFinset.image k, ?_⟩
  intro y hy
  obtain ⟨d, hdm, hyd⟩ := hcover y
  exact mem_iUnion₂.mpr ⟨k d, Finset.mem_image.mpr ⟨d, hf.mem_toFinset.mpr hdm, rfl⟩, hyd⟩

private theorem impossible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : C(X,Y)) (hD : IsDSpace Y)
    (hc : IsCountablyCompact (univ : Set X)) (hn : ¬ IsCompact (univ : Set X))
    (hl : ∀ U : Set X, IsOpen U → ∃ V : Set Y, IsOpen V ∧ e ⁻¹' V = U)
    (hi : ∀ U V : Set Y, IsOpen U → IsOpen V → e ⁻¹' U = e ⁻¹' V → U = V) : False := by
  have cy : IsCountablyCompact (univ : Set Y) := by
    apply isCountablyCompact_iff_countable_open_cover.mpr
    intro U hu h
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun i => (hu i).preimage e.continuous)
      (by simpa [← preimage_iUnion] using preimage_mono (f := e) h)
    refine ⟨t, ?_⟩
    have he : ⋃ i ∈ t, U i = univ := hi _ _ (isOpen_biUnion fun i _ => hu i) isOpen_univ (by
      simp only [preimage_iUnion, preimage_univ]
      exact eq_univ_of_univ_subset ht)
    rw [he]
  apply hn
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hu h
  choose V hv he using fun i => hl (U i) (hu i)
  have hcV : ⋃ i, V i = univ := hi _ _ (isOpen_iUnion hv) isOpen_univ (by
    rw [preimage_iUnion, preimage_univ]
    simp only [he]
    exact eq_univ_of_univ_subset h)
  obtain ⟨t, ht⟩ := (compactOfD Y hD cy).elim_finite_subcover V hv
    (by rw [hcV])
  refine ⟨t, ?_⟩
  simpa only [preimage_univ, preimage_iUnion, he] using preimage_mono (f := e) ht

private abbrev Xord := ↥(Iio (Ordinal.omega (1 : Ordinal.{u})))

private theorem ordCC : IsCountablyCompact (univ : Set Xord.{u}) := by
  apply IsCountablyCompact.of_seq_clusterPt
  intro f hf
  let b : Ordinal.{u} := ⨆ n, (f n).val
  have hb : b < Ordinal.omega 1 := by
    exact Ordinal.iSup_lt_omega_one fun n => (f n).property
  have hK : IsCompact ((Subtype.val : Xord.{u} → Ordinal.{u}) ⁻¹' Icc 0 b) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc (by
      rw [Subtype.range_coe]
      exact fun x hx => hx.2.trans_lt hb)
  obtain ⟨a, ha, h⟩ := hK.isCountablyCompact.seq_clusterPt f
    (Eventually.of_forall fun n => ⟨zero_le, Ordinal.le_iSup _ _⟩)
  exact ⟨a, trivial, h⟩

private theorem ordNC : ¬ IsCompact (univ : Set Xord.{u}) := by
  intro h
  letI : NoMaxOrder Xord.{u} := (Cardinal.isSuccLimit_omega 1).isSuccPrelimit.noMaxOrder_Iio
  haveI : Nonempty Xord.{u} := ⟨⟨0, Ordinal.omega_pos _⟩⟩
  obtain ⟨a, ha⟩ := h.bddAbove
  obtain ⟨b, hb⟩ := exists_gt a
  exact hb.not_ge (ha (mem_univ b))

private noncomputable def collapse {A : Type u} [TopologicalSpace A] [T1Space A]
    (S : Set A) (hS : IsClosed S) : C(A, CofiniteTopology (Option (ULift.{v} A))) := by
  classical
  refine ⟨fun x => if x ∈ S then CofiniteTopology.of none else CofiniteTopology.of (some (ULift.up x)), cofiniteCont _ ?_⟩
  intro b
  rcases Option.eq_none_or_eq_some (CofiniteTopology.of.symm b) with hb | ⟨a, ha⟩
  · have hb' : b = CofiniteTopology.of none := by rw [← CofiniteTopology.of.apply_symm_apply b, hb]
    rw [hb']
    convert hS using 1
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  · have hb' : b = CofiniteTopology.of (some a) := by rw [← CofiniteTopology.of.apply_symm_apply b, ha]
    rw [hb']
    by_cases hx : a.down ∈ S
    · have he : (fun x : A => if x ∈ S then CofiniteTopology.of none else CofiniteTopology.of (some (ULift.up x))) ⁻¹' {CofiniteTopology.of (some a)} = ∅ := by
        ext x
        by_cases hxu : x ∈ S <;> simp [hxu]
        grind
      rw [he]; exact isClosed_empty
    · have he : (fun x : A => if x ∈ S then CofiniteTopology.of none else CofiniteTopology.of (some (ULift.up x))) ⁻¹' {CofiniteTopology.of (some a)} = {a.down} := by
        ext x
        by_cases hxu : x ∈ S <;> simp [hxu]
        · intro hh; exact hx (hh ▸ hxu)
        · exact ⟨fun h => congrArg ULift.down h, fun h => ULift.down_injective h⟩
      rw [he]; exact isClosed_singleton

private theorem sol : type_of% @OMA.S_mo_216314.main.{u,v} := by
  classical
  dsimp
  constructor
  · rintro ⟨Y, tY, e, hd, h⟩
    have hp : IsDSpace Prop := by
      intro N hN
      refine ⟨{False}, ?_, (subsingleton_singleton).isDiscrete, ?_⟩
      · have he : ({False} : Set Prop)ᶜ = {True} := by ext p; by_cases p <;> simp [*]
        exact isOpen_compl_iff.mp (he ▸ isOpen_singleton_true)
      · intro p
        have ho := (N False).isOpen.mem_nhds (hN False)
        rw [nhds_false] at ho
        have hu : (N False : Set Prop) = univ := by simpa using ho
        exact ⟨False, rfl, by rw [show p ∈ N False ↔ p ∈ (N False : Set Prop) from Iff.rfl, hu]; trivial⟩
    apply impossible e hd ordCC ordNC
    · intro U hu
      let f : C(Xord, Prop) := ⟨(· ∈ U), isOpen_iff_continuous_mem.mp hu⟩
      obtain ⟨g, hg, _⟩ := h Prop sierpinskiSpace hp f
      refine ⟨{y | g y}, continuous_Prop.mp g.continuous, ?_⟩
      ext x
      exact eq_iff_iff.mp (congrArg (fun k : C(Xord, Prop) => k x) hg)
    · intro U V hu hv he
      let g : C(Y, Prop) := ⟨(· ∈ U), isOpen_iff_continuous_mem.mp hu⟩
      let k : C(Y, Prop) := ⟨(· ∈ V), isOpen_iff_continuous_mem.mp hv⟩
      obtain ⟨a, ha, huniq⟩ := h Prop sierpinskiSpace hp (g.comp e)
      have hgk : k = g := (huniq k (by ext x; exact (Set.ext_iff.mp he x).symm)).trans (huniq g rfl).symm
      ext y
      exact (eq_iff_iff.mp (congrArg (fun k : C(Y, Prop) => k y) hgk)).symm
  · rintro ⟨Y, tY, e, hT, hd, h⟩
    letI := hT
    have hs : Function.Surjective e := by
      intro y
      by_contra hn
      let Z := CofiniteTopology (Option (ULift.{u+1} Y))
      let g : C(Y,Z) := collapse ∅ isClosed_empty
      let k : C(Y,Z) := collapse {y} isClosed_singleton
      obtain ⟨a, ha, hu⟩ := h Z inferInstance inferInstance (compactD Z) (g.comp e)
      have hkg : k = g := (hu k (by
        ext x
        simp [k, g, collapse, show e x ≠ y from fun he => hn ⟨x, he⟩])).trans (hu g rfl).symm
      have hh := congrArg (fun f : C(Y,Z) => f y) hkg
      simpa [k, g, collapse] using hh
    apply impossible e hd ordCC ordNC
    · intro U hu
      let Z := CofiniteTopology (Option (ULift.{v} Xord.{u}))
      let f : C(Xord.{u},Z) := collapse Uᶜ hu.isClosed_compl
      obtain ⟨g, hg, _⟩ := h Z inferInstance inferInstance (compactD Z) f
      refine ⟨(g ⁻¹' {CofiniteTopology.of none})ᶜ, (isClosed_singleton.preimage g.continuous).isOpen_compl, ?_⟩
      ext x
      have he := congrArg (fun k : C(Xord.{u},Z) => k x) hg
      change g (e x) = f x at he
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, he]
      by_cases hx : x ∈ U <;> simp [f, collapse, hx]
    · intro U V hu hv he
      ext y
      obtain ⟨x, rfl⟩ := hs y
      exact Set.ext_iff.mp he x

theorem OMA.solution : type_of% @OMA.S_mo_216314.main := sol
