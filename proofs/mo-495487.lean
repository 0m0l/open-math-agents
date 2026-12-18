import OMAStatements.S_mo_495487

open Set Cardinal TopologicalSpace
open OMA.S_mo_495487

universe u v

namespace GDeltaCover

variable {X : Type u} [TopologicalSpace X]

theorem local_gdelta {U : Set X} (h : @IsOpen X (gdeltaTopology X) U) :
    ∀ x ∈ U, ∃ G : Set X, IsGδ G ∧ x ∈ G ∧ G ⊆ U := by
  change GenerateOpen {G : Set X | IsGδ G} U at h
  induction h with
  | basic s hs => exact fun _ hx => ⟨s, hs, hx, Subset.rfl⟩
  | univ => exact fun _ hx => ⟨univ, .univ, hx, Subset.rfl⟩
  | inter s t _ _ ih jh =>
    intro x hx
    obtain ⟨A, hA, ha, hAs⟩ := ih x hx.1
    obtain ⟨B, hB, hb, hBt⟩ := jh x hx.2
    exact ⟨A ∩ B, hA.inter hB, ⟨ha, hb⟩, inter_subset_inter hAs hBt⟩
  | sUnion S _ ih =>
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp hx
    obtain ⟨G, hG, hxG, hGs⟩ := ih s hs x hxs
    exact ⟨G, hG, hxG, hGs.trans (subset_sUnion_of_mem hs)⟩

variable [CompactSpace X] [T5Space X]

theorem trace_selection {F : Set X} (hf : IsClosed F) (hg : IsGδ F)
    {ι : Type v} (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) :
    ∃ J : Set ι, J.Countable ∧ ∃ V : Set X, IsOpen V ∧
      F ∩ (⋃ i, U i) ⊆ V ∧ V ∩ Fᶜ ⊆ ⋃ i ∈ J, U i := by
  have hl : IsLindelof Fᶜ := by
    obtain ⟨f, h, e⟩ := hg.eq_iInter_nat
    rw [e, compl_iInter]
    exact isLindelof_iUnion fun n => (h n).isClosed_compl.isCompact.isLindelof
  let A := F ∩ ⋃ i, U i
  let B := Fᶜ ∩ (⋃ i, U i)ᶜ
  have h₁ : Disjoint (closure A) B :=
    disjoint_left.mpr fun _ hx hb => hb.1 (closure_minimal inter_subset_left hf hx)
  have h₂ : Disjoint A (closure B) :=
    disjoint_left.mpr fun _ ha hx =>
      closure_minimal inter_subset_right (isOpen_iUnion ho).isClosed_compl hx ha.2
  obtain ⟨V, W, hv, hw, ha, hb, hd⟩ :=
    separatedNhds_iff_disjoint.mpr (completely_normal h₁ h₂)
  have hsub : Fᶜ ∩ Wᶜ ⊆ ⋃ i, U i := by
    intro x hx
    exact by_contra fun hn => hx.2 (hb ⟨hx.1, hn⟩)
  obtain ⟨J, hj, hj'⟩ := (hl.inter_right hw.isClosed_compl).elim_countable_subcover U ho hsub
  exact ⟨J, hj, V, hv, ha, fun _ h => hj' ⟨h.2, disjoint_left.mp hd h.1⟩⟩

def Covered (𝒰 : Set (Set X)) (s : Set X) : Prop :=
  ∃ V ⊆ 𝒰, #V ≤ 𝔠 ∧ s ⊆ ⋃₀ V

variable {𝒰 : Set (Set X)}

omit [TopologicalSpace X] [CompactSpace X] [T5Space X] in
theorem Covered.mono {s t : Set X} (h : Covered 𝒰 t) (hst : s ⊆ t) : Covered 𝒰 s := by
  obtain ⟨V, hv, hc, hs⟩ := h
  exact ⟨V, hv, hc, hst.trans hs⟩

omit [TopologicalSpace X] [CompactSpace X] [T5Space X] in
theorem covered_union {ι : Type u} (s : ι → Set X) (hi : #ι ≤ 𝔠)
    (h : ∀ i, Covered 𝒰 (s i)) : Covered 𝒰 (⋃ i, s i) := by
  choose V hv hc hs using h
  refine ⟨⋃ i, V i, iUnion_subset hv, (mk_iUnion_le V).trans ?_, ?_⟩
  · exact (mul_le_mul' hi (ciSup_le' hc)).trans_eq (Cardinal.mul_eq_self aleph0_le_continuum)
  · exact iUnion_subset fun i => (hs i).trans (sUnion_mono (subset_iUnion V i))

def core (𝒰 : Set (Set X)) : Set X :=
  (⋃₀ {O : Set X | IsOpen O ∧ Covered 𝒰 O})ᶜ

omit [CompactSpace X] [T5Space X] in
theorem closed_core : IsClosed (core 𝒰) :=
  (isOpen_sUnion fun _ h => h.1).isClosed_compl

omit [CompactSpace X] [T5Space X] in
theorem covered_away {s : Set X} (hs : IsCompact s) (ha : Disjoint s (core 𝒰)) :
    Covered 𝒰 s := by
  let T := {O : Set X | IsOpen O ∧ Covered 𝒰 O}
  have h : s ⊆ ⋃ i : T, i.val := by
    intro x hx
    obtain ⟨O, ho, hxo⟩ := mem_sUnion.mp (show x ∈ ⋃₀ T from
      by_contra fun hn => disjoint_left.mp ha hx hn)
    exact mem_iUnion.mpr ⟨⟨O, ho⟩, hxo⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover _ (fun i => i.property.1) h
  refine (covered_union (fun i : t => i.val.val) (mk_le_aleph0.trans aleph0_le_continuum)
    (fun i => i.val.property.2)).mono ?_
  simpa only [iUnion_subtype] using ht

omit [CompactSpace X] in
theorem shrink_open {x : X} {U : Set X} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ H : Set X, IsClosed H ∧ IsGδ H ∧ x ∈ H ∧ H ⊆ U := by
  obtain ⟨f, hz, ho', _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) ho.isClosed_compl
    (disjoint_left.mpr fun _ he hn => hn (mem_singleton_iff.mp he ▸ hx))
  have hc : IsClosed ({0} : Set ℝ) := isClosed_singleton
  refine ⟨f ⁻¹' {0}, hc.preimage f.continuous, hc.isGδ.preimage f.continuous,
    hz (mem_singleton x), ?_⟩
  intro y hy
  by_contra h
  exact zero_ne_one ((show f y = 0 from hy).symm.trans (show f y = 1 from ho' h))

omit [CompactSpace X] in
theorem shrink_delta {x : X} {U : Set X} (ho : @IsOpen X (gdeltaTopology X) U)
    (hx : x ∈ U) : ∃ H : Set X, IsClosed H ∧ IsGδ H ∧ x ∈ H ∧ H ⊆ U := by
  obtain ⟨G, hg, hxg, hgU⟩ := local_gdelta ho x hx
  obtain ⟨f, hf, rfl⟩ := hg.eq_iInter_nat
  choose H hc hd hmem hs using fun n => shrink_open (hf n) (mem_iInter.mp hxg n)
  exact ⟨⋂ n, H n, isClosed_iInter hc, IsGδ.iInter hd, mem_iInter.mpr hmem,
    (iInter_mono hs).trans hgU⟩

theorem core_empty_interior {G : Set X} (hg : IsGδ G) (hcov : Covered 𝒰 G) :
    interior ((Subtype.val : core 𝒰 → X) ⁻¹' G) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨W, hw, hW⟩ := isOpen_induced_iff.mp
    (isOpen_interior (s := (Subtype.val : core 𝒰 → X) ⁻¹' G))
  have hxw : x.val ∈ W := show x ∈ Subtype.val ⁻¹' W from hW.symm ▸ hx
  obtain ⟨V, hv, hxv, hcl⟩ := normal_exists_closure_subset
    (isClosed_singleton (x := x.val)) hw (singleton_subset_iff.mpr hxw)
  have hs : closure V ∩ core 𝒰 ⊆ G := by
    intro y hy
    have h : (⟨y, hy.2⟩ : core 𝒰) ∈ Subtype.val ⁻¹' W := hcl hy.1
    rw [hW] at h
    exact (interior_subset (s := (Subtype.val : core 𝒰 → X) ⁻¹' G) h)
  obtain ⟨f, hf, he⟩ := hg.eq_iInter_nat
  let K : ULift.{u} ℕ → Set X := fun i => closure V ∩ (f i.down)ᶜ
  have hk (i : ULift.{u} ℕ) : Covered 𝒰 (K i) := by
    apply covered_away (isClosed_closure.inter (hf i.down).isClosed_compl).isCompact
    refine disjoint_left.mpr fun y hy hcy => hy.2 ?_
    exact mem_iInter.mp (he ▸ hs ⟨hy.1, hcy⟩) i.down
  have hv' : Covered 𝒰 V := by
    let L : Option (ULift.{u} ℕ) → Set X := fun i => Option.elim i G K
    have hL : ∀ i, Covered 𝒰 (L i) := by
      rintro (_ | i)
      · exact hcov
      · exact hk i
    apply (covered_union L (mk_le_aleph0.trans aleph0_le_continuum) hL).mono
    intro y hy
    by_cases h : y ∈ G
    · exact mem_iUnion.mpr ⟨none, h⟩
    rw [he, mem_iInter] at h
    obtain ⟨n, hn⟩ := not_forall.mp h
    exact mem_iUnion.mpr ⟨some ⟨n⟩, subset_closure hy, hn⟩
  exact x.property (mem_sUnion.mpr ⟨V, ⟨hv, hv'⟩, hxv (mem_singleton _)⟩)

omit [TopologicalSpace X] [CompactSpace X] [T5Space X] in
theorem Covered.union {s t : Set X} (hs : Covered 𝒰 s) (ht : Covered 𝒰 t) :
    Covered 𝒰 (s ∪ t) := by
  obtain ⟨V, hv, hV, hvs⟩ := hs
  obtain ⟨W, hw, hW, hwt⟩ := ht
  refine ⟨V ∪ W, union_subset hv hw, (mk_union_le _ _).trans
    (Cardinal.add_le_of_le aleph0_le_continuum hV hW), ?_⟩
  rw [sUnion_union]
  exact union_subset_union hvs hwt

omit [CompactSpace X] [T5Space X] in
theorem lift_core {S : Set X} (hs : IsCompact S) (hk : IsCompact (S ∩ core 𝒰))
    {ι : Type u} (hi : #ι ≤ 𝔠) (G : ι → Set X) (hg : ∀ i, IsGδ (G i))
    (hc : ∀ i, Covered 𝒰 (G i)) (h : S ∩ core 𝒰 ⊆ ⋃ i, G i) : Covered 𝒰 S := by
  classical
  choose f ho he using fun i => (hg i).eq_iInter_nat
  let A := ι × ULift.{u} ℕ
  have hA : #A ≤ 𝔠 := by
    unfold A
    rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' hi (mk_le_aleph0.trans aleph0_le_continuum)).trans_eq
      (Cardinal.mul_eq_self aleph0_le_continuum)
  have hfin : #(Finset A) ≤ 𝔠 := by
    cases finite_or_infinite A with
    | inl h => exact mk_le_aleph0.trans aleph0_le_continuum
    | inr h => rwa [mk_finset_of_infinite]
  let U : A → Set X := fun a => f a.1 a.2.down
  let B : Finset A → Set X := fun t => ⋃ a ∈ t, U a
  let T := {t : Finset A | S ∩ core 𝒰 ⊆ B t}
  have hT : #T ≤ 𝔠 := (mk_set_le _).trans hfin
  have hrem (t : T) : Covered 𝒰 (S \ B t.val) := by
    apply covered_away (hs.diff (isOpen_biUnion fun a _ => ho a.1 a.2.down))
    exact disjoint_left.mpr fun _ hy hz => hy.2 (t.property ⟨hy.1, hz⟩)
  refine ((covered_union G hi hc).union
    (covered_union _ hT hrem)).mono ?_
  intro x hx
  by_cases hxg : x ∈ ⋃ i, G i
  · exact Or.inl hxg
  have hn (i : ι) : ∃ n, x ∉ f i n := by
    by_contra! hf
    exact hxg (mem_iUnion.mpr ⟨i, (he i).symm ▸ mem_iInter.mpr hf⟩)
  choose n hn' using hn
  let a : ι → A := fun i => (i, ⟨n i⟩)
  have hb : S ∩ core 𝒰 ⊆ ⋃ i, U (a i) := by
    refine h.trans (iUnion_mono fun i => ?_)
    rw [he i]
    exact iInter_subset _ (n i)
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover _ (fun i => ho i (n i)) hb
  have hbt : B (t.image a) = ⋃ i ∈ t, U (a i) := by
    simp [B]
  have ht' : t.image a ∈ T := by
    change S ∩ core 𝒰 ⊆ B (t.image a)
    rwa [hbt]
  refine Or.inr (mem_iUnion.mpr ⟨⟨t.image a, ht'⟩, hx, ?_⟩)
  change x ∉ B (t.image a)
  rw [hbt]
  exact fun hx' => by
    obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hx'
    exact hn' i hxi

theorem reduced_counterexample
    (ho : ∀ U ∈ 𝒰, @IsOpen X (gdeltaTopology X) U) (hu : ⋃₀ 𝒰 = Set.univ)
    (hbad : ¬ ∃ V ⊆ 𝒰, #V ≤ 𝔠 ∧ ⋃₀ V = Set.univ) :
    ∃ H : core 𝒰 → Set (core 𝒰),
      (∀ x, IsClosed (H x) ∧ IsGδ (H x) ∧ x ∈ H x ∧ interior (H x) = ∅) ∧
      ∀ J : Set (core 𝒰), #J ≤ 𝔠 → (⋃ x ∈ J, H x) ≠ Set.univ := by
  have hs (x : core 𝒰) :
      ∃ G : Set X, IsClosed G ∧ IsGδ G ∧ x.val ∈ G ∧ Covered 𝒰 G := by
    obtain ⟨U, huU, hx⟩ := mem_sUnion.mp (show x.val ∈ ⋃₀ 𝒰 by rw [hu]; trivial)
    obtain ⟨G, hg, hd, hxg, hgu⟩ := shrink_delta (ho U huU) hx
    refine ⟨G, hg, hd, hxg, {U}, singleton_subset_iff.mpr huU,
      mk_le_aleph0.trans aleph0_le_continuum, ?_⟩
    rwa [sUnion_singleton]
  choose G hc hd hx hcov using hs
  refine ⟨fun x => Subtype.val ⁻¹' G x, fun x => ⟨(hc x).preimage continuous_subtype_val,
    (hd x).preimage continuous_subtype_val, hx x, core_empty_interior (hd x) (hcov x)⟩, ?_⟩
  intro J hj he
  have hk : IsCompact (Set.univ ∩ core 𝒰) :=
    isCompact_univ.inter_right closed_core
  have h : Set.univ ∩ core 𝒰 ⊆ ⋃ i : J, G i.val := by
    intro y hy
    have hy' := he.ge (mem_univ (⟨y, hy.2⟩ : core 𝒰))
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp hy'
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hiy⟩
  obtain ⟨V, hv, hm, hv'⟩ := lift_core isCompact_univ hk hj (fun i : J => G i.val)
    (fun i => hd i.val) (fun i => hcov i.val) h
  exact hbad ⟨V, hv, hm, univ_subset_iff.mp hv'⟩

end GDeltaCover

namespace GDeltaCover

variable {α β : Type u}

def Few (s : Set α) := #s ≤ 𝔠

theorem Few.sub {s t : Set α} (ht : Few t) (h : s ⊆ t) : Few s :=
  (mk_le_mk_of_subset h).trans ht

theorem Few.img {s : Set α} (hs : Few s) (f : α → β) : Few (f '' s) :=
  mk_image_le.trans hs

theorem Few.join {s t : Set α} (hs : Few s) (ht : Few t) : Few (s ∪ t) :=
  (mk_union_le _ _).trans (Cardinal.add_le_of_le aleph0_le_continuum hs ht)

theorem Few.bi {s : Set α} (hs : Few s) (f : α → Set β) (h : ∀ i ∈ s, Few (f i)) :
    Few (⋃ i ∈ s, f i) :=
  (mk_biUnion_le f s).trans ((mul_le_mul' (show #s ≤ 𝔠 from hs)
    (ciSup_le' fun i : s => show #(f i.val) ≤ 𝔠 from h i.val i.property)).trans_eq
    (Cardinal.mul_eq_self aleph0_le_continuum))

theorem Few.cnt {s : Set α} (h : s.Countable) : Few s := by
  let := h.to_subtype
  exact mk_le_aleph0.trans aleph0_le_continuum

theorem seq_card (h : #α ≤ 𝔠) : #(ℕ → α) ≤ 𝔠 := by
  rw [mk_arrow, lift_id', mk_nat, lift_aleph0]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

def subs (s : Set α) := {t : Set α | t ⊆ s ∧ t.Countable}

theorem Few.subsBound {s : Set α} (h : Few s) : Few (subs s) := by
  let F : (ℕ → s) → Set α := fun f => range fun i => (f i).val
  have hr : Few (range F) := mk_range_le.trans (seq_card h)
  refine (hr.join (Few.cnt (countable_singleton ∅))).sub ?_
  rintro t ⟨ht, hc⟩
  rcases t.eq_empty_or_nonempty with rfl | hn
  · exact Or.inr rfl
  obtain ⟨f, rfl⟩ := hc.exists_eq_range hn
  exact Or.inl ⟨fun n => ⟨f n, ht (mem_range_self n)⟩, rfl⟩

variable {X : Type u} [TopologicalSpace X]

def pieces (B : Set (Set X)) : Set (Set X) := {U | U ∈ sInter '' subs B ∧ IsOpen U}

theorem pieces_few {B : Set (Set X)} (h : Few B) : Few (pieces B) :=
  (h.subsBound.img sInter).sub fun _ hu => hu.1

def fib (B : Set (Set X)) (x : X) := {y | ∀ U ∈ B, x ∈ U → y ∈ closure U}

theorem in_fib (B : Set (Set X)) (x : X) : x ∈ fib B x :=
  fun _ _ h => subset_closure h

variable [CompactSpace X] [T5Space X]

omit [T5Space X] in
theorem piece_inside {x : X} {B : Set (Set X)} (hb : ∀ U ∈ B, IsOpen U)
    {V : Set X} (hv : IsOpen V) (hs : fib B x ⊆ V) :
    ∃ U ∈ pieces B, x ∈ U ∧ U ⊆ V := by
  let T := {U : Set X | U ∈ B ∧ x ∈ U}
  have h : Vᶜ ⊆ ⋃ U : T, (closure U.val)ᶜ := by
    intro y hy
    by_contra hn
    apply hy
    apply hs
    exact fun U hu hx => by_contra fun hc => hn (mem_iUnion.mpr ⟨⟨U, hu, hx⟩, hc⟩)
  obtain ⟨t, ht⟩ := hv.isClosed_compl.isCompact.elim_finite_subcover _
    (fun _ => isClosed_closure.isOpen_compl) h
  let C : Set (Set X) := Subtype.val '' (t : Set T)
  have hf : C.Finite := t.finite_toSet.image _
  have hC : C ⊆ T := image_subset_range _ _ |>.trans (by simp)
  refine ⟨⋂₀ C, ⟨⟨C, ⟨fun _ h' => (hC h').1, hf.countable⟩, rfl⟩,
    hf.isOpen_sInter fun _ h' => hb _ (hC h').1⟩, mem_sInter.mpr fun _ h' => (hC h').2, ?_⟩
  intro y hy
  by_contra hn
  obtain ⟨i, hi, hnot⟩ := mem_iUnion₂.mp (ht hn)
  exact hnot (subset_closure (mem_sInter.mp hy i.val ⟨i, hi, rfl⟩))

omit [CompactSpace X] in
theorem factors {H : Set X} (hc : IsClosed H) (hg : IsGδ H) :
    ∃ O : ℕ → Set X, (∀ n, IsOpen (O n)) ∧ (∀ n, H ⊆ O n) ∧
      (∀ x, (∀ n, x ∈ closure (O n)) → x ∈ H) := by
  obtain ⟨f, ho, he⟩ := hg.eq_iInter_nat
  choose O hO hs ht using fun i => normal_exists_closure_subset hc (ho i)
    (show H ⊆ f i by rw [he]; exact iInter_subset _ _)
  exact ⟨O, hO, hs, fun x hx => he.symm ▸ mem_iInter.mpr fun i => ht i (hx i)⟩

theorem trace_closure {F : Set X} (hf : IsClosed F) (hg : IsGδ F)
    (he : interior F = ∅) {B : Set (Set X)} (ho : ∀ U ∈ B, IsOpen U) :
    ∃ J ∈ subs B, F ∩ ⋃₀ B ⊆ closure (⋃₀ J) := by
  obtain ⟨J, hj, V, hv, ha, ht⟩ := trace_selection hf hg
    (fun i : B => i.val) (fun i => ho _ i.property)
  refine ⟨Subtype.val '' J, ⟨?_, hj.image _⟩, ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    exact i.property
  have h : V ∩ Fᶜ ⊆ ⋃₀ (Subtype.val '' J) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_sUnion.mpr ⟨_, ⟨i, hi, rfl⟩, hxi⟩
  intro x hx
  apply closure_mono h
  apply hv.inter_closure
  rw [closure_compl, he]
  obtain ⟨U, hu, hux⟩ := mem_sUnion.mp hx.2
  exact ⟨ha ⟨hx.1, mem_iUnion.mpr ⟨⟨U, hu⟩, hux⟩⟩, notMem_empty _⟩

theorem trace_bound {H D : Set X} (hc : IsClosed H) (hg : IsGδ H) (he : interior H = ∅)
    (hd : D ⊆ H) (hm : Few D)
    (hi : ∀ x ∈ D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ D, y ∈ U → y = x) :
    Few (𝒫 D) := by
  obtain ⟨O, ho, hs, ht⟩ := factors hc hg
  have sep (x : X) (hx : x ∈ D) :
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
        (∀ y ∈ D, y ≠ x → y ∈ V) ∧ Disjoint (closure U) (closure V) := by
    obtain ⟨W, hw, hxw, hy⟩ := hi x hx
    obtain ⟨U, hu, hxu, huc⟩ := normal_exists_closure_subset
      (isClosed_singleton (x := x)) hw (singleton_subset_iff.mpr hxw)
    obtain ⟨V, hv, hvw, hvc⟩ := normal_exists_closure_subset hw.isClosed_compl
      isClosed_closure.isOpen_compl (compl_subset_compl.mpr huc)
    exact ⟨U, V, hu, hv, hxu (mem_singleton _),
      fun y hdy hn => hvw fun h => hn (hy y hdy h), disjoint_left.mpr fun _ a b => hvc b a⟩
  choose! U V hu hv hx hy hdis using sep
  let B := (range O ∪ U '' D) ∪ V '' D
  have hb : Few B := ((Few.cnt (countable_range O)).join (hm.img U)).join (hm.img V)
  have hbo : ∀ W ∈ B, IsOpen W := by
    rintro _ ((⟨n, rfl⟩ | ⟨x, h, rfl⟩) | ⟨x, h, rfl⟩)
    · exact ho n
    · exact hu x h
    · exact hv x h
  let L (A : Set X) := ⋃ x ∈ A, fib B x
  have apart {A C : Set X} (ha : A ⊆ D) (ha' : C ⊆ D) (hd' : Disjoint A C) :
      Disjoint (L A) (closure (L C)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hxa, hzx⟩ := mem_iUnion₂.mp hz
    have hsub : L C ⊆ closure (V x) := by
      intro t h
      obtain ⟨y, hyc, hty⟩ := mem_iUnion₂.mp h
      exact hty _ (Or.inr ⟨x, ha hxa, rfl⟩)
        (hy x (ha hxa) y (ha' hyc) (fun e => disjoint_left.mp hd' hxa (e ▸ hyc)))
    exact disjoint_left.mp (hdis x (ha hxa))
      (hzx _ (Or.inl (Or.inr ⟨x, ha hxa, rfl⟩)) (hx x (ha hxa)))
      (closure_minimal hsub isClosed_closure hz')
  refine (hb |> pieces_few |>.subsBound.img (fun J => D ∩ closure (⋃₀ J))).sub ?_
  intro A hA
  change A ⊆ D at hA
  have dd : Disjoint A (D \ A) := disjoint_left.mpr fun _ a b => b.2 a
  obtain ⟨P, Q, hp, hq, hpa, hqc, dpq⟩ := separatedNhds_iff_disjoint.mpr
    (completely_normal (apart sdiff_subset hA dd.symm).symm (apart hA sdiff_subset dd))
  let T := {W ∈ pieces B | W ⊆ P}
  obtain ⟨J, ⟨hj, hjc⟩, hcl⟩ := trace_closure hc hg he
    (B := T) (fun _ hw => hw.1.2)
  refine ⟨J, ⟨fun _ h => (hj h).1, hjc⟩, ?_⟩
  apply Subset.antisymm
  · intro x h
    by_contra hn
    have hq' := hqc (mem_iUnion₂.mpr ⟨x, ⟨h.1, hn⟩, in_fib B x⟩)
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp h.2 Q hq hq'
    obtain ⟨W, hw, hzw⟩ := mem_sUnion.mp hz'
    exact disjoint_left.mp dpq ((hj hw).2 hzw) hz
  · intro x h
    obtain ⟨W, hw, hwx, hwp⟩ := piece_inside hbo hp
      (show fib B x ⊆ P from fun _ hz => hpa (mem_iUnion₂.mpr ⟨x, h, hz⟩))
    exact ⟨hA h, hcl ⟨hd (hA h), mem_sUnion.mpr ⟨W, ⟨hw, hwp⟩, hwx⟩⟩⟩

theorem discrete_bound {H D : Set X} (hc : IsClosed H) (hg : IsGδ H) (he : interior H = ∅)
    (hd : D ⊆ H)
    (hi : ∀ x ∈ D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ D, y ∈ U → y = x) :
    Few D ∧ Few (𝒫 D) := by
  suffices h : Few D from ⟨h, trace_bound hc hg he hd h hi⟩
  by_contra hn
  obtain ⟨E, hE, heq⟩ := le_mk_iff_exists_subset.mp (le_of_not_ge hn)
  have hh := trace_bound hc hg he (hE.trans hd) heq.le fun x hx => by
    obtain ⟨U, hu, hxu, hu'⟩ := hi x (hE hx)
    exact ⟨U, hu, hxu, fun y hy => hu' y (hE hy)⟩
  unfold Few at hh
  rw [mk_powerset, heq] at hh
  exact (Cardinal.cantor _).not_ge hh

theorem local_base {H : Set X} (hc : IsClosed H) (hg : IsGδ H) (he : interior H = ∅)
    (p : X) (hp : p ∈ H) :
    ∃ B : Set (Set X), Few B ∧ (∀ U ∈ B, IsOpen U) ∧
      ∀ W : Set X, IsOpen W → p ∈ W → ∃ U ∈ B, p ∈ U ∧ U ⊆ W := by
  classical
  let S := {m : Set (X × Set X) | ∀ a ∈ m, a.1 ∈ H ∧ IsOpen a.2 ∧ a.1 ∈ a.2 ∧
    p ∉ closure a.2 ∧ ∀ b ∈ m, b.1 ∈ a.2 → b = a}
  obtain ⟨m, hm, hmax⟩ := zorn_subset S (by
    intro c hs hch
    refine ⟨⋃₀ c, ?_, fun _ ht => subset_sUnion_of_mem ht⟩
    intro a ha
    obtain ⟨s, hsc, has⟩ := mem_sUnion.mp ha
    obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := hs hsc a has
    refine ⟨ha₁, ha₂, ha₃, ha₄, ?_⟩
    intro b hb hba
    obtain ⟨t, htc, hbt⟩ := mem_sUnion.mp hb
    rcases hch.total hsc htc with hst | hts
    · exact (hs htc a (hst has)).2.2.2.2 b hbt hba
    · exact ha₅ b (hts hbt) hba)
  let D := Prod.fst '' m
  have hd : D ⊆ H := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hm a ha).1
  obtain ⟨hdc, hpow⟩ := discrete_bound hc hg he hd (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨_, ho, hx, _, hi⟩ := hm a ha
    refine ⟨_, ho, hx, ?_⟩
    rintro _ ⟨b, hb, rfl⟩ h
    exact congrArg Prod.fst (hi b hb h))
  have hmc : Few m := by
    let f : m → D := fun a => ⟨a.val.1, a.val, a.property, rfl⟩
    refine (mk_le_of_injective (f := f) ?_).trans hdc
    intro a b e
    have h : a.val.1 = b.val.1 := congrArg Subtype.val e
    exact Subtype.ext ((hm _ b.property).2.2.2.2 _ a.property
      (h.symm ▸ (hm _ b.property).2.2.1))
  have hcover (y : X) (hy : y ∈ H) (hn : y ≠ p) :
      y ∈ closure D ∨ ∃ a ∈ m, y ∈ a.2 := by
    by_contra! h
    obtain ⟨U, hu, hyu, hcl⟩ := normal_exists_closure_subset
      (isClosed_singleton (x := y)) (isClosed_closure.union
        (isClosed_singleton (x := p))).isOpen_compl
      (singleton_subset_iff.mpr (show y ∉ closure D ∪ {p} from not_or.mpr ⟨h.1, hn⟩))
    have hpy : p ∉ closure U := fun e => hcl e (Or.inr rfl)
    have hy' := hyu (mem_singleton y)
    have hin : insert (y,U) m ∈ S := by
      rintro a (rfl | ha)
      · refine ⟨hy, hu, hy', hpy, ?_⟩
        rintro b (rfl | hb) e
        · rfl
        · exact (hcl (subset_closure e) (Or.inl (subset_closure (show b.1 ∈ D from ⟨b,hb,rfl⟩)))).elim
      · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hm a ha
        refine ⟨h₁,h₂,h₃,h₄,?_⟩
        rintro b (rfl | hb) e
        · exact (h.2 a ha e).elim
        · exact h₅ b hb e
    exact h.2 (y,U) (hmax hin (subset_insert _ _) (mem_insert _ _)) hy'
  let T := (Prod.snd '' m) ∪ 𝒫 D
  have hT := (hmc.img Prod.snd).join hpow
  let R := {A ∈ T | p ∉ closure A}
  have hr : Few R := hT.sub fun _ h => h.1
  have hR (y : X) (hy : y ∈ H) (hn : y ≠ p) : ∃ A ∈ R, y ∈ closure A := by
    rcases hcover y hy hn with h | ⟨a, ha, hya⟩
    · obtain ⟨U, hu, hyu, hcl⟩ := normal_exists_closure_subset
        (isClosed_singleton (x := y)) (isClosed_singleton (x := p)).isOpen_compl
        (singleton_subset_iff.mpr hn)
      exact ⟨U ∩ D, ⟨Or.inr inter_subset_right, fun e =>
        hcl (closure_mono inter_subset_left e) rfl⟩, hu.inter_closure ⟨hyu (mem_singleton _), h⟩⟩
    · exact ⟨a.2, ⟨Or.inl ⟨a, ha, rfl⟩, (hm _ ha).2.2.2.1⟩, subset_closure hya⟩
  choose! V hv hpv hvc using fun A (ha : A ∈ R) =>
    normal_exists_closure_subset (isClosed_singleton (x := p))
      isClosed_closure.isOpen_compl (singleton_subset_iff.mpr ha.2)
  obtain ⟨O, ho, hs, ht⟩ := factors hc hg
  let B := range O ∪ V '' R
  have hb : Few B := (Few.cnt (countable_range O)).join (hr.img V)
  have hb' : ∀ W ∈ B, IsOpen W := by
    rintro _ (⟨n,rfl⟩ | ⟨A,hA,rfl⟩)
    · exact ho n
    · exact hv A hA
  refine ⟨pieces B, pieces_few hb, fun _ h => h.2, fun W hw hpw =>
    piece_inside hb' hw ?_⟩
  intro y hy
  by_cases e : y = p
  · exact e.symm ▸ hpw
  have hyh := ht y fun i => hy _ (Or.inl (mem_range_self i)) (hs i hp)
  obtain ⟨A, hA, hya⟩ := hR y hyh e
  exact (hvc A hA (hy _ (Or.inr ⟨A,hA,rfl⟩) (hpv A hA (mem_singleton _))) hya).elim

section
open Ordinal

theorem few_iUnion {ι : Type v} {Y : Type u} (f : ι → Set Y) (hi : #ι ≤ 𝔠)
    (h : ∀ i, Few (f i)) : Few (⋃ i, f i) := by
  apply (Cardinal.lift_le_continuum.{u,v}).mp
  refine (mk_iUnion_le_lift f).trans ?_
  exact (mul_le_mul' (Cardinal.lift_le_continuum.mpr hi)
    (ciSup_le' fun i : ι => Cardinal.lift_le_continuum.mpr (h i))).trans_eq
      (Cardinal.mul_eq_self aleph0_le_continuum)

def stage {Y : Type u} (F : Set Y → Set Y) (i : Ordinal.{0}) : Set Y :=
  F (⋃ j : Set.Iio i, stage F j.val)
termination_by i
decreasing_by exact j.property

theorem close_countable {Y : Type u} (F : Set Y → Set Y) (hf : ∀ s, Few s → Few (F s)) :
    ∃ M : Set Y, Few M ∧ ∀ D ⊆ M, D.Countable → ∃ s ⊆ M, D ⊆ s ∧ F s ⊆ M := by
  let w := Ordinal.omega.{0} 1
  have card (i : Ordinal.{0}) (hi : i ≤ w) : #(Set.Iio i) ≤ 𝔠 := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_continuum]
    refine (Ordinal.card_le_card hi).trans ?_
    unfold w
    rw [Ordinal.card_omega]
    exact aleph_one_le_continuum
  have small (i : Ordinal.{0}) (hi : i < w) : Few (stage F i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [stage]
      exact hf _ (few_iUnion _ (card i hi.le) fun j =>
        ih j.val j.property (lt_trans j.property hi))
  let M := ⋃ i : Set.Iio w, stage F i.val
  refine ⟨M, few_iUnion _ (card w le_rfl) (fun i => small i.val i.property), ?_⟩
  intro D hd hc
  let := hc.to_subtype
  choose f h using fun x : D => mem_iUnion.mp (hd x.property)
  let i := ⨆ x : D, (f x).val
  have hi : i < w := Ordinal.iSup_lt_omega_one fun x => (f x).property
  have hj : Order.succ i < w := (Cardinal.isSuccLimit_omega 1).succ_lt hi
  refine ⟨⋃ j : Set.Iio (Order.succ i), stage F j.val, ?_, ?_, ?_⟩
  · exact iUnion_subset fun j => subset_iUnion (fun k : Set.Iio w => stage F k.val)
      (⟨j.val, lt_trans j.property hj⟩ : Set.Iio w)
  · intro y hy
    let x : D := ⟨y, hy⟩
    have hlt : (f x).val < Order.succ i := Order.lt_succ_of_le
      (le_ciSup (show BddAbove (range fun z : D => (f z).val) from
        ⟨w, by rintro _ ⟨z,rfl⟩; exact (f z).property.le⟩) x)
    exact mem_iUnion.mpr ⟨⟨_, hlt⟩, h x⟩
  · have hmem : stage F (Order.succ i) ⊆ M :=
      subset_iUnion (fun j : Set.Iio w => stage F j.val) ⟨_, hj⟩
    rw [stage] at hmem
    exact hmem

end

theorem support_countable {Y Z : Type u} {M : Set Y} {B : Y → Set Z} {T : Set Z}
    (h : T ⊆ ⋃ i ∈ M, B i) (hc : T.Countable) :
    ∃ D ⊆ M, D.Countable ∧ T ⊆ ⋃ i ∈ D, B i := by
  choose f hf ht using fun x : T => mem_iUnion₂.mp (h x.property)
  let := hc.to_subtype
  refine ⟨range f, range_subset_iff.mpr hf, countable_range _, ?_⟩
  intro z hz
  exact mem_iUnion₂.mpr ⟨_, mem_range_self (⟨z,hz⟩ : T), ht ⟨z,hz⟩⟩

omit [T5Space X] in
theorem cluster_witness (f : ℕ → X) : ∃ x, ∀ n, x ∈ closure (f '' Ici n) := by
  obtain ⟨x,h⟩ := exists_clusterPt_of_compactSpace (Filter.map f Filter.atTop)
  exact ⟨x, mapClusterPt_atTop_iff_forall_mem_closure.mp h⟩

omit [CompactSpace X] in
theorem dense_trace {M : Set X}
    (hm : ∀ f : ℕ → X, range f ⊆ M → ∃ x ∈ M, ∀ n, x ∈ closure (f '' Ici n))
    {H : Set X} (hc : IsClosed H) (hg : IsGδ H) :
    H ∩ closure M ⊆ closure (H ∩ M) := by
  rintro p ⟨hp,hp'⟩
  apply mem_closure_iff.mpr
  intro U hu hpu
  obtain ⟨V,hv,hpv,hvu⟩ := normal_exists_closure_subset (isClosed_singleton (x := p))
    hu (singleton_subset_iff.mpr hpu)
  obtain ⟨O,ho,hs,ht⟩ := factors hc hg
  have hex (n : ℕ) : ∃ x, x ∈ M ∧ x ∈ V ∧ ∀ k ≤ n, x ∈ O k := by
    have hh : IsOpen (V ∩ ⋂ k ∈ Finset.range (n+1), O k) :=
      hv.inter (isOpen_biInter_finset fun k _ => ho k)
    obtain ⟨x, ⟨hx,hx'⟩, hxm⟩ := mem_closure_iff.mp hp' _ hh
      ⟨hpv (mem_singleton _), mem_iInter₂.mpr fun k _ => hs k hp⟩
    exact ⟨x, hxm, hx, fun k hk => mem_iInter₂.mp hx' k (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hk))⟩
  choose f hf hv' hO using hex
  obtain ⟨x,hx,htail⟩ := hm f (range_subset_iff.mpr hf)
  refine ⟨x,hvu (closure_mono (image_subset_iff.mpr fun n _ => hv' n) (htail 0)),
    ht x ?_,hx⟩
  exact fun n => closure_mono (image_subset_iff.mpr fun k hk => hO k n hk) (htail n)

def bank (B : X → Set (Set X)) (s : Set X) := ⋃ i ∈ s, B i

omit [TopologicalSpace X] [CompactSpace X] [T5Space X] in
theorem bank_seq {B : X → Set (Set X)} {s : Set X} {J : ℕ → Set (Set X)}
    (hj : ∀ n, J n ∈ subs (bank B s)) :
    ∃ D ⊆ s, D.Countable ∧ ∀ t : Set X, D ⊆ t → ∀ n, J n ∈ subs (bank B t) := by
  obtain ⟨D,hd,hc,hh⟩ := support_countable (B := B) (M := s)
    (iUnion_subset (fun n => (hj n).1)) (countable_iUnion fun n => (hj n).2)
  exact ⟨D,hd,hc,fun t ht n => ⟨(subset_iUnion J n).trans
    (hh.trans (biUnion_subset_biUnion_left ht)), (hj n).2⟩⟩

def codeSet (J : ℕ → Set (Set X)) := ⋂ n, closure (⋃₀ J n)

omit [T5Space X] in
theorem build_points [Nonempty X] (H : X → Set X) (B : X → Set (Set X))
    (hb : ∀ x, Few (B x)) :
    ∃ M : Set X, Few M ∧
      (∀ f : ℕ → X, range f ⊆ M → ∃ x ∈ M, ∀ n, x ∈ closure (f '' Ici n)) ∧
      (∀ J : ℕ → Set (Set X), (∀ n, J n ∈ subs (bank B M)) →
        (∃ y, codeSet J ⊆ H y) → ∃ y ∈ M, codeSet J ⊆ H y) ∧
      (∀ T ∈ subs (bank B M), (∃ y, y ∉ ⋃₀ T) → ∃ y ∈ M, y ∉ ⋃₀ T) := by
  classical
  choose lim hl using (cluster_witness (X := X))
  choose! rep hr using fun (J : ℕ → Set (Set X)) (h : ∃ y, codeSet J ⊆ H y) => h
  choose! miss hw using fun (T : Set (Set X)) (h : ∃ y, y ∉ ⋃₀ T) => h
  let F (s : Set X) := (range (fun f : ℕ → s => lim fun n => (f n).val) ∪
    range (fun J : ℕ → subs (bank B s) => rep fun n => (J n).val)) ∪
      miss '' subs (bank B s)
  have hf (s : Set X) (hs : Few s) : Few (F s) := by
    have ha : Few (subs (bank B s)) := (hs.bi B (fun i _ => hb i)).subsBound
    unfold F
    apply Few.join _ (ha.img miss)
    exact Few.join (mk_range_le.trans (seq_card hs)) (mk_range_le.trans (seq_card ha))
  obtain ⟨M,hm,hc⟩ := close_countable F hf
  refine ⟨M,hm,?_,?_,?_⟩
  · intro f h
    obtain ⟨s,_,hs,ht⟩ := hc _ h (countable_range _)
    exact ⟨lim f, ht (Or.inl (Or.inl ⟨fun n => ⟨f n, hs (mem_range_self n)⟩,rfl⟩)),hl f⟩
  · intro J hj hex
    obtain ⟨D,hd,hdc,ha⟩ := bank_seq hj
    obtain ⟨s,_,hs,ht⟩ := hc _ hd hdc
    exact ⟨rep J, ht (Or.inl (Or.inr ⟨fun n => ⟨J n, ha s hs n⟩,rfl⟩)),hr J hex⟩
  · intro T h hex
    obtain ⟨D,hd,hdc,ha⟩ := bank_seq (J := fun _ => T) (B := B) (s := M) (fun _ => h)
    obtain ⟨s,_,hs,ht⟩ := hc _ hd hdc
    exact ⟨miss T, ht (Or.inr ⟨T, ha s hs 0, rfl⟩),hw T hex⟩

theorem thin_cover [Nonempty X] (H : X → Set X)
    (hh : ∀ x, IsClosed (H x) ∧ IsGδ (H x) ∧ x ∈ H x ∧ interior (H x) = ∅) :
    ∃ M : Set X, Few M ∧ (⋃ x ∈ M, H x) = Set.univ := by
  choose B hb hbo hlocal using fun x =>
    local_base (hh x).1 (hh x).2.1 (hh x).2.2.2 x (hh x).2.2.1
  choose O ho hs ht using fun x => factors (hh x).1 (hh x).2.1
  let A (x : X) := B x ∪ range (O x)
  obtain ⟨M,hm,hl,hr,hw⟩ := build_points H A fun x =>
    (hb x).join (Few.cnt (countable_range _))
  have hcov : closure M ⊆ ⋃ x ∈ M, H x := by
    intro p hp
    let T (n : ℕ) := {U ∈ bank B M | U ⊆ O p n}
    have hJ (n : ℕ) : ∃ J ∈ subs (bank A M), H p ∩ M ⊆ closure (⋃₀ J) ∧
        ⋃₀ J ⊆ O p n := by
      have hto : ∀ U ∈ T n, IsOpen U := by
        intro U hu
        obtain ⟨x,_,hx⟩ := mem_iUnion₂.mp hu.1
        exact hbo x U hx
      obtain ⟨J,⟨hj,hjc⟩,hcl⟩ := trace_closure (hh p).1 (hh p).2.1
        (hh p).2.2.2 hto
      refine ⟨J,⟨?_,hjc⟩,?_,sUnion_subset fun _ h => (hj h).2⟩
      · intro U hu
        obtain ⟨x,hx,hux⟩ := mem_iUnion₂.mp (hj hu).1
        exact mem_iUnion₂.mpr ⟨x,hx,Or.inl hux⟩
      · rintro x ⟨hx,hxm⟩
        obtain ⟨U,hu,hxu,hsub⟩ := hlocal x _ (ho p n) (hs p n hx)
        exact hcl ⟨hx, mem_sUnion.mpr
          ⟨U, ⟨mem_iUnion₂.mpr ⟨x,hxm,hu⟩,hsub⟩,hxu⟩⟩
    choose J hj hcl hsub using hJ
    have hcp : p ∈ codeSet J := mem_iInter.mpr fun n =>
      closure_minimal (hcl n) isClosed_closure
        (dense_trace hl (hh p).1 (hh p).2.1 ⟨(hh p).2.2.1,hp⟩)
    have hc : codeSet J ⊆ H p := fun x hx =>
      ht p x fun n => closure_mono (hsub n) (mem_iInter.mp hx n)
    obtain ⟨y,hy,hy'⟩ := hr J hj ⟨p,hc⟩
    exact mem_iUnion₂.mpr ⟨y,hy,hy' hcp⟩
  refine ⟨M,hm,eq_univ_of_forall fun p => ?_⟩
  by_contra hn
  have hex (x : M) : ∃ n, p ∉ O x.val n := by
    by_contra! hx
    exact hn (mem_iUnion₂.mpr ⟨x.val,x.property,ht _ p fun n => subset_closure (hx n)⟩)
  choose f hf using hex
  let W (x : M) := O x.val (f x)
  have hwc : closure M ⊆ ⋃ x, W x := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hs y _ hxy⟩
  obtain ⟨t,hcover⟩ := isClosed_closure.isCompact.elim_finite_subcover W
    (fun x => ho _ _) hwc
  have hT : W '' (t : Set M) ∈ subs (bank A M) := by
    refine ⟨?_, (t.finite_toSet.image _).countable⟩
    rintro _ ⟨x,_,rfl⟩
    exact mem_iUnion₂.mpr ⟨x.val,x.property,Or.inr (mem_range_self (f x))⟩
  obtain ⟨y,hy,hny⟩ := hw _ hT ⟨p, by
    intro h
    obtain ⟨_,⟨x,_,rfl⟩,hpx⟩ := mem_sUnion.mp h
    exact hf x hpx⟩
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (hcover (subset_closure hy))
  exact hny (mem_sUnion.mpr ⟨_,⟨x,hx,rfl⟩,hyx⟩)

end GDeltaCover

open GDeltaCover

theorem OMA.solution : type_of% @OMA.S_mo_495487.main := by
  intro X _ _ _ 𝒰 ho hu
  by_contra hbad
  obtain ⟨H,hh,hn⟩ := reduced_counterexample ho hu hbad
  have hc : IsClosed (core 𝒰) := closed_core
  let : CompactSpace (core 𝒰) := isCompact_iff_compactSpace.mp hc.isCompact
  let : Nonempty (core 𝒰) := by
    by_contra hem
    apply hn ∅ (Few.cnt countable_empty)
    exact eq_univ_of_forall fun x => (hem ⟨x⟩).elim
  obtain ⟨M,hm,he⟩ := thin_cover H hh
  exact hn M hm he
