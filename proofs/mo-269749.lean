import OMAStatements.S_mo_269749

open OMA.S_mo_269749 Set Filter Topology TopologicalSpace
open scoped OnePoint

private def Fan := OnePoint (ℕ × ℕ)
private def arm (n : ℕ) : OnePoint ℕ → Fan := OnePoint.map (fun m => (n,m))
private def arms (x : Σ _ : ℕ, OnePoint ℕ) : Fan := arm x.1 x.2
private instance : TopologicalSpace Fan := coinduced arms inferInstance

private lemma arm_cont (n : ℕ) : Continuous (arm n) := by
  apply continuous_def.2
  intro U hU
  change IsOpen[coinduced arms inferInstance] U at hU
  rw [isOpen_coinduced, isOpen_sigma_iff] at hU
  exact hU n

private lemma fan_id : @Continuous Fan (OnePoint (ℕ × ℕ)) inferInstance inferInstance (fun x => x) := by
  apply continuous_def.2
  intro U hU
  change IsOpen[coinduced arms inferInstance] ((fun x : Fan => (show OnePoint (ℕ × ℕ) from x)) ⁻¹' U)
  rw [isOpen_coinduced, isOpen_sigma_iff]
  intro n
  apply IsOpen.preimage ?_ hU
  change @Continuous (OnePoint ℕ) (OnePoint (ℕ × ℕ)) inferInstance inferInstance (OnePoint.map (fun m => (n,m)))
  apply OnePoint.continuous_map (continuous_of_discreteTopology)
  rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite,
      coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
  have hi : Function.Injective (fun m : ℕ => (n,m)) := fun _ _ h => congrArg Prod.snd h
  exact hi.tendsto_cofinite

private instance : T2Space Fan := T2Space.of_injective_continuous (X := Fan) (Y := OnePoint (ℕ × ℕ)) (fun _ _ h => h) fan_id

private lemma cg_iff (X : Type) [TopologicalSpace X] :
    OMA.S_mo_269749.IsCompactlyGenerated X ↔ CompactlyGeneratedSpace X := by
  constructor
  · intro h
    exact compactlyGeneratedSpace_of_isOpen h
  · intro h
    intro U hU
    exact CompactlyGeneratedSpace.isOpen' hU

private lemma k_lift {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {g : K → X} (hg : Continuous g) :
    Continuous[inferInstance, compactlyGenerated.{0} X] g := by
  let i : (S : CompHaus.{0}) × C(S, X) := ⟨CompHaus.of K, ⟨g,hg⟩⟩
  apply continuous_def.2
  intro U hU
  rw [TopologicalSpace.compactlyGenerated, isOpen_coinduced, isOpen_sigma_iff] at hU
  exact hU i

private lemma k_id {X : Type} [TopologicalSpace X] :
    Continuous[compactlyGenerated.{0} X, inferInstance] (id : X → X) :=
  continuous_from_compactlyGenerated id (fun _ g => g.continuous)

private abbrev Base := ℕ → ℝ
private def MoTotal := Base × Fan
private def plain : TopologicalSpace MoTotal := inferInstanceAs (TopologicalSpace (Base × Fan))
private instance : TopologicalSpace MoTotal := @compactlyGenerated.{0} MoTotal plain

private lemma total_cg : OMA.S_mo_269749.IsCompactlyGenerated MoTotal := by
  intro U hU
  change IsOpen[@compactlyGenerated.{0} MoTotal plain] U
  rw [TopologicalSpace.compactlyGenerated, isOpen_coinduced, isOpen_sigma_iff]
  intro i
  exact hU i.1 i.2 (by
    letI := plain
    exact k_lift i.2.continuous)

private lemma total_id : @Continuous MoTotal (Base × Fan) inferInstance inferInstance (fun x => x) := by
  exact @k_id MoTotal plain

private lemma lift_cont {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {g : K → Base × Fan} (hg : Continuous g) : @Continuous K MoTotal inferInstance inferInstance (fun x => g x) :=
  @k_lift MoTotal K plain _ _ _ g hg

private lemma fan_cut (M : ℕ → ℕ) :
    IsClosed ({x : Fan | ∃ n m, x = OnePoint.some (n,m) ∧ m ≤ M n}) := by
  rw [isClosed_coinduced, isClosed_sigma_iff]
  intro n
  apply (OnePoint.isClosed_iff_of_notMem (by
    rintro ⟨a,b,h,_⟩
    exact OnePoint.infty_ne_coe (a,b) h)).2
  constructor
  · exact isClosed_discrete _
  · apply Set.Finite.isCompact
    apply (Set.finite_Iic (M n)).subset
    intro m hm
    rcases hm with ⟨a,b,h,hb⟩
    have hh : (n,m) = (a,b) := Option.some.inj h
    cases hh
    exact hb

private def bad : Set MoTotal :=
  {x | ∃ n m : ℕ, x.2 = OnePoint.some (n,m) ∧ (m : ℝ) ≤ x.1 n}

private lemma bad_closed : IsClosed bad := by
  change IsClosed[@compactlyGenerated.{0} MoTotal plain] bad
  rw [TopologicalSpace.compactlyGenerated, isClosed_coinduced, isClosed_sigma_iff]
  rintro ⟨K,g⟩
  have hg : @Continuous K (Base × Fan) inferInstance inferInstance (fun k => g k) := by
    letI := plain
    exact g.continuous
  have hb : ∀ n : ℕ, ∃ M : ℕ, ∀ k : K, (g k).1 n ≤ (M : ℝ) := by
    intro n
    obtain ⟨b,hb⟩ := (isCompact_range ((continuous_apply n).comp (continuous_fst.comp hg))).bddAbove
    obtain ⟨M,hM⟩ := exists_nat_ge b
    exact ⟨M, fun k => (hb (mem_range_self k)).trans hM⟩
  choose M hM using hb
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro k hk
  change ¬ (∃ n m : ℕ, (g k).2 = OnePoint.some (n,m) ∧ (m : ℝ) ≤ (g k).1 n) at hk
  have hF := continuous_snd.comp hg
  cases h : (g k).2 using OnePoint.rec with
  | infty =>
    apply Filter.mem_of_superset ((fan_cut M).isOpen_compl.preimage hF |>.mem_nhds (by
      rintro ⟨a,b,he,_⟩
      exact OnePoint.infty_ne_coe (a,b) (h.symm.trans he)))
    intro j hj
    rintro ⟨n,m,he,hm⟩
    exact hj ⟨n,m,he, by exact_mod_cast hm.trans (hM n j)⟩
  | coe nm =>
    have hopen : IsOpen ({OnePoint.some nm} : Set (OnePoint (ℕ × ℕ))) := by
      exact (OnePoint.isOpen_iff_of_notMem (by
        intro h
        exact OnePoint.infty_ne_coe nm h)).2 (isOpen_discrete _)
    have ha : (g k).1 nm.1 < (nm.2 : ℝ) := lt_of_not_ge (fun hn => hk ⟨_,_,h,hn⟩)
    have h1 : {j : K | (g j).2 = OnePoint.some nm} ∈ 𝓝 k :=
      (hopen.preimage (fan_id.comp hF)).mem_nhds (x := k) h
    have h2 := (isOpen_lt ((continuous_apply nm.1).comp (continuous_fst.comp hg)) continuous_const).mem_nhds ha
    filter_upwards [h1,h2] with j hj hj'
    rintro ⟨n,m,he,hm⟩
    have hh : (n,m) = nm := Option.some.inj (show some (n,m) = some nm from he.symm.trans hj)
    cases hh
    exact (not_le_of_gt hj') hm

private lemma no_id : ¬ @Continuous (Base × Fan) MoTotal inferInstance inferInstance (fun x => x) := by
  intro hc
  have ho : @IsOpen (Base × Fan) inferInstance badᶜ := bad_closed.isOpen_compl.preimage hc
  have h0 : ((0 : Base), (∞ : Fan)) ∈ badᶜ := by
    rintro ⟨n,m,h,_⟩
    exact OnePoint.infty_ne_coe (n,m) h
  obtain ⟨U,V,hU,hV,h0U,h0V,hsub⟩ := isOpen_prod_iff.mp ho _ _ h0
  have hu := hU.mem_nhds h0U
  rw [nhds_pi, Filter.mem_pi] at hu
  obtain ⟨I,hI,T,hT,hTU⟩ := hu
  obtain ⟨n,hn⟩ := hI.exists_notMem
  have hv := ((hV.preimage (arm_cont n)).mem_nhds (show (∞ : OnePoint ℕ) ∈ arm n ⁻¹' V from h0V))
  have ht : Tendsto (OnePoint.some : ℕ → OnePoint ℕ) atTop (𝓝 ∞) := by
    rw [← Nat.cofinite_eq_atTop, ← cocompact_eq_cofinite, ← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  obtain ⟨m,hm⟩ := (ht.eventually_mem hv).exists
  let b : Base := fun i => if i = n then m else 0
  have hb : b ∈ U := hTU (fun i hi => by
    change (if i = n then (m : ℝ) else 0) ∈ T i
    rw [if_neg (ne_of_mem_of_not_mem hi hn)]
    exact mem_of_mem_nhds (hT i))
  have hv' : OnePoint.some (n,m) ∈ V := hm
  have hbad : (b, OnePoint.some (n,m)) ∈ bad := ⟨n,m,rfl,by simp [b]⟩
  exact (hsub (show (b, OnePoint.some (n,m)) ∈ U ×ˢ V from ⟨hb,hv'⟩)) hbad

theorem OMA.solution : type_of% @OMA.S_mo_269749.main := by
  classical
  refine ⟨MoTotal, Base, inferInstance, inferInstance, Prod.fst, ?_, inferInstance, ?_, ?_⟩
  · exact T2Space.of_injective_continuous (X := MoTotal) (Y := Base × Fan) (fun _ _ h => h) total_id
  · refine ⟨continuous_fst.comp total_id, total_cg, (cg_iff Base).2 inferInstance, ?_⟩
    intro Z tZ hZ f H hf hH h0
    haveI : CompactlyGeneratedSpace Z := (cg_iff Z).1 hZ
    let L : Z × unitInterval → MoTotal := fun x => (H x, (f x.1).2)
    have hL : @Continuous (Z × unitInterval) (Base × Fan) inferInstance inferInstance (fun x => L x) :=
      hH.prodMk (continuous_snd.comp (total_id.comp (hf.comp continuous_fst)))
    let G : Z → C(unitInterval, MoTotal) := fun z => ⟨fun t => L (z,t),
      lift_cont (hL.comp (continuous_const.prodMk continuous_id))⟩
    have hG : Continuous G := by
      apply continuous_from_compactlyGeneratedSpace G
      intro K _ _ _ g hg
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact lift_cont (hL.comp (hg.prodMap continuous_id))
    refine ⟨L, ContinuousMap.continuous_uncurry_of_continuous ⟨G,hG⟩, ?_, fun _ _ => rfl⟩
    intro z
    exact Prod.ext (h0 z).symm rfl
  · intro h
    let Z := Base × Fan
    let f : Z → MoTotal := fun x => (0,x.2)
    have hf : Continuous f := by
      haveI : CompactlyGeneratedSpace Fan :=
        compactlyGeneratedSpace_of_coinduced (f := arms) continuous_coinduced_rng rfl
      have hc : @Continuous Fan MoTotal inferInstance inferInstance (fun y => (0,y)) := by
        apply continuous_from_compactlyGeneratedSpace
        intro K _ _ _ g hg
        exact lift_cont (continuous_const.prodMk hg)
      exact hc.comp continuous_snd
    let H : Z × unitInterval → Base := fun x n => (x.2 : ℝ) * x.1.1 n
    have hH : Continuous H := continuous_pi fun n => by
      exact (continuous_subtype_val.comp continuous_snd).mul ((continuous_apply n).comp (continuous_fst.comp continuous_fst))
    obtain ⟨L,hL,h0,hp⟩ := h.2 Z f H hf hH (fun z => by ext n; simp [f,H])
    have hx (z : Z) : (L (z,1)).2 = z.2 := by
      let q : unitInterval → OnePoint (ℕ × ℕ) := fun t => (L (z,t)).2
      have hq : Continuous q := fan_id.comp (continuous_snd.comp (total_id.comp (hL.comp (continuous_const.prodMk continuous_id))))
      have hs := (isPreconnected_range hq).subsingleton
      have heq := congrArg (fun x : MoTotal => x.2) (h0 z)
      change (L (z,0)).2 = z.2 at heq
      exact (hs (mem_range_self (1 : unitInterval)) (mem_range_self (0 : unitInterval))).trans heq
    have he (z : Z) : L (z,1) = (z : MoTotal) := Prod.ext (by simpa [H] using hp z 1) (hx z)
    apply no_id
    exact (hL.comp (continuous_id.prodMk continuous_const)).congr he
