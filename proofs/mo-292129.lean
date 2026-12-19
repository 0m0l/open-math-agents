import OMAStatements.S_mo_292129

namespace OMA.X_mo_292129

open Set Filter Topology
open Function (Injective)

abbrev Word := List Bool
abbrev Path := ℕ → Bool

def branch (b : Path) : Set Word := range (PiNat.res b)

def flipped (b : Path) (n : ℕ) : Path := Function.update b n (!b n)

def side (b : Path) (n : ℕ) : Word := PiNat.res (flipped b n) (n + 1)

def comb (b : Path) (k : ℕ) : Set Word :=
  range fun j => side b (Nat.pair k j)

@[simp] lemma side_length (b : Path) (n : ℕ) : (side b n).length = n + 1 :=
  PiNat.res_length _ _

lemma flipped_apply_ne (b : Path) {i n : ℕ} (h : i ≠ n) : flipped b n i = b i :=
  Function.update_of_ne h _ _

@[simp] lemma flipped_apply_same (b : Path) (n : ℕ) :
    flipped b n n = !b n := Function.update_self _ _ _

lemma res_inj_len (b c : Path) {m n : ℕ} (h : PiNat.res b m = PiNat.res c n) :
    m = n := by simpa only [PiNat.res_length] using congrArg List.length h

lemma res_equal_at (b c : Path) {m n i : ℕ} (h : PiNat.res b m = PiNat.res c n)
    (hi : i < m) : b i = c i := by
  obtain rfl := res_inj_len b c h
  exact PiNat.res_eq_res.mp h hi

lemma side_injective (b : Path) : Injective (side b) := by
  intro m n h
  simpa only [side_length, Nat.add_right_cancel_iff] using congrArg List.length h

lemma branch_infinite (b : Path) : (branch b).Infinite :=
  infinite_range_of_injective fun _ _ => res_inj_len b b

lemma comb_infinite (b : Path) (k : ℕ) : (comb b k).Infinite :=
  infinite_range_of_injective ((side_injective b).comp fun _ _ h => (Nat.pair_eq_pair.mp h).2)

lemma branch_inter_branch {b c : Path} (h : b ≠ c) : (branch b ∩ branch c).Finite := by
  have ⟨i, hi⟩ : ∃ i, b i ≠ c i := by
    by_contra! hc
    exact h (funext hc)
  apply ((finite_Iic i).image (PiNat.res b)).subset
  rintro _ ⟨⟨m, rfl⟩, n, hn⟩
  refine ⟨m, ?_, rfl⟩
  exact not_lt.mp fun hm => hi (res_equal_at b c hn.symm hm)

lemma side_not_mem_branch (b : Path) (n : ℕ) : side b n ∉ branch b := by
  rintro ⟨m, hm⟩
  have he := res_inj_len b (flipped b n) hm
  have hb := res_equal_at b (flipped b n) hm (show n < m by omega)
  rw [flipped_apply_same] at hb
  exact Bool.not_ne_self _ hb.symm

lemma branch_inter_comb (b c : Path) (k : ℕ) : (branch b ∩ comb c k).Finite := by
  by_cases h : b = c
  · subst c
    apply finite_empty.subset
    rintro _ ⟨hw, j, rfl⟩
    exact (side_not_mem_branch b _ hw).elim
  have ⟨i, hi⟩ : ∃ i, b i ≠ c i := by
    by_contra! hc
    exact h (funext hc)
  apply ((finite_Iic i).image (side c)).subset
  rintro _ ⟨⟨m, hm⟩, j, rfl⟩
  refine ⟨Nat.pair k j, ?_, rfl⟩
  have hl := res_inj_len b (flipped c (Nat.pair k j)) hm
  change Nat.pair k j ≤ i
  apply not_lt.mp
  intro hj
  have hc := res_equal_at b (flipped c (Nat.pair k j)) hm (show i < m by omega)
  rw [flipped_apply_ne c hj.ne] at hc
  exact hi hc

lemma comb_inter_comb {b c : Path} {k l : ℕ} (h : b ≠ c ∨ k ≠ l) :
    (comb b k ∩ comb c l).Finite := by
  by_cases hbc : b = c
  · subst c
    have hkl := h.resolve_left (not_not_intro rfl)
    apply finite_empty.subset
    rintro _ ⟨⟨i, rfl⟩, j, hj⟩
    exact (hkl (Nat.pair_eq_pair.mp (side_injective b hj.symm)).1).elim
  have ⟨i, hi⟩ : ∃ i, b i ≠ c i := by
    by_contra! hc
    exact hbc (funext hc)
  apply ((finite_Iic i).image (side b)).subset
  rintro _ ⟨⟨j, rfl⟩, m, hm⟩
  refine ⟨Nat.pair k j, ?_, rfl⟩
  have he := (Nat.add_right_cancel_iff.mp (by
    simpa only [side_length] using congrArg List.length hm)).symm
  change Nat.pair k j ≤ i
  apply not_lt.mp
  intro hj
  have hc := res_equal_at (flipped b (Nat.pair k j)) (flipped c (Nat.pair l m))
    hm.symm (show i < Nat.pair k j + 1 by omega)
  rw [flipped_apply_ne b hj.ne, flipped_apply_ne c (show i ≠ Nat.pair l m by omega)] at hc
  exact hi hc

def AlmostDisjoint (F : Set (Set Word)) : Prop :=
  (∀ a ∈ F, a.Infinite) ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Finite

/-- Every branch and every one of its disjoint sets of offshoots belongs to the initial family. -/
def seeds : Set (Set Word) :=
  range branch ∪ range (fun p : Path × ℕ => comb p.1 p.2)

lemma seeds_ad : AlmostDisjoint seeds := by
  constructor
  · rintro _ (⟨b, rfl⟩ | ⟨⟨b, k⟩, rfl⟩)
    · exact branch_infinite b
    · exact comb_infinite b k
  · rintro _ (⟨b, rfl⟩ | ⟨⟨b, k⟩, rfl⟩) _ (⟨c, rfl⟩ | ⟨⟨c, l⟩, rfl⟩) h
    · exact branch_inter_branch fun hc => h (congrArg branch hc)
    · exact branch_inter_comb b c l
    · rw [inter_comm]
      exact branch_inter_comb c b k
    · apply comb_inter_comb
      by_contra! he
      have hb : b = c := he.1
      have hk : k = l := he.2
      exact h (by subst c; subst l; rfl)

lemma extend_ad : ∃ F : Set (Set Word), seeds ⊆ F ∧ AlmostDisjoint F ∧
    ∀ A : Set Word, A.Infinite → ∃ B ∈ F, (A ∩ B).Infinite := by
  have hchains : ∀ C ⊆ ({F | AlmostDisjoint F} : Set (Set (Set Word))),
      IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ ub ∈ ({F | AlmostDisjoint F} : Set (Set (Set Word))), ∀ S ∈ C, S ⊆ ub := by
    intro C hC hchain _
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun S hS => subset_sUnion_of_mem hS⟩
    · intro A hA
      obtain ⟨S, hS, hAS⟩ := mem_sUnion.mp hA
      exact (show AlmostDisjoint S from hC hS).1 A hAS
    · intro A hA B hB hne
      obtain ⟨S, hS, hAS⟩ := mem_sUnion.mp hA
      obtain ⟨T, hT, hBT⟩ := mem_sUnion.mp hB
      rcases hchain.total hS hT with hST | hTS
      · exact (show AlmostDisjoint T from hC hT).2 A (hST hAS) B hBT hne
      · exact (show AlmostDisjoint S from hC hS).2 A hAS B (hTS hBT) hne
  obtain ⟨F, hseed, hmax⟩ :=
    zorn_subset_nonempty {F | AlmostDisjoint F} hchains seeds seeds_ad
  refine ⟨F, hseed, hmax.prop, fun A hA => ?_⟩
  by_contra! h
  have hi : AlmostDisjoint (insert A F) := by
    constructor
    · rintro B (rfl | hB)
      · exact hA
      · exact hmax.prop.1 B hB
    · rintro B (rfl | hB) C (rfl | hC) hne
      · exact (hne rfl).elim
      · exact h C hC
      · rw [inter_comm]
        exact h B hB
      · exact hmax.prop.2 B hB C hC hne
  have hAF := hmax.mem_of_prop_insert hi
  exact hA (by simpa only [inter_self] using h A hAF)


abbrev Sparse (F : Set (Set Word)) (A : Set Word) : Prop :=
  ∃ S : Set (Set Word), S.Finite ∧ S ⊆ F ∧ (A \ ⋃₀ S).Finite

lemma Sparse.mono {F : Set (Set Word)} {A B : Set Word} (h : Sparse F B)
    (hAB : A ⊆ B) : Sparse F A := by
  obtain ⟨S, hf, hF, hB⟩ := h
  exact ⟨S, hf, hF, hB.subset fun _ hx => ⟨hAB hx.1, hx.2⟩⟩

lemma Sparse.union {F : Set (Set Word)} {A B : Set Word} (hA : Sparse F A)
    (hB : Sparse F B) : Sparse F (A ∪ B) := by
  obtain ⟨S, hS, hSF, hA⟩ := hA
  obtain ⟨T, hT, hTF, hB⟩ := hB
  refine ⟨S ∪ T, hS.union hT, union_subset hSF hTF, (hA.union hB).subset ?_⟩
  rw [sUnion_union]
  grind

abbrev Ambient (F : Set (Set Word)) := Option (Word ⊕ F)
abbrev RootSpace := Option Word
abbrev leaf {F : Set (Set Word)} (w : Word) : Ambient F := some (Sum.inl w)
abbrev middle {F : Set (Set Word)} (s : F) : Ambient F := some (Sum.inr s)
def rootMap {F : Set (Set Word)} : RootSpace → Ambient F
  | none => none
  | some w => leaf w

lemma rootMap_injective (F : Set (Set Word)) : Injective (@rootMap F) := by
  intro a b h
  cases a <;> cases b <;> simpa [rootMap] using h

/-- The convergent sequences of the almost disjoint family and the point at infinity
give the closed sets of the ambient space. -/
def ClosedAmbient (F : Set (Set Word)) (C : Set (Ambient F)) : Prop :=
  (∀ s : F, ((leaf ⁻¹' C) ∩ s.val).Infinite → middle s ∈ C) ∧
  (none ∉ C → (middle ⁻¹' C).Finite ∧ Sparse F (leaf ⁻¹' C))

def ambientTopology (F : Set (Set Word)) : TopologicalSpace (Ambient F) :=
  TopologicalSpace.ofClosed {C | ClosedAmbient F C}
    (by
      change ClosedAmbient F ∅
      refine ⟨?_, fun _ => ⟨?_, ∅, finite_empty, empty_subset _, ?_⟩⟩
      · simp
      · simp
      · simp)
    (by
      intro C hC
      change ClosedAmbient F (⋂₀ C)
      have hc : ∀ A ∈ C, ClosedAmbient F A := fun _ hA => hC hA
      constructor
      · intro s h
        apply mem_sInter.mpr
        intro A hA
        exact (hc A hA).1 s (h.mono (by grind [mem_sInter]))
      · intro h
        have ⟨A, hA, hn⟩ : ∃ A ∈ C, none ∉ A := by
          simpa only [mem_sInter, not_forall, exists_prop] using h
        have hs := (hc A hA).2 hn
        have hsub : ⋂₀ C ⊆ A := sInter_subset_of_mem hA
        exact ⟨hs.1.subset (preimage_mono hsub), hs.2.mono (preimage_mono hsub)⟩)
    (by
      intro A hA B hB
      change ClosedAmbient F A at hA
      change ClosedAmbient F B at hB
      change ClosedAmbient F (A ∪ B)
      constructor
      · intro s hs
        by_contra! h
        have ha := not_infinite.mp (mt (hA.1 s) (fun hh => h (Or.inl hh)))
        have hb := not_infinite.mp (mt (hB.1 s) (fun hh => h (Or.inr hh)))
        exact hs ((ha.union hb).subset (by grind))
      · intro h
        have ha := hA.2 (fun hh => h (Or.inl hh))
        have hb := hB.2 (fun hh => h (Or.inr hh))
        exact ⟨ha.1.union hb.1, ha.2.union hb.2⟩)

def rootTopology (F : Set (Set Word)) : TopologicalSpace RootSpace :=
  TopologicalSpace.induced (@rootMap F) (ambientTopology F)

lemma isClosed_ambient {F : Set (Set Word)} {C : Set (Ambient F)} :
    @IsClosed _ (ambientTopology F) C ↔ ClosedAmbient F C := by
  letI := ambientTopology F
  rw [← isOpen_compl_iff]
  change ClosedAmbient F Cᶜᶜ ↔ ClosedAmbient F C
  rw [compl_compl]

lemma rootMap_embedding (F : Set (Set Word)) :
    @IsEmbedding _ _ (rootTopology F) (ambientTopology F) rootMap := by
  letI := rootTopology F
  letI := ambientTopology F
  exact ⟨⟨rfl⟩, rootMap_injective F⟩

lemma eventually_not_mem_finite {α : Type*} {a : ℕ → α} (ha : Injective a)
    {B : Set α} (hB : B.Finite) : ∀ᶠ n in atTop, a n ∉ B :=
  Nat.cofinite_eq_atTop ▸ (hB.preimage ha.injOn).eventually_cofinite_notMem

lemma ambient_sequential {F : Set (Set Word)}
    (hmax : ∀ A : Set Word, A.Infinite → ∃ B ∈ F, (A ∩ B).Infinite) :
    @SequentialSpace _ (ambientTopology F) := by
  letI := ambientTopology F
  refine ⟨fun C hC => isClosed_ambient.mpr ?_⟩
  have hmid : ∀ s : F, ((leaf ⁻¹' C) ∩ s.val).Infinite → middle s ∈ C := by
    intro s hs
    let a : ℕ ↪ ((leaf ⁻¹' C) ∩ s.val : Set Word) := hs.natEmbedding _
    apply hC (x := fun n => leaf (a n).val) (fun n => (a n).prop.1)
    rw [Filter.Tendsto, le_nhds_iff]
    intro U hmem hU
    have hfin : ((leaf ⁻¹' Uᶜ) ∩ s.val).Finite := by
      apply not_infinite.mp
      exact mt ((isClosed_ambient.mp hU.isClosed_compl).1 s) (by simpa using hmem)
    change ∀ᶠ n in atTop, _
    filter_upwards [eventually_not_mem_finite (Subtype.val_injective.comp a.injective) hfin] with n hn
    exact not_not.mp (fun h => hn ⟨h, (a n).prop.2⟩)
  refine ⟨hmid, fun hnone => ?_⟩
  have hfinite : (middle ⁻¹' C).Finite := by
    by_contra! hinf
    let a : ℕ ↪ (middle ⁻¹' C : Set F) := hinf.natEmbedding _
    apply hnone
    apply hC (x := fun n => middle (a n).val) (fun n => (a n).prop)
    rw [Filter.Tendsto, le_nhds_iff]
    intro U hmem hU
    have hf := ((isClosed_ambient.mp hU.isClosed_compl).2 (by simpa using hmem)).1
    change ∀ᶠ n in atTop, _
    filter_upwards [eventually_not_mem_finite (Subtype.val_injective.comp a.injective) hf] with n hn
    exact not_not.mp hn
  let S : Set (Set Word) := Subtype.val '' (middle ⁻¹' C : Set F)
  refine ⟨hfinite, S, hfinite.image _, ?_, ?_⟩
  · rintro B ⟨s, _, rfl⟩
    exact s.prop
  · by_contra! h
    obtain ⟨B, hB, hinf⟩ := hmax _ h
    have hs : middle (⟨B, hB⟩ : F) ∈ C := hmid _ (hinf.mono (by grind))
    have hBS : B ∈ S := ⟨⟨B, hB⟩, hs, rfl⟩
    exact hinf (finite_empty.subset (by
      intro w hw
      exact (hw.1.2 (mem_sUnion_of_mem hw.2 hBS)).elim))

lemma leaf_branch_closed {F : Set (Set Word)} (had : AlmostDisjoint F) {B : Set Word}
    (hB : B ∈ F) : @IsClosed _ (rootTopology F) (Option.some '' B) := by
  letI := ambientTopology F
  letI := rootTopology F
  let C : Set (Ambient F) := leaf '' B ∪ {middle (⟨B, hB⟩ : F)}
  have hleaf : leaf ⁻¹' C = B := by ext w; simp [C]
  have hmiddle : middle ⁻¹' C = {⟨B, hB⟩} := by ext s; simp [C]
  have hC : IsClosed C := by
    apply isClosed_ambient.mpr
    constructor
    · intro s hs
      rw [hleaf] at hs
      have he : B = s.val := by
        by_contra h
        exact hs (had.2 B hB s.val s.prop h)
      simp [C, he]
    · intro _
      rw [hmiddle, hleaf]
      refine ⟨finite_singleton _, {B}, finite_singleton _,
        singleton_subset_iff.mpr hB, by simp⟩
  have he : rootMap ⁻¹' C = Option.some '' B := by
    ext a
    cases a <;> simp [rootMap, C]
  rw [← he]
  exact hC.preimage (rootMap_embedding F).continuous

lemma leaf_open (F : Set (Set Word)) (w : Word) :
    @IsOpen _ (rootTopology F) {some w} := by
  letI := ambientTopology F
  letI := rootTopology F
  have h : IsOpen ({leaf w} : Set (Ambient F)) := by
    rw [← isClosed_compl_iff, isClosed_ambient]
    simp [ClosedAmbient]
  have h' := h.preimage (rootMap_embedding F).continuous
  convert h' using 1
  ext a
  cases a <;> simp [rootMap]

lemma compact_root_finite {F : Set (Set Word)} (had : AlmostDisjoint F)
    (hmax : ∀ A : Set Word, A.Infinite → ∃ B ∈ F, (A ∩ B).Infinite)
    {K : Set RootSpace} (hK : @IsCompact _ (rootTopology F) K) : K.Finite := by
  letI := rootTopology F
  by_contra! h
  have hinf : (Option.some ⁻¹' K : Set Word).Infinite := by
    intro hf
    apply h ((hf.image Option.some).insert none |>.subset ?_)
    intro a ha
    cases a <;> simp [ha]
  obtain ⟨B, hB, hInf⟩ := hmax _ hinf
  have hk : IsCompact (K ∩ Option.some '' B) := hK.inter_right (leaf_branch_closed had hB)
  have hd : IsDiscrete (K ∩ Option.some '' B) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    rintro _ ⟨hwK, w, hwB, rfl⟩
    exact ⟨{some w}, leaf_open F w, by simpa using And.intro hwK hwB⟩
  have hi : Injective (Option.some : Word → RootSpace) := fun _ _ h => Option.some.inj h
  exact hInf (((hk.finite hd).preimage hi.injOn).subset fun w hw =>
    ⟨hw.1, ⟨w, hw.2, rfl⟩⟩)


open OMA.S_mo_292129

lemma root_countable_network {F : Set (Set Word)} (had : AlmostDisjoint F)
    (hmax : ∀ A : Set Word, A.Infinite → ∃ B ∈ F, (A ∩ B).Infinite) :
    @HasCountableKNetwork RootSpace (rootTopology F) := by
  letI := rootTopology F
  refine ⟨range fun x : RootSpace => {x}, countable_range _, ?_⟩
  intro U hU K hK hKU
  have hf := compact_root_finite had hmax hK
  refine ⟨(fun x => {x}) '' K, hf.image _, ?_, ?_, ?_⟩
  · exact image_subset_range _ _
  · intro x hx
    exact mem_sUnion_of_mem (mem_singleton x) ⟨x, hx, rfl⟩
  · rintro x ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hKU hy

lemma finite_intersects_of_forbidden {Z : Type} [TopologicalSpace Z]
    {N : Set (Set Z)} (hn : IsKNetwork N) {U A : Set Z} (hu : IsOpen U)
    (havoid : ∀ V ∈ N, V ⊆ U → (V ∩ A).Finite) {K : Set Z}
    (hk : IsCompact K) (hku : K ⊆ U) : (K ∩ A).Finite := by
  obtain ⟨S, hs, hsN, hkS, hsU⟩ := hn U hu K hk hku
  have hf := hs.biUnion (t := fun V => V ∩ A) fun V hV =>
    havoid V (hsN hV) ((subset_sUnion_of_mem hV).trans hsU)
  apply hf.subset
  rintro x ⟨hxK, hxA⟩
  obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp (hkS hxK)
  exact mem_iUnion₂.mpr ⟨V, hV, hxV, hxA⟩

/-- In a sequential space with a k-network, a set accumulating at a point outside the
closures of its singletons must meet some network member infinitely in each neighborhood. -/
lemma open_sequence_hits {Z : Type} [TopologicalSpace Z] [SequentialSpace Z]
    {N : Set (Set Z)} (hn : IsKNetwork N) {U A : Set Z} (hu : IsOpen U)
    {x : Z} (hx : x ∈ U) (hxA : x ∈ closure A)
    (hsep : ∀ a ∈ A, x ∉ closure ({a} : Set Z)) :
    ∃ V ∈ N, V ⊆ U ∧ (V ∩ A).Infinite := by
  classical
  by_contra! hav
  let B : Set Z := Uᶜ ∪ ⋃ a ∈ A ∩ U, closure ({a} : Set Z)
  have hB : IsClosed B := by
    apply IsSeqClosed.isClosed
    intro s z hs hsz
    by_cases hz : z ∈ U
    swap
    · exact Or.inl hz
    obtain ⟨a₀, ha₀U, ha₀A⟩ := mem_closure_iff.mp hxA U hu hx
    have hchoose (n : ℕ) : ∃ a ∈ A ∩ U, s n ∈ U → s n ∈ closure ({a} : Set Z) := by
      by_cases hsn : s n ∈ U
      · have h := (hs n).resolve_left (show s n ∉ Uᶜ from not_not_intro hsn)
        obtain ⟨a, ha, hsa⟩ := mem_iUnion₂.mp h
        exact ⟨a, ha, fun _ => hsa⟩
      · exact ⟨a₀, ⟨ha₀A, ha₀U⟩, fun h => (hsn h).elim⟩
    choose a ha hsa using hchoose
    have hseq : Tendsto a atTop (𝓝 z) := by
      rw [Filter.Tendsto, le_nhds_iff]
      intro W hzW hW
      change ∀ᶠ n in atTop, a n ∈ W
      filter_upwards [hsz.eventually_mem (hu.mem_nhds hz), hsz.eventually_mem (hW.mem_nhds hzW)]
        with n hnU hnW
      obtain ⟨w, hwW, hw⟩ := mem_closure_iff.mp (hsa n hnU) W hW hnW
      rwa [mem_singleton_iff.mp hw] at hwW
    have hcomp := hseq.isCompact_insert_range
    have hsub : insert z (range a) ⊆ U := by
      rintro _ (rfl | ⟨n, rfl⟩)
      · exact hz
      · exact (ha n).2
    have hf := finite_intersects_of_forbidden hn hu hav hcomp hsub
    have hfinite : (range a).Finite := hf.subset (by
      rintro _ ⟨n, rfl⟩
      exact ⟨Or.inr (mem_range_self _), (ha n).1⟩)
    let C : Set Z := ⋃ w ∈ range a, closure ({w} : Set Z)
    have hc : IsClosed C := hfinite.isClosed_biUnion fun _ _ => isClosed_closure
    have hCa : ∀ n, a n ∈ C := fun n => mem_iUnion₂.mpr
      ⟨a n, mem_range_self _, subset_closure (mem_singleton _)⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := mem_iUnion₂.mp (hc.isSeqClosed hCa hseq)
    exact Or.inr (mem_iUnion₂.mpr ⟨a n, ha n, hn⟩)
  have hx' : x ∈ closure (A ∩ U) := by
    rw [mem_closure_iff]
    intro V hV hxV
    obtain ⟨a, ha, haA⟩ := mem_closure_iff.mp hxA (V ∩ U) (hV.inter hu) ⟨hxV, hx⟩
    exact ⟨a, ha.1, haA, ha.2⟩
  have hxB : x ∈ B := closure_minimal (fun a ha =>
    Or.inr (mem_iUnion₂.mpr ⟨a, ha, subset_closure (mem_singleton _)⟩)) hB hx'
  rcases hxB with hxU | hxC
  · exact hxU hx
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxC
    exact hsep a ha.1 hxa

def hits (N : Set Word) : Set Path := {b | ∃ n, PiNat.res b n ∈ N}

lemma hits_open (N : Set Word) : IsOpen (hits N) := by
  apply (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).isOpen_iff.mpr
  intro b hb
  obtain ⟨n, hn⟩ := hb
  refine ⟨PiNat.cylinder b n, ⟨b, n, rfl⟩, PiNat.self_mem_cylinder b n, ?_⟩
  intro c hc
  rw [PiNat.cylinder_eq_res] at hc
  exact ⟨n, by simpa only [mem_setOf_eq.mp hc] using hn⟩

/-- A Baire generic path that misses a network member has only finitely many
offshoots in that member. -/
lemma generic_path {ι : Type*} [Countable ι] (N : ι → Set Word) :
    ∃ b : Path, ∀ j, b ∉ hits (N j) → ((range (side b)) ∩ N j).Finite := by
  let S (j : ι) := (frontier (hits (N j))ᶜ)ᶜ
  have hS : Dense (⋂ j, S j) := by
    refine dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl) fun j x => ?_
    rw [show S j = (frontier (hits (N j))ᶜ)ᶜ by rfl, closure_compl,
      interior_frontier (hits_open (N j)).isClosed_compl]
    simp
  obtain ⟨b, hb⟩ := hS.nonempty
  refine ⟨b, fun j hj => ?_⟩
  have hs : b ∈ S j := mem_iInter.mp hb j
  have hi : b ∈ interior (hits (N j))ᶜ := by
    rw [show S j = (frontier (hits (N j))ᶜ)ᶜ by rfl, frontier_compl,
      compl_frontier_eq_union_interior] at hs
    exact hs.resolve_left (fun h => hj (interior_subset h))
  obtain ⟨_, ⟨c, k, rfl⟩, hk, hkc⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hi isOpen_interior
  refine ((finite_Iio k).image (side b)).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  refine ⟨n, ?_, rfl⟩
  change n < k
  by_contra! h
  have hf : flipped b n ∈ PiNat.cylinder c k := by
    apply PiNat.mem_cylinder_iff.mpr
    intro i hki
    rw [flipped_apply_ne b (show i ≠ n by omega)]
    exact PiNat.mem_cylinder_iff.mp hk i hki
  exact (interior_subset (hkc hf) : flipped b n ∉ hits (N j)) ⟨n + 1, hn⟩

lemma side_not_sparse {F : Set (Set Word)} (hseed : seeds ⊆ F) (had : AlmostDisjoint F)
    (b : Path) : ¬ Sparse F (range (side b)) := by
  rintro ⟨S, hSf, hSF, hside⟩
  have hinj : Injective (comb b) := by
    intro k l h
    by_contra hne
    have hfin := comb_inter_comb (b := b) (c := b) (Or.inr hne)
    rw [← h, inter_self] at hfin
    exact comb_infinite b k hfin
  obtain ⟨k, hk⟩ := (hSf.preimage hinj.injOn).exists_notMem
  have hint : ((comb b k) ∩ ⋃₀ S).Finite := by
    rw [sUnion_eq_biUnion, inter_iUnion₂]
    exact hSf.biUnion fun T hT =>
      had.2 _ (hseed (Or.inr ⟨(b,k), rfl⟩)) T (hSF hT)
        (fun e => hk (show comb b k ∈ S by
          change comb b k = T at e
          rwa [e]))
  apply comb_infinite b k
  apply (hint.union hside).subset
  rintro _ ⟨n, rfl⟩
  by_cases h : side b (Nat.pair k n) ∈ ⋃₀ S
  · exact Or.inl ⟨mem_range_self n, h⟩
  · exact Or.inr ⟨mem_range_self _, h⟩

lemma closure_root {F : Set (Set Word)} {A : Set Word} (hA : ¬ Sparse F A) :
    none ∈ @closure RootSpace (rootTopology F) (Option.some '' A) := by
  letI := ambientTopology F
  letI := rootTopology F
  rw [mem_closure_iff]
  intro U hu hU
  obtain ⟨V, hv, rfl⟩ := (rootMap_embedding F).isInducing.isOpen_iff.mp hu
  have hsmall := ((isClosed_ambient.mp hv.isClosed_compl).2 (by simpa [rootMap] using hU)).2
  by_contra h
  exact hA (hsmall.mono (fun w hw => by
    change leaf w ∉ V
    intro hvw
    exact h ⟨some w, hvw, w, hw, rfl⟩))

lemma root_open_remove_leaf {F : Set (Set Word)} (w : Word) :
    @IsOpen _ (rootTopology F) ({some w}ᶜ) := by
  letI := ambientTopology F
  letI := rootTopology F
  have hc : IsClosed ({leaf w} : Set (Ambient F)) := by
    apply isClosed_ambient.mpr
    have hl : leaf ⁻¹' ({leaf w} : Set (Ambient F)) = {w} := by ext z; simp
    unfold ClosedAmbient
    rw [hl]
    refine ⟨?_, fun _ => ⟨?_, ∅, finite_empty, empty_subset _, by simp⟩⟩
    · intro s hs
      exact (hs ((finite_singleton w).subset inter_subset_left)).elim
    · apply finite_empty.subset
      intro s hs
      have he : Sum.inr s = Sum.inl w := Option.some.inj (mem_singleton_iff.mp hs)
      cases he
  have he : rootMap ⁻¹' ({leaf w} : Set (Ambient F)) = {some w} := by
    ext a
    cases a <;> simp [rootMap]
  rw [isOpen_compl_iff, ← he]
  exact hc.preimage (rootMap_embedding F).continuous

lemma cannot_embed {F : Set (Set Word)} (hseed : seeds ⊆ F)
    (had : AlmostDisjoint F)
    {Z : Type} [TopologicalSpace Z] [SequentialSpace Z] (f : RootSpace → Z)
    (hf : @IsEmbedding _ _ (rootTopology F) _ f)
    {N : Set (Set Z)} (hN : N.Countable) (hn : IsKNetwork N) : False := by
  letI := rootTopology F
  letI : Countable N := hN.to_subtype
  let leafZ (w : Word) := f (some w)
  let nWords (V : N) := leafZ ⁻¹' V.val
  obtain ⟨b, hb⟩ := generic_path nWords
  have ho : IsOpen (Option.some '' branch b : Set RootSpace)ᶜ :=
    (leaf_branch_closed had (hseed (Or.inl (mem_range_self b)))).isOpen_compl
  obtain ⟨U, hu, hU⟩ := hf.isInducing.isOpen_iff.mp ho
  have hx : f none ∈ U := by
    change none ∈ f ⁻¹' U
    rw [hU]
    simp
  let A := range (side b)
  have hc : f none ∈ closure (leafZ '' A) := by
    have h := mem_closure_image hf.continuous.continuousAt
      (closure_root (side_not_sparse hseed had b))
    simpa only [image_image] using h
  have hsep : ∀ a ∈ leafZ '' A, f none ∉ closure ({a} : Set Z) := by
    rintro a ⟨w, hw, rfl⟩
    obtain ⟨V, hv, hV⟩ := hf.isInducing.isOpen_iff.mp (root_open_remove_leaf (F := F) w)
    intro h
    have hxV : f none ∈ V := by
      change none ∈ f ⁻¹' V
      rw [hV]
      simp
    obtain ⟨z, hz, rfl⟩ := mem_closure_iff.mp h V hv hxV
    have hnot : some w ∈ f ⁻¹' V := hz
    rw [hV] at hnot
    exact hnot (mem_singleton _)
  obtain ⟨V, hV, hVU, hVA⟩ := open_sequence_hits hn hu hx hc hsep
  have hVb : b ∉ hits (nWords ⟨V, hV⟩) := by
    rintro ⟨n, h⟩
    have he : some (PiNat.res b n) ∈ f ⁻¹' U := hVU h
    rw [hU] at he
    exact he ⟨PiNat.res b n, mem_range_self n, rfl⟩
  exact hVA (((hb ⟨V, hV⟩ hVb).image leafZ).subset (by
    rintro z ⟨hz, w, hw, rfl⟩
    exact ⟨w, ⟨hw, hz⟩, rfl⟩))

lemma counterexample :
    ¬ (∀ (X : Type) [TopologicalSpace X], IsSubsequential X → HasCountableKNetwork X →
      ∃ (Z : Type) (_ : TopologicalSpace Z), SequentialSpace Z ∧ HasCountableKNetwork Z ∧
        ∃ f : X → Z, Topology.IsEmbedding f) := by
  intro h
  obtain ⟨F, hseed, had, hmax⟩ := extend_ad
  letI := rootTopology F
  have hsub : IsSubsequential RootSpace :=
    ⟨Ambient F, ambientTopology F, ambient_sequential hmax, rootMap, rootMap_embedding F⟩
  obtain ⟨Z, tZ, seqZ, ⟨N, hN, hn⟩, f, hf⟩ := h RootSpace hsub (root_countable_network had hmax)
  exact cannot_embed hseed had f hf hN hn

end OMA.X_mo_292129

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292129.main) := by
  exact OMA.X_mo_292129.counterexample
