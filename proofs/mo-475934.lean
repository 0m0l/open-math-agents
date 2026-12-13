import OMAStatements.S_mo_475934

open Set Topology OMA.S_mo_475934

namespace Mo475934

theorem k1_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X] : IsK1Space X := by
  intro A h
  convert (Homeomorph.Set.univ X).isClosedMap _ (h univ isCompact_univ) using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, mem_univ x⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

-- Compact tests in the base control closedness at all points of its one-point compactification.
theorem onePoint_kc {X : Type*} [TopologicalSpace X] (h1 : IsK1Space X) (hc : IsKC X) :
    IsKC (OnePoint X) := by
  intro K hK
  let e : X → OnePoint X := OnePoint.some
  have he : IsOpenEmbedding e := OnePoint.isOpenEmbedding_coe
  have himg (C : Set X) (hC : IsCompact C) : IsClosed (e '' C) :=
    OnePoint.isClosed_image_coe.mpr ⟨hc C hC, hC⟩
  by_cases hi : OnePoint.infty ∈ K
  · have hpre : IsClosed (e ⁻¹' K) := by
      apply h1
      intro C hC
      have hcap : IsCompact (e ⁻¹' (K ∩ e '' C)) := by
        apply he.isEmbedding.isCompact_iff.mpr
        rw [image_preimage_eq_inter_range, inter_assoc, inter_eq_left.mpr (image_subset_range _ _)]
        exact hK.inter_right (himg C hC)
      have hcl := (hc _ hcap).preimage (continuous_subtype_val : Continuous ((↑) : C → X))
      convert hcl using 1
      ext x
      exact ⟨fun hx => ⟨hx, mem_image_of_mem e x.property⟩, fun hx => hx.1⟩
    rw [← isOpen_compl_iff]
    exact (OnePoint.isOpen_def (s := Kᶜ)).mpr ⟨fun h => (h hi).elim, hpre.isOpen_compl⟩
  · have hr : K ⊆ range e := by
      intro x hx
      exact OnePoint.ne_infty_iff_exists.mp (fun h => hi (h ▸ hx))
    have heq : e '' (e ⁻¹' K) = K :=
      image_preimage_eq_inter_range.trans (inter_eq_left.mpr hr)
    have hpre : IsCompact (e ⁻¹' K) := he.isEmbedding.isCompact_iff.mpr (by rw [heq]; exact hK)
    rw [← heq]
    exact himg _ hpre

theorem onePoint_not_k3 {X : Type*} [TopologicalSpace X]
    (hn : ¬ IsCompact (univ : Set X))
    (hsmall : ∀ B : Set X, IsClosed B → T2Space B → LocallyCompactSpace B → IsCompact B)
    (hc : IsKC (OnePoint X)) : ¬ IsK3Space (OnePoint X) := by
  intro h3
  let e : X → OnePoint X := OnePoint.some
  have he : IsOpenEmbedding e := OnePoint.isOpenEmbedding_coe
  have hclosed : IsClosed (range e) := by
    apply h3
    intro K hK hT
    let B : Set X := e ⁻¹' K
    have hB : IsClosed B := (hc K hK).preimage he.continuous
    let f : B → K := fun b => ⟨e b, b.property⟩
    have hf : IsOpenEmbedding f := by
      apply IsOpenEmbedding.of_continuous_injective_isOpenMap
      · exact (he.continuous.comp continuous_subtype_val).subtype_mk _
      · intro a b hab
        exact Subtype.ext (he.isEmbedding.injective (congrArg Subtype.val hab))
      · intro U hU
        obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
        have hEq : f '' (((↑) : B → X) ⁻¹' V) = ((↑) : K → OnePoint X) ⁻¹' (e '' V) := by
          ext x
          constructor
          · rintro ⟨b, hb, rfl⟩
            exact mem_image_of_mem e hb
          · rintro ⟨b, hb, heq⟩
            exact ⟨⟨b, by change e b ∈ K; rw [heq]; exact x.property⟩, hb, Subtype.ext heq⟩
        rw [hEq]
        exact (he.isOpenMap _ hV).preimage continuous_subtype_val
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    letI : T2Space B := hf.isEmbedding.t2Space
    letI : LocallyCompactSpace B := hf.locallyCompactSpace
    have hCompact := hsmall B hB inferInstance inferInstance
    have hEq : ((↑) : K → OnePoint X) ⁻¹' range e = ((↑) : K → OnePoint X) ⁻¹' (e '' B) := by
      ext x
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨b, by change e b ∈ K; rw [hb]; exact x.property, hb⟩
      · rintro ⟨b, _, hb⟩
        exact ⟨b, hb⟩
    rw [hEq]
    exact (hc _ (hCompact.image he.continuous)).preimage continuous_subtype_val
  apply hn
  rw [← image_univ] at hclosed
  exact (OnePoint.isClosed_image_coe.mp hclosed).2

theorem sufficient (X : Type) [TopologicalSpace X]
    (h1 : IsK1Space X) (hc : IsKC X) (hn : ¬ IsCompact (univ : Set X))
    (hs : ∀ B : Set X, IsClosed B → T2Space B → LocallyCompactSpace B → IsCompact B) :
    type_of% @OMA.S_mo_475934.main := by
  have h := onePoint_kc h1 hc
  exact ⟨OnePoint X, inferInstance, k1_of_compact, h, onePoint_not_k3 hn hs h⟩

end Mo475934


namespace Mo475934

def BoundedBelow {L : Type} [LinearOrder L] (d : L) (S : Set L) : Prop :=
  S = ∅ ∨ ∃ a < d, S ⊆ Iic a

-- The two points at each level have neighborhoods specified by excluded lower levels.
structure Layout (L : Type) [LinearOrder L] where
  excludes : L → Bool → Set L → Prop
  empty : ∀ d b, excludes d b ∅
  union : ∀ {d b E F}, excludes d b E → excludes d b F → excludes d b (E ∪ F)
  excludePrefix : ∀ {a d}, a < d → ∀ b, ∃ E, excludes d b E ∧ Iic a ⊆ E
  openBelow : ∀ {d b E a}, excludes d b E → a < d → a ∉ E →
    BoundedBelow a (E ∩ Iio a)
  boundedInter : ∀ {d E F}, excludes d false E → excludes d true F →
    BoundedBelow d (E ∩ F)
  covers : ∀ {d b S}, S ⊆ Iio d →
    (∀ E, excludes d (!b) E → BoundedBelow d (S ∩ E)) →
    ∃ E, excludes d b E ∧ S ⊆ E

variable {L : Type} [LinearOrder L] (D : Layout L)

def prefixSet (d : L) : Set (L × Bool) := {q | q.1 ≤ d}

def basicSet (p : L × Bool) (E : Set L) : Set (L × Bool) :=
  {p} ∪ {q | q.1 < p.1 ∧ q.1 ∉ E}

theorem point_basic (p : L × Bool) (E : Set L) : p ∈ basicSet p E :=
  Or.inl rfl

def Layout.topology : TopologicalSpace (L × Bool) where
  IsOpen U := ∀ p ∈ U, ∃ E, D.excludes p.1 p.2 E ∧ basicSet p E ⊆ U
  isOpen_univ := fun p _ => ⟨∅, D.empty _ _, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV p hp
    obtain ⟨E, hE, hEU⟩ := hU p hp.1
    obtain ⟨F, hF, hFV⟩ := hV p hp.2
    refine ⟨E ∪ F, D.union hE hF, ?_⟩
    rintro q (hq | ⟨hlt, hn⟩)
    · exact ⟨hEU (Or.inl hq), hFV (Or.inl hq)⟩
    · exact ⟨hEU (Or.inr ⟨hlt, fun h => hn (Or.inl h)⟩),
        hFV (Or.inr ⟨hlt, fun h => hn (Or.inr h)⟩)⟩
  isOpen_sUnion := by
    intro U hU p hp
    obtain ⟨V, hV, hpV⟩ := mem_sUnion.mp hp
    obtain ⟨E, hE, hEV⟩ := hU V hV p hpV
    exact ⟨E, hE, hEV.trans (subset_sUnion_of_mem hV)⟩

theorem basic_open (p : L × Bool) {E : Set L} (hE : D.excludes p.1 p.2 E) :
    @IsOpen _ D.topology (basicSet p E) := by
  rintro q (hq | ⟨hlt, hn⟩)
  · have heq : q = p := hq
    subst q
    exact ⟨E, hE, Subset.rfl⟩
  · have hsmall := D.openBelow hE hlt hn
    obtain ⟨F, hF, hcontain⟩ : ∃ F, D.excludes q.1 q.2 F ∧ E ∩ Iio q.1 ⊆ F := by
      rcases hsmall with hzero | ⟨a, ha, hsub⟩
      · exact ⟨∅, D.empty _ _, hzero.le⟩
      · obtain ⟨F, hF, hp⟩ := D.excludePrefix ha q.2
        exact ⟨F, hF, hsub.trans hp⟩
    refine ⟨F, hF, ?_⟩
    rintro r (hr | ⟨hr, hnot⟩)
    · have heq : r = q := hr
      subst r
      exact Or.inr ⟨hlt, hn⟩
    · exact Or.inr ⟨hr.trans hlt, fun h => hnot (hcontain ⟨h, hr⟩)⟩

theorem prefix_open (d : L) : @IsOpen _ D.topology (prefixSet d) := by
  intro p hp
  refine ⟨∅, D.empty _ _, ?_⟩
  rintro q (hq | ⟨hlt, _⟩)
  · have heq : q = p := hq
    exact heq ▸ hp
  · exact hlt.le.trans hp

theorem prefix_closed (d : L) : @IsClosed _ D.topology (prefixSet d) := by
  letI : TopologicalSpace (L × Bool) := D.topology
  rw [← isOpen_compl_iff]
  intro p hp
  have hlt : d < p.1 := lt_of_not_ge hp
  obtain ⟨F, hF, hsub⟩ := D.excludePrefix hlt p.2
  refine ⟨F, hF, ?_⟩
  rintro q (hq | ⟨_, hnot⟩)
  · have heq : q = p := hq
    exact heq ▸ hp
  · exact fun h => hnot (hsub h)

theorem compact_of_bounded_prefix [WellFoundedLT L] (d : L) : @IsCompact _ D.topology (prefixSet d) := by
  letI : TopologicalSpace (L × Bool) := D.topology
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    apply isCompact_of_finite_subcover
    intro ι U ho hsub
    have topmem (b : Bool) : (d, b) ∈ prefixSet d := le_rfl
    choose i hi using fun b => mem_iUnion.mp (hsub (topmem b))
    choose E hE hbasic using fun b => ho (i b) (d, b) (hi b)
    have hcover (q : L × Bool) (hq : q ∈ prefixSet d) (hn : q.1 ∉ E false ∩ E true) :
        q ∈ U (i false) ∨ q ∈ U (i true) := by
      rcases lt_or_eq_of_le hq with hlt | hEq
      · by_cases hf : q.1 ∈ E false
        · exact Or.inr (hbasic true (Or.inr ⟨hlt, fun ht => hn ⟨hf, ht⟩⟩))
        · exact Or.inl (hbasic false (Or.inr ⟨hlt, hf⟩))
      · rcases q with ⟨a, b⟩
        change a = d at hEq
        subst a
        cases b
        · exact Or.inl (hi false)
        · exact Or.inr (hi true)
    classical
    rcases D.boundedInter (hE false) (hE true) with he | ⟨a, had, ha⟩
    · refine ⟨{i false, i true}, ?_⟩
      intro q hq
      have hn : q.1 ∉ E false ∩ E true := by rw [he]; exact notMem_empty _
      rcases hcover q hq hn with hf | ht
      · exact mem_iUnion.mpr ⟨i false, mem_iUnion.mpr ⟨by simp, hf⟩⟩
      · exact mem_iUnion.mpr ⟨i true, mem_iUnion.mpr ⟨by simp, ht⟩⟩
    · have hpa : prefixSet a ⊆ prefixSet d := fun _ h => le_trans h had.le
      obtain ⟨t, ht⟩ := (isCompact_iff_finite_subcover.mp (ih a had)) U ho (hpa.trans hsub)
      refine ⟨insert (i false) (insert (i true) t), ?_⟩
      intro q hq
      by_cases hqa : q ∈ prefixSet a
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hqa)
        obtain ⟨hjt, hjU⟩ := mem_iUnion.mp hj
        exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨by simp [hjt], hjU⟩⟩
      · rcases hcover q hq (fun h => hqa (ha h)) with hf | ht
        · exact mem_iUnion.mpr ⟨i false, mem_iUnion.mpr ⟨by simp, hf⟩⟩
        · exact mem_iUnion.mpr ⟨i true, mem_iUnion.mpr ⟨by simp, ht⟩⟩

theorem layout_kc : @IsKC (L × Bool) D.topology := by
  letI : TopologicalSpace (L × Bool) := D.topology
  intro K hK
  rw [← isOpen_compl_iff]
  intro p hp
  let S : Set L := Prod.fst '' (K ∩ {q | q.1 < p.1})
  have hS : S ⊆ Iio p.1 := by
    rintro a ⟨q, hq, rfl⟩
    exact hq.2
  have hb (E : Set L) (hE : D.excludes p.1 (!p.2) E) : BoundedBelow p.1 (S ∩ E) := by
    let V := basicSet (p.1, !p.2) E
    let H := (K ∩ prefixSet p.1) ∩ Vᶜ
    have hH : IsCompact H :=
      (hK.inter_right (prefix_closed D p.1)).inter_right (basic_open D _ hE).isClosed_compl
    have hlt (q : L × Bool) (hq : q ∈ H) : q.1 < p.1 := by
      apply lt_of_le_of_ne hq.1.2
      intro heq
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, t⟩
      change c = a at heq
      subst c
      cases b <;> cases t
      · exact hp hq.1.1
      · exact hq.2 (point_basic _ _)
      · exact hq.2 (point_basic _ _)
      · exact hp hq.1.1
    have hcov : H ⊆ ⋃ a : Iio p.1, prefixSet a.1 := by
      intro q hq
      exact mem_iUnion.mpr ⟨⟨q.1, hlt q hq⟩, le_rfl⟩
    classical
    obtain ⟨t, ht⟩ := isCompact_iff_finite_subcover.mp hH (fun a : Iio p.1 => prefixSet a.1) (fun a => prefix_open D a.1) hcov
    have htake : S ∩ E ⊆ Prod.fst '' H := by
      rintro a ⟨⟨q, ⟨hKq, hq⟩, rfl⟩, hEq⟩
      refine ⟨q, ⟨⟨hKq, le_of_lt hq⟩, ?_⟩, rfl⟩
      rintro (heq | ⟨_, hn⟩)
      · have heq' : q = (p.1, !p.2) := heq
        have : q.1 = p.1 := by rw [heq']
        exact (ne_of_lt hq) this
      · exact hn hEq
    by_cases hz : t.Nonempty
    · let m := t.max' hz
      refine Or.inr ⟨m.1, m.2, ?_⟩
      intro a ha
      obtain ⟨q, hq, rfl⟩ := htake ha
      obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hq)
      obtain ⟨hjt, hjq⟩ := mem_iUnion.mp hj
      exact le_trans hjq (t.le_max' j hjt)
    · refine Or.inl (eq_empty_iff_forall_notMem.mpr ?_)
      intro a ha
      obtain ⟨q, hq, _⟩ := htake ha
      obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hq)
      obtain ⟨hjt, _⟩ := mem_iUnion.mp hj
      exact hz ⟨j, hjt⟩
  obtain ⟨E, hE, hsub⟩ := D.covers hS hb
  refine ⟨E, hE, ?_⟩
  rintro q (hq | ⟨hlt, hn⟩)
  · have heq : q = p := hq
    exact heq ▸ hp
  · exact fun hq => hn (hsub ⟨q, ⟨hq, hlt⟩, rfl⟩)

end Mo475934

namespace Mo475934

variable {L : Type} [LinearOrder L] (D : Layout L)

def UnboundedLevels (C : Set L) : Prop := ∀ a, ∃ b ∈ C, a < b

def ClosedLevels (C : Set L) : Prop :=
  ∀ d, (∀ a < d, ∃ b ∈ C, a < b ∧ b < d) → (∃ a, a < d) → d ∈ C

def Layout.guesses : Prop :=
  ∀ C : Set L, ClosedLevels C → UnboundedLevels C →
    ∃ d, ∀ E F, D.excludes d false E → D.excludes d true F →
      ∃ a ∈ C, a < d ∧ a ∉ E ∧ a ∉ F

theorem sufficient_layout [Nonempty L] [NoMaxOrder L] [WellFoundedLT L]
    (hg : D.guesses) : type_of% @OMA.S_mo_475934.main := by
  letI : TopologicalSpace (L × Bool) := D.topology
  have hn : ¬ IsCompact (univ : Set (L × Bool)) := by
    intro hk
    have hc : (univ : Set (L × Bool)) ⊆ ⋃ d : L, prefixSet d := by
      intro q _
      exact mem_iUnion.mpr ⟨q.1, le_rfl⟩
    classical
    obtain ⟨t, ht⟩ := isCompact_iff_finite_subcover.mp hk _ (prefix_open D) hc
    let a : L := Classical.choice inferInstance
    let m := (insert a t).max' (by simp)
    obtain ⟨b, hb⟩ := exists_gt m
    obtain ⟨j, hj⟩ := mem_iUnion.mp (ht (mem_univ (b, false)))
    obtain ⟨hjt, hjb⟩ := mem_iUnion.mp hj
    exact (not_le_of_gt hb) (le_trans hjb ((insert a t).le_max' j (by simp [hjt])))
  have hk := layout_kc D
  refine sufficient (L × Bool) ?_ hk hn ?_
  · intro A h
    rw [← isOpen_compl_iff]
    intro p hp
    have hcl := h (prefixSet p.1) (compact_of_bounded_prefix D p.1)
    rcases (isClosed_induced_iff.mp hcl) with ⟨V, hV, hEq⟩
    have hpV : p ∈ Vᶜ := by
      intro hmem
      exact hp (show (⟨p, le_rfl⟩ : prefixSet p.1) ∈ (Subtype.val ⁻¹' A) from hEq ▸ hmem)
    obtain ⟨E, hE, hsub⟩ := hV.isOpen_compl p hpV
    refine ⟨E, hE, ?_⟩
    intro q hq hqa
    have hqp : q ∈ prefixSet p.1 := by
      rcases hq with heq | hlt
      · have heq' : q = p := heq
        exact heq' ▸ le_rfl
      · exact le_of_lt hlt.1
    exact hsub hq (show (⟨q, hqp⟩ : prefixSet p.1) ∈ (Subtype.val ⁻¹' V) from hEq.symm ▸ hqa)
  · intro B hB hT _
    letI : T2Space B := hT
    classical
    by_contra hb
    let C : Set L := Prod.fst '' B
    have hUn : UnboundedLevels C := by
      intro a
      by_contra! h
      exact hb ((compact_of_bounded_prefix D a).of_isClosed_subset hB
        (fun q hq => h q.1 (mem_image_of_mem _ hq)))
    have hopen := hB.isOpen_compl
    have hCl : ClosedLevels C := by
      intro d hd hne
      by_contra hnd
      have hout (b : Bool) : (d, b) ∈ Bᶜ := fun h => hnd (mem_image_of_mem _ h)
      choose E hE hsub using fun b => hopen (d, b) (hout b)
      have hc (a : L) (ha : a ∈ C) (hlt : a < d) : a ∈ E false ∩ E true := by
        obtain ⟨q, hq, rfl⟩ := ha
        exact ⟨by_contra (fun h => hsub false (Or.inr ⟨hlt, h⟩) hq),
          by_contra (fun h => hsub true (Or.inr ⟨hlt, h⟩) hq)⟩
      rcases D.boundedInter (hE false) (hE true) with he | ⟨a, ha, hbound⟩
      · obtain ⟨a, ha⟩ := hne
        obtain ⟨b, hb, _, hbd⟩ := hd a ha
        have h := hc b hb hbd
        rwa [he] at h
      · obtain ⟨b, hb, hab, hbd⟩ := hd a ha
        exact (not_le_of_gt hab) (hbound (hc b hb hbd))
    obtain ⟨d, hd⟩ := hg C hCl hUn
    have hm (b : Bool) : (d, b) ∈ B := by
      by_contra h
      obtain ⟨E, hE, hs⟩ := hopen (d, b) h
      cases b
      · obtain ⟨a, ⟨q, hq, rfl⟩, hlt, hn, _⟩ := hd _ _ hE (D.empty _ _)
        exact hs (Or.inr ⟨hlt, hn⟩) hq
      · obtain ⟨a, ⟨q, hq, rfl⟩, hlt, _, hn⟩ := hd _ _ (D.empty _ _) hE
        exact hs (Or.inr ⟨hlt, hn⟩) hq
    let x : B := ⟨(d, false), hm false⟩
    let y : B := ⟨(d, true), hm true⟩
    have hxy : x ≠ y := by
      intro h
      exact Bool.false_ne_true (congrArg (fun q : B => q.val.2) h)
    obtain ⟨U, V, hU, hV, hx, hy, hdis⟩ := t2_separation hxy
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨E, hE, hEU⟩ := hU' (d, false) hx
    obtain ⟨F, hF, hFV⟩ := hV' (d, true) hy
    obtain ⟨a, ⟨q, hq, rfl⟩, hlt, he, hf⟩ := hd E F hE hF
    have hu : (⟨q, hq⟩ : B) ∈ Subtype.val ⁻¹' U' := hEU (Or.inr ⟨hlt, he⟩)
    have hv : (⟨q, hq⟩ : B) ∈ Subtype.val ⁻¹' V' := hFV (Or.inr ⟨hlt, hf⟩)
    exact Set.disjoint_left.mp hdis hu hv

end Mo475934

namespace Mo475934

variable {L : Type} [LinearOrder L]

structure Ladder (d : L) where
  seq : ℕ → L
  incr : StrictMono seq
  below : ∀ n, seq n < d
  cofinal : ∀ a < d, ∃ n, a ≤ seq n

noncomputable def Ladder.index {d : L} (s : Ladder d) (a : L) : ℕ := by
  classical
  exact if h : ∃ n, a ≤ s.seq n then Nat.find h else 0

theorem Ladder.index_le_iff {d : L} (s : Ladder d) {a : L} (ha : a < d) {n : ℕ} :
    s.index a ≤ n ↔ a ≤ s.seq n := by
  classical
  rw [Ladder.index, dif_pos (s.cofinal a ha)]
  exact ⟨fun h => (Nat.find_spec (s.cofinal a ha)).trans (s.incr.monotone h),
    fun h => Nat.find_min' _ h⟩

theorem Ladder.index_mono {d : L} (s : Ladder d) {a b : L} (hab : a ≤ b) (hb : b < d) :
    s.index a ≤ s.index b :=
  (s.index_le_iff (hab.trans_lt hb)).mpr (hab.trans ((s.index_le_iff hb).mp le_rfl))

theorem Ladder.index_seq {d : L} (s : Ladder d) (n : ℕ) : s.index (s.seq n) = n := by
  apply le_antisymm ((s.index_le_iff (s.below n)).mpr le_rfl)
  exact s.incr.le_iff_le.mp ((s.index_le_iff (s.below n)).mp le_rfl)

def rowOf (n : ℕ) : ℕ := (Nat.pairEquiv.symm n).1

-- One point can exclude finitely many blocks in each row. The other can exclude finitely many rows.
def RowSmall (b : Bool) (W : Set ℕ) : Prop :=
  if b then (rowOf '' W).Finite else ∀ r, (W ∩ rowOf ⁻¹' {r}).Finite

theorem row_small_empty (b : Bool) : RowSmall b ∅ := by cases b <;> simp [RowSmall]

theorem row_small_union {b : Bool} {E F : Set ℕ} (hE : RowSmall b E) (hF : RowSmall b F) :
    RowSmall b (E ∪ F) := by
  cases b
  · intro r
    rw [union_inter_distrib_right]
    exact (hE r).union (hF r)
  · change (rowOf '' (E ∪ F)).Finite
    rw [image_union]
    exact hE.union hF

theorem row_small_inter {E F : Set ℕ} (hE : RowSmall false E) (hF : RowSmall true F) :
    (E ∩ F).Finite := by
  refine (hF.biUnion (fun r _ => hE r)).subset ?_
  intro n hn
  exact mem_iUnion₂.mpr ⟨rowOf n, mem_image_of_mem _ hn.2, hn.1, rfl⟩

theorem row_fiber_infinite (r : ℕ) : (rowOf ⁻¹' {r}).Infinite := by
  apply infinite_of_injective_forall_mem (f := fun m => Nat.pairEquiv (r, m))
  · intro a b hab
    exact congrArg Prod.snd (Nat.pairEquiv.injective hab)
  · intro a
    change (Nat.pairEquiv.symm (Nat.pairEquiv (r, a))).1 = r
    exact congrArg Prod.fst (Nat.pairEquiv.symm_apply_apply _)

theorem row_small_dual {b : Bool} {T : Set ℕ}
    (h : ∀ W, RowSmall (!b) W → (T ∩ W).Finite) : RowSmall b T := by
  classical
  cases b
  · intro r
    apply h
    change (rowOf '' (rowOf ⁻¹' {r})).Finite
    exact (finite_singleton r).subset (image_preimage_subset _ _)
  · change (rowOf '' T).Finite
    let V := rowOf '' T
    have hex (r : V) : ∃ n ∈ T, rowOf n = r.val := r.property
    choose f ht hf using hex
    have hw : RowSmall false (range f) := by
      intro r
      apply Set.Subsingleton.finite
      rintro n ⟨⟨a, rfl⟩, ha⟩ m ⟨⟨b, rfl⟩, hb⟩
      change rowOf (f a) = r at ha
      change rowOf (f b) = r at hb
      exact congrArg f (Subtype.ext ((hf a).symm.trans (ha.trans (hb.symm.trans (hf b)))))
    have hfin := h (range f) hw
    have hsub : V ⊆ rowOf '' (T ∩ range f) := by
      intro r hr
      exact ⟨f ⟨r, hr⟩, ⟨ht _, mem_range_self _⟩, hf _⟩
    exact (hfin.image _).subset hsub

def PrefixBelow (d : L) (E : Set L) : Prop := E = ∅ ∨ ∃ a < d, E = Iic a

def ladderExclude (S : (d : L) → Option (Ladder d)) (d : L) (b : Bool) (E : Set L) : Prop :=
  match S d with
  | none => if b then E = Iio d ∨ PrefixBelow d E else PrefixBelow d E
  | some s => ∃ W, RowSmall b W ∧ E = {a | a < d ∧ s.index a ∈ W}

theorem prefixBelow_union {d : L} {E F : Set L} (he : PrefixBelow d E) (hf : PrefixBelow d F) :
    PrefixBelow d (E ∪ F) := by
  rcases he with rfl | ⟨a, ha, rfl⟩
  · simpa using hf
  rcases hf with rfl | ⟨b, hb, rfl⟩
  · rw [union_empty]; exact Or.inr ⟨a, ha, rfl⟩
  rcases le_total a b with hab | hba
  · exact Or.inr ⟨b, hb, union_eq_right.mpr (Iic_subset_Iic.mpr hab)⟩
  · exact Or.inr ⟨a, ha, union_eq_left.mpr (Iic_subset_Iic.mpr hba)⟩

theorem ladder_index_bounded {d : L} (s : Ladder d) {E : Set L} (h : BoundedBelow d E) :
    (s.index '' E).Finite := by
  rcases h with hz | ⟨a, ha, hsub⟩
  · simp [hz]
  · apply (finite_Iic (s.index a)).subset
    rintro n ⟨x, hx, rfl⟩
    exact s.index_mono (hsub hx) ha

theorem ladder_bounded_of_index {d : L} (s : Ladder d) {E : Set L} (hE : E ⊆ Iio d)
    (h : (s.index '' E).Finite) : BoundedBelow d E := by
  obtain ⟨n, hn⟩ := h.bddAbove
  exact Or.inr ⟨s.seq n, s.below n, fun a ha =>
    (s.index_le_iff (hE ha)).mp (hn (mem_image_of_mem _ ha))⟩

noncomputable def ladderLayout (S : (d : L) → Option (Ladder d)) : Layout L where
  excludes := ladderExclude S
  empty := by
    intro d b
    cases hs : S d with
    | none => cases b <;> simp [ladderExclude, hs, PrefixBelow]
    | some s =>
      simp only [ladderExclude, hs]
      exact ⟨∅, row_small_empty b, by ext a; simp⟩
  union := by
    intro d b E F hE hF
    unfold ladderExclude at *
    split at hE <;> rename_i hs
    · simp only [hs] at hF ⊢
      cases b
      · exact prefixBelow_union hE hF
      · rcases hE with rfl | hE <;> rcases hF with rfl | hF
        · exact Or.inl (union_self _)
        · exact Or.inl (union_eq_left.mpr (by
            rcases hF with rfl | ⟨a, ha, rfl⟩
            · exact empty_subset _
            · exact Iic_subset_Iio.mpr ha))
        · exact Or.inl (union_eq_right.mpr (by
            rcases hE with rfl | ⟨a, ha, rfl⟩
            · exact empty_subset _
            · exact Iic_subset_Iio.mpr ha))
        · exact Or.inr (prefixBelow_union hE hF)
    · simp only [hs] at hF ⊢
      obtain ⟨V, hV, rfl⟩ := hE
      obtain ⟨W, hW, rfl⟩ := hF
      exact ⟨V ∪ W, row_small_union hV hW, by ext a; simp [and_or_left]⟩
  excludePrefix := by
    intro a d ha b
    unfold ladderExclude
    cases hs : S d with
    | none =>
      cases b
      · exact ⟨Iic a, Or.inr ⟨a, ha, rfl⟩, Subset.rfl⟩
      · exact ⟨Iio d, Or.inl rfl, Iic_subset_Iio.mpr ha⟩
    | some s =>
      have hfin : (Iic (s.index a)).Finite := finite_Iic _
      have hsmall : RowSmall b (Iic (s.index a)) := by
        cases b
        · exact fun r => hfin.subset inter_subset_left
        · exact hfin.image _
      exact ⟨_, ⟨_, hsmall, rfl⟩, fun x hx => ⟨lt_of_le_of_lt hx ha, s.index_mono hx ha⟩⟩
  openBelow := by
    intro d b E a hE ha hnot
    unfold ladderExclude at hE
    cases hs : S d with
    | none =>
      simp only [hs] at hE
      have hh : PrefixBelow d E := by
        cases b
        · exact hE
        · exact hE.resolve_left (fun h => hnot (h ▸ ha))
      rcases hh with rfl | ⟨p, hp, rfl⟩
      · exact Or.inl (empty_inter _)
      · exact Or.inr ⟨p, lt_of_not_ge hnot, inter_subset_left⟩
    | some s =>
      simp only [hs] at hE
      obtain ⟨W, hW, rfl⟩ := hE
      have hindex (x : L) (hx : x ∈ {v | v < d ∧ s.index v ∈ W} ∩ Iio a) :
          s.index x < s.index a := by
        refine lt_of_le_of_ne (s.index_mono hx.2.le ha) ?_
        intro h
        exact hnot ⟨ha, h ▸ hx.1.2⟩
      cases hn : s.index a with
      | zero =>
        exact Or.inl (eq_empty_iff_forall_notMem.mpr (fun x hx => (Nat.not_lt_zero _) (hn ▸ hindex x hx)))
      | succ n =>
        have hna : s.seq n < a := by
          apply lt_of_not_ge
          intro h
          have hh := (s.index_le_iff ha).mpr h
          omega
        exact Or.inr ⟨s.seq n, hna, fun x hx =>
          (s.index_le_iff hx.1.1).mp (Nat.le_of_lt_succ (by simpa only [hn] using hindex x hx))⟩
  boundedInter := by
    intro d E F hE hF
    unfold ladderExclude at hE hF
    cases hs : S d with
    | none =>
      simp only [hs] at hE
      rcases (show PrefixBelow d E from hE) with rfl | ⟨a, ha, rfl⟩
      · exact Or.inl (empty_inter _)
      · exact Or.inr ⟨a, ha, inter_subset_left⟩
    | some s =>
      simp only [hs] at hE hF
      obtain ⟨V, hV, rfl⟩ := hE
      obtain ⟨W, hW, rfl⟩ := hF
      apply ladder_bounded_of_index s (fun a ha => ha.1.1)
      refine (row_small_inter hV hW).subset ?_
      rintro n ⟨a, ha, rfl⟩
      exact ⟨ha.1.2, ha.2.2⟩
  covers := by
    intro d b C hC h
    unfold ladderExclude at *
    cases hs : S d with
    | none =>
      simp only [hs] at h ⊢
      cases b
      · have hb : BoundedBelow d C := by
          simpa [inter_eq_left.mpr hC] using h (Iio d) (Or.inl rfl)
        rcases hb with rfl | ⟨a, ha, hsub⟩
        · exact ⟨∅, Or.inl rfl, Subset.rfl⟩
        · exact ⟨Iic a, Or.inr ⟨a, ha, rfl⟩, hsub⟩
      · exact ⟨Iio d, Or.inl rfl, hC⟩
    | some s =>
      simp only [hs] at h ⊢
      have hsmall : RowSmall b (s.index '' C) := by
        apply row_small_dual
        intro W hW
        have hfin := ladder_index_bounded s (h {a | a < d ∧ s.index a ∈ W} ⟨W, hW, rfl⟩)
        apply hfin.subset
        rintro n ⟨⟨a, ha, rfl⟩, hn⟩
        exact ⟨a, ⟨ha, hC ha, hn⟩, rfl⟩
      exact ⟨_, ⟨_, hsmall, rfl⟩, fun a ha => ⟨hC ha, mem_image_of_mem _ ha⟩⟩

end Mo475934

namespace Mo475934

variable {L : Type} [LinearOrder L]

def GuessesClubs (S : (d : L) → Option (Ladder d)) : Prop :=
  ∀ C : Set L, ClosedLevels C → UnboundedLevels C →
    ∃ (d : L) (s : Ladder d), S d = some s ∧ range s.seq ⊆ C

theorem ladder_guesses {S : (d : L) → Option (Ladder d)} (h : GuessesClubs S) :
    (ladderLayout S).guesses := by
  intro C hC hUn
  obtain ⟨d, s, hs, hseq⟩ := h C hC hUn
  refine ⟨d, ?_⟩
  intro E F hE hF
  change ladderExclude S d false E at hE
  change ladderExclude S d true F at hF
  simp only [ladderExclude, hs] at hE hF
  obtain ⟨V, hV, rfl⟩ := hE
  obtain ⟨W, hW, rfl⟩ := hF
  obtain ⟨r, hr⟩ := (Set.infinite_univ.sdiff hW).nonempty
  have hr' : r ∉ rowOf '' W := hr.2
  obtain ⟨n, hn⟩ := ((row_fiber_infinite r).sdiff (hV r)).nonempty
  have hnr : rowOf n = r := hn.1
  have hnV : n ∉ V := fun hv => hn.2 ⟨hv, hn.1⟩
  have hnW : n ∉ W := fun hw => hr' ⟨n, hw, hnr⟩
  refine ⟨s.seq n, hseq (mem_range_self n), s.below n, ?_, ?_⟩
  · intro hn
    exact hnV ((s.index_seq n) ▸ hn.2)
  · intro hn
    exact hnW ((s.index_seq n) ▸ hn.2)

end Mo475934

namespace Mo475934

open Order Cardinal Ordinal

variable {L : Type} [LinearOrder L] [WellFoundedLT L] [Nonempty L] [NoMaxOrder L]

theorem closedLevels_isClub {C : Set L} (hc : ClosedLevels C) (hu : UnboundedLevels C) :
    IsClub C := by
  refine ⟨?_, fun a => ?_⟩
  · intro S hS hn _ d hLub
    by_cases hd : d ∈ S
    · exact hS hd
    · apply hc d
      · intro a ha
        obtain ⟨b, hb, hab⟩ : ∃ b ∈ S, a < b := by
          by_contra! h
          exact (not_le_of_gt ha) (hLub.2 h)
        exact ⟨b, hS hb, hab, lt_of_le_of_ne (hLub.1 hb) (fun h => hd (h ▸ hb))⟩
      · obtain ⟨b, hb⟩ := hn
        exact ⟨b, lt_of_le_of_ne (hLub.1 hb) (fun h => hd (h ▸ hb))⟩
  · obtain ⟨b, hb, hab⟩ := hu a
    exact ⟨b, hb, hab.le⟩

theorem club_unbounded {C : Set L} (hC : IsClub C) : UnboundedLevels C := by
  intro a
  obtain ⟨b, hab⟩ := exists_gt a
  obtain ⟨c, hc, hbc⟩ := hC.isCofinal b
  exact ⟨c, hc, hab.trans_le hbc⟩

theorem mo475934_exists_lub (A : Set L) (hA : BddAbove A) : ∃ x, IsLUB A x := by
  obtain ⟨x, hx, hmin⟩ := wellFounded_lt.has_min (upperBounds A) hA
  exact ⟨x, hx, fun y hy => le_of_not_gt (hmin y hy)⟩

noncomputable def clubLub (A : Set L) (hA : BddAbove A) : L :=
  Classical.choose (mo475934_exists_lub A hA)

theorem isLUB_clubLub (A : Set L) (hA : BddAbove A) : IsLUB A (clubLub A hA) :=
  Classical.choose_spec (mo475934_exists_lub A hA)

noncomputable def clip {d : L} (s : Ladder d) (C : Set L) (n : ℕ) : L :=
  clubLub (C ∩ Iic (s.seq n)) ⟨s.seq n, fun _ h => h.2⟩

theorem clip_lub {d : L} (s : Ladder d) (C : Set L) (n : ℕ) :
    IsLUB (C ∩ Iic (s.seq n)) (clip s C n) :=
  isLUB_clubLub _ _

theorem clip_mono {d : L} (s : Ladder d) {C E : Set L} (h : C ⊆ E) (n : ℕ) :
    clip s C n ≤ clip s E n :=
  (clip_lub s C n).2 (fun _ hx => (clip_lub s E n).1 ⟨h hx.1, hx.2⟩)

theorem clip_mem {d : L} (s : Ladder d) {C : Set L} (hC : IsClub C) {n : ℕ}
    {z : L} (hz : z < clip s C n) : clip s C n ∈ C := by
  refine hC.isLUB_mem inter_subset_left ?_ (clip_lub s C n)
  by_contra h
  exact (not_le_of_gt hz) ((clip_lub s C n).2 (fun x hx => (h ⟨x, hx⟩).elim))

theorem ladder_clip_exists {d : L} (s : Ladder d) {C : Set L} {z : L}
    (hz : z < d) (hC : ∀ a < d, ∃ b ∈ C, a < b ∧ b < d) :
    ∃ t : Ladder d, ∀ k, ∃ n, t.seq k = clip s C n ∧ z < clip s C n := by
  have hc (a : L) (ha : a < d) : ∃ n, a < clip s C n := by
    obtain ⟨b, hb, hab, hbd⟩ := hC a ha
    obtain ⟨n, hn⟩ := s.cofinal b hbd
    exact ⟨n, hab.trans_le ((clip_lub s C n).1 ⟨hb, hn⟩)⟩
  have hlt (n : ℕ) : clip s C n < d :=
    ((clip_lub s C n).2 (fun _ h => h.2)).trans_lt (s.below n)
  choose next hn using hc
  let f : ℕ → ℕ := fun n =>
    Nat.rec (next z hz) (fun k j =>
      next (max (clip s C j) (s.seq k)) (max_lt (hlt j) (s.below k))) n
  let g : ℕ → L := fun n => clip s C (f n)
  have hstep (n : ℕ) : max (g n) (s.seq n) < g (n + 1) :=
    hn _ _
  have hm : StrictMono g := strictMono_nat_of_lt_succ
    (fun n => (le_max_left (g n) (s.seq n)).trans_lt (hstep n))
  refine ⟨⟨g, hm, fun n => hlt (f n), ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨n, hn'⟩ := s.cofinal a ha
    exact ⟨n + 1, hn'.trans ((le_max_right (g n) (s.seq n)).trans (hstep n).le)⟩
  · intro n
    exact ⟨f n, rfl, (hn z hz).trans_le (hm.monotone (Nat.zero_le n))⟩

noncomputable def clippedSystem (C : Set L) (z : L) (d : L) : Option (Ladder d) := by
  classical
  exact if h : Nonempty (Ladder d) ∧ z < d ∧
      (∀ a < d, ∃ b ∈ C, a < b ∧ b < d) then
    some (Classical.choose (ladder_clip_exists (Classical.choice h.1) h.2.1 h.2.2))
    else none

theorem clippedSystem_spec {C : Set L} {z d : L}
    (h : Nonempty (Ladder d) ∧ z < d ∧ (∀ a < d, ∃ b ∈ C, a < b ∧ b < d)) :
    ∃ t : Ladder d, clippedSystem C z d = some t ∧
      ∀ k, ∃ n, t.seq k = clip (Classical.choice h.1) C n ∧
        z < clip (Classical.choice h.1) C n := by
  classical
  rw [clippedSystem, dif_pos h]
  exact ⟨_, rfl, Classical.choose_spec (ladder_clip_exists (Classical.choice h.1) h.2.1 h.2.2)⟩

theorem stabilizes {I : Type} [LinearOrder I] [Nonempty I] [NoMaxOrder I]
    (hI : ∀ f : ℕ → I, BddAbove (range f))
    (f : I → ℕ → L) (hf : ∀ {i j}, i ≤ j → ∀ n, f j n ≤ f i n) :
    ∃ i : I, ∀ j ≥ i, ∀ n, f j n = f i n := by
  have hmin (n : ℕ) : ∃ i : I, ∀ j, f i n ≤ f j n := by
    obtain ⟨a, ⟨i, rfl⟩, ha⟩ := wellFounded_lt.has_min (range (fun i => f i n)) (range_nonempty _)
    exact ⟨i, fun j => le_of_not_gt (ha _ (mem_range_self j))⟩
  choose i hi using hmin
  obtain ⟨j, hj⟩ := hI i
  exact ⟨j, fun k hkj n => le_antisymm (hf hkj n) ((hf (hj (mem_range_self n)) n).trans (hi n k))⟩

-- Clip a ladder along a decreasing family of clubs. Each coordinate eventually stabilizes.
theorem club_guessing_abstract {I : Type} [LinearOrder I] [WellFoundedLT I]
    [Nonempty I] [NoMaxOrder I] (hI : ∀ f : ℕ → I, BddAbove (range f))
    (hL : ∀ f : ℕ → L, BddAbove (range f))
    (hcof : Order.cof L ≠ ℵ₀) (hsize : Cardinal.mk I < Order.cof L) :
    ∃ S : (d : L) → Option (Ladder d), GuessesClubs S := by
  classical
  by_contra h
  let z : L := Classical.choice inferInstance
  have bad (C : Set L) : ∃ E : Set L, IsClub E ∧
      ∀ (d : L) (s : Ladder d), clippedSystem C z d = some s → ¬ range s.seq ⊆ E := by
    have hh : ¬ GuessesClubs (clippedSystem C z) := fun h' => h ⟨_, h'⟩
    unfold GuessesClubs at hh
    push Not at hh
    obtain ⟨E, hcl, hun, he⟩ := hh
    exact ⟨E, closedLevels_isClub hcl hun, fun d s hs hsub => he d s hs hsub⟩
  choose fail hfail havoid using bad
  let Clubs := {C : Set L // IsClub C}
  let step (i : I) (prev : ∀ j < i, Clubs) : Clubs :=
    ⟨⋂ j : Iio i, ((prev j.1 j.2).1 ∩ fail (prev j.1 j.2).1),
      IsClub.iInter (ι := ↥(Iio i)) hcof (by
        have hle : Cardinal.mk ↥(Iio i) ≤ Cardinal.mk I :=
          Cardinal.mk_le_of_injective (f := ((↑) : ↥(Iio i) → I)) Subtype.val_injective
        simpa only [Cardinal.lift_id] using hle.trans_lt hsize)
        (fun j => (prev j.1 j.2).2.inter hcof (hfail _))⟩
  let E : I → Clubs := wellFounded_lt.fix step
  have hE (i : I) : (E i).1 = ⋂ j : Iio i, ((E j.1).1 ∩ fail (E j.1).1) := by
    rw [show E i = step i (fun j _ => E j) from WellFounded.fix_eq _ _ _]
  have hsub {i j : I} (hij : i < j) : (E j).1 ⊆ (E i).1 ∩ fail (E i).1 := by
    rw [hE j]
    intro x hx
    exact mem_iInter.mp hx (⟨i, hij⟩ : Iio j)
  let A := ⋂ i, (E i).1
  have hA : IsClub A := IsClub.iInter hcof (by simpa using hsize) (fun i => (E i).2)
  choose up hUp hgt using club_unbounded hA
  let a : ℕ → L := fun n => Nat.rec (up z) (fun _ x => up x) n
  have ha (n : ℕ) : a n ∈ A := by cases n <;> apply hUp
  have ham : StrictMono a := strictMono_nat_of_lt_succ (fun n => hgt (a n))
  let d := clubLub (range a) (hL a)
  have hd : IsLUB (range a) d := isLUB_clubLub _ _
  have had (n : ℕ) : a n < d :=
    (ham (Nat.lt_succ_self n)).trans_le (hd.1 (show a (n + 1) ∈ range a from ⟨n + 1, rfl⟩))
  have hco (x : L) (hx : x < d) : ∃ n, x < a n := by
    apply Classical.byContradiction
    intro hn
    apply (not_le_of_gt hx) (hd.2 ?_)
    rintro _ ⟨n, rfl⟩
    exact le_of_not_gt (fun h => hn ⟨n, h⟩)
  have hZ : z < d := (hgt z).trans (had 0)
  have hld : Nonempty (Ladder d) :=
    ⟨⟨a, ham, had, fun x hx => let ⟨n, hn⟩ := hco x hx; ⟨n, hn.le⟩⟩⟩
  have hcoE (i : I) (x : L) (hx : x < d) : ∃ y ∈ (E i).1, x < y ∧ y < d := by
    obtain ⟨n, hn⟩ := hco x hx
    exact ⟨a n, mem_iInter.mp (ha n) i, hn, had n⟩
  let s := Classical.choice hld
  obtain ⟨i, hi⟩ := stabilizes hI (fun j n => clip s (E j).1 n) (by
    intro i j hij n
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact clip_mono s (fun a ha => (hsub hlt ha).1) n
    · exact le_rfl)
  obtain ⟨j, hij⟩ := exists_gt i
  obtain ⟨t, ht, hclip⟩ := clippedSystem_spec ⟨hld, hZ, hcoE i⟩
  apply havoid (E i).1 d t ht
  rintro y ⟨k, rfl⟩
  obtain ⟨n, heq, hz⟩ := hclip k
  have he : clip s (E j).1 n = clip s (E i).1 n := hi j hij.le n
  rw [heq, ← he]
  exact (hsub hij (clip_mem s (E j).2 (he.symm ▸ hz))).2

end Mo475934

namespace Mo475934

open Order Cardinal Ordinal

theorem noMax_of_cof_gt_one (L : Type) [LinearOrder L] (h : 1 < Order.cof L) : NoMaxOrder L := by
  constructor
  intro a
  by_contra! hle
  have hc : IsCofinal ({a} : Set L) := fun b => ⟨a, rfl, hle b⟩
  have h' := Order.cof_le hc
  exact (not_le_of_gt h) (by simpa using h')

theorem nat_bdd_of_cof (L : Type) [LinearOrder L] (h : ℵ₀ < Order.cof L) (f : ℕ → L) :
    BddAbove (range f) := by
  by_contra h'
  have hc : IsCofinal (range f) := by
    intro a
    by_contra! ha
    exact h' ⟨a, fun b hb => (ha b hb).le⟩
  exact (not_le_of_gt h) ((Order.cof_le hc).trans (by simpa using (Cardinal.mk_range_le (f := f))))

theorem ordinal_layout : type_of% @OMA.S_mo_475934.main := by
  let I := (Ordinal.omega (1 : Ordinal.{0})).ToType
  let L := (Ordinal.omega (2 : Ordinal.{0})).ToType
  have hreg : (ℵ_ (2 : Ordinal.{0})).IsRegular := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, ← Cardinal.succ_aleph]
    exact Cardinal.isRegular_succ Cardinal.isRegular_aleph_one.aleph0_le
  have hi : Order.cof I = ℵ_ (1 : Ordinal.{0}) :=
    (Ordinal.cof_toType _).trans Cardinal.isRegular_aleph_one.cof_omega_eq
  have hl : Order.cof L = ℵ_ (2 : Ordinal.{0}) :=
    (Ordinal.cof_toType _).trans hreg.cof_omega_eq
  have hI0 : ℵ₀ < Order.cof I := hi.symm ▸ Cardinal.aleph0_lt_aleph_one
  have h12 : (ℵ_ (1 : Ordinal.{0})) < ℵ_ (2 : Ordinal.{0}) :=
    Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have hL0 : ℵ₀ < Order.cof L := hl.symm ▸ Cardinal.aleph0_lt_aleph_one.trans h12
  letI : Nonempty I := ⟨Ordinal.ToType.mk ⟨0, Ordinal.omega_pos _⟩⟩
  letI : Nonempty L := ⟨Ordinal.ToType.mk ⟨0, Ordinal.omega_pos _⟩⟩
  letI : NoMaxOrder I := noMax_of_cof_gt_one I (Cardinal.one_lt_aleph0.trans hI0)
  letI : NoMaxOrder L := noMax_of_cof_gt_one L (Cardinal.one_lt_aleph0.trans hL0)
  have hs : Cardinal.mk I < Order.cof L := by
    rw [hl]
    change Cardinal.mk (Ordinal.omega (1 : Ordinal.{0})).ToType < _
    rw [Cardinal.mk_toType, Ordinal.card_omega]
    exact h12
  obtain ⟨S, hS⟩ := club_guessing_abstract (I := I) (nat_bdd_of_cof I hI0)
    (nat_bdd_of_cof L hL0) (ne_of_gt hL0) hs
  exact sufficient_layout (ladderLayout S) (ladder_guesses hS)

end Mo475934

theorem OMA.solution : type_of% @OMA.S_mo_475934.main := by
  exact Mo475934.ordinal_layout
