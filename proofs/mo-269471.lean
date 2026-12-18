import OMAStatements.S_mo_269471

open Set TopologicalSpace
open OMA.S_mo_269471

private abbrev Bits := ℕ → Fin 2
private abbrev Duplicate := Bits × Bool
private abbrev Point := List ℕ × Duplicate

private def agrees (n : ℕ) (x y : Bits) : Prop := ∀ i < n, x i = y i

private def patch (x : Duplicate) (n : ℕ) : Set Duplicate :=
  if x.2 = true then {x} else {y | agrees n x.1 y.1 ∧ y ≠ (x.1, true)}

private lemma patch_upper {x : Duplicate} (hx : x.2 = true) (n : ℕ) :
    patch x n = {x} := by simp [patch, hx]

private lemma patch_lower {x : Duplicate} (hx : x.2 = false) (n : ℕ) :
    patch x n = {y | agrees n x.1 y.1 ∧ y ≠ (x.1, true)} := by simp [patch, hx]

private lemma mem_patch_self (x : Duplicate) (n : ℕ) : x ∈ patch x n := by
  rcases x with ⟨x, b⟩
  cases b <;> simp [patch, agrees]

private lemma patch_anti (x : Duplicate) {m n : ℕ} (h : m ≤ n) :
    patch x n ⊆ patch x m := by
  cases hx : x.2
  · rw [patch_lower hx, patch_lower hx]
    exact fun _ ⟨ha, hb⟩ => ⟨fun i hi => ha i (hi.trans_le h), hb⟩
  · rw [patch_upper hx, patch_upper hx]

private lemma diff_bit {x y : Bits} (h : x ≠ y) : ∃ i, x i ≠ y i := by
  by_contra! h'
  exact h (funext h')

private lemma patch_locally_constant (x y : Duplicate) (n : ℕ) :
    ∃ m, ∀ z ∈ patch y m, (z ∈ patch x n ↔ y ∈ patch x n) := by
  classical
  cases hy : y.2
  swap
  · refine ⟨0, fun z hz => ?_⟩
    have he : z = y := by simpa only [patch_upper hy, mem_singleton_iff] using hz
    rw [he]
  by_cases hxy : y.1 = x.1
  · cases hx : x.2
    · refine ⟨n, fun z hz => ?_⟩
      rw [patch_lower hy] at hz
      rw [patch_lower hx]
      have hy' : y ≠ (x.1, true) := by
        intro h
        have ht := congrArg (fun z : Duplicate => z.2) h
        simp [hy] at ht
      exact iff_of_true ⟨hxy ▸ hz.1, hxy ▸ hz.2⟩
        ⟨fun i _ => congrFun hxy.symm i, hy'⟩
    · refine ⟨n, fun z hz => ?_⟩
      rw [patch_lower hy] at hz
      rw [patch_upper hx, mem_singleton_iff, mem_singleton_iff]
      have he : x = (y.1, true) := Prod.ext hxy.symm hx
      have hy' : y ≠ x := by intro h; rw [h, hx] at hy; contradiction
      exact iff_of_false (he ▸ hz.2) hy'
  · obtain ⟨i, hi⟩ := diff_bit hxy
    refine ⟨max n (i+1), fun z hz => ?_⟩
    rw [patch_lower hy] at hz
    have hzx : z.1 ≠ x.1 := by
      intro he
      exact hi ((hz.1 i ((Nat.lt_succ_self i).trans_le (le_max_right _ _))).trans
        (congrFun he i))
    cases hx : x.2
    · rw [patch_lower hx]
      constructor
      · intro h
        exact ⟨fun j hj => (h.1 j hj).trans (hz.1 j (hj.trans_le (le_max_left _ _))).symm,
          fun he => by
            have ht := congrArg (fun z : Duplicate => z.1) he
            exact hxy ht⟩
      · intro h
        exact ⟨fun j hj => (h.1 j hj).trans (hz.1 j (hj.trans_le (le_max_left _ _))),
          fun he => by
            have ht := congrArg (fun z : Duplicate => z.1) he
            exact hzx ht⟩
    · rw [patch_upper hx, mem_singleton_iff, mem_singleton_iff]
      exact iff_of_false (fun he => hzx (congrArg Prod.fst he))
        (fun he => hxy (congrArg Prod.fst he))

private lemma patch_separate {x y : Duplicate} (h : y ≠ x) :
    ∃ n, Disjoint (patch y n) (patch x n) := by
  classical
  have hex : ∃ n, y ∉ patch x n := by
    cases hx : x.2
    · by_cases he : y.1 = x.1
      · have hy : y.2 = true := by
          cases hy : y.2
          · exact False.elim (h (Prod.ext he (hy.trans hx.symm)))
          · rfl
        refine ⟨0, fun hm => ?_⟩
        rw [patch_lower hx] at hm
        exact hm.2 (Prod.ext he hy)
      · obtain ⟨i, hi⟩ := diff_bit he
        refine ⟨i+1, fun hm => ?_⟩
        rw [patch_lower hx] at hm
        exact hi (hm.1 i (Nat.lt_succ_self i)).symm
    · exact ⟨0, by simpa [patch_upper hx]⟩
  obtain ⟨n, hn⟩ := hex
  obtain ⟨m, hm⟩ := patch_locally_constant x y n
  refine ⟨max m n, Set.disjoint_left.mpr fun z hz hz' => ?_⟩
  exact hn ((hm z (patch_anti y (le_max_left _ _) hz)).mp
    (patch_anti x (le_max_right _ _) hz'))

private lemma patch_finite_cover (d : Duplicate → ℕ) :
    ∃ S : Finset Duplicate, ∀ y : Duplicate, ∃ x ∈ S, y ∈ patch x (d x) := by
  classical
  let cylinder (x : Bits) : Set Bits := {y | agrees (d (x,false)) x y}
  have hopen (x : Bits) : IsOpen (cylinder x) := by
    have he : cylinder x = ⋂ i ∈ Finset.range (d (x,false)), {y : Bits | y i = x i} := by
      ext y
      simp [cylinder, agrees, eq_comm]
    rw [he]
    refine isOpen_biInter_finset fun i _ => ?_
    change IsOpen ((fun y : Bits => y i) ⁻¹' ({x i} : Set (Fin 2)))
    exact (isOpen_discrete _).preimage
      (show Continuous (fun y : Bits => y i) from continuous_apply i)
  have hcover : univ ⊆ ⋃ x, cylinder x := fun x _ => mem_iUnion.mpr ⟨x, fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover cylinder hopen hcover
  refine ⟨S.product Finset.univ, ?_⟩
  rintro ⟨y,b⟩
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hS (mem_univ y))
  by_cases he : (y,b) = (x,true)
  · refine ⟨(x,true), by simp [hx], ?_⟩
    rw [he]
    exact mem_patch_self _ _
  · refine ⟨(x,false), by simp [hx], ?_⟩
    rw [patch_lower rfl]
    exact ⟨hy, he⟩

private def cone (p : Point) (n : ℕ) : Set Point :=
  {q | q = p ∨ ∃ k b, q.1 = p.1 ++ k :: b ∧ n ≤ k ∧
    (∀ i ∈ b, n ≤ i) ∧ q.2 ∈ patch p.2 k}

private lemma mem_cone_self (p : Point) (n : ℕ) : p ∈ cone p n := Or.inl rfl

private lemma cone_anti (p : Point) {m n : ℕ} (h : m ≤ n) : cone p n ⊆ cone p m := by
  rintro q (rfl | ⟨k,b,hq,hk,hb,hp⟩)
  · exact mem_cone_self _ m
  · exact Or.inr ⟨k,b,hq,h.trans hk,fun i hi => h.trans (hb i hi),hp⟩

private instance constructionTopology : TopologicalSpace Point where
  IsOpen s := ∀ p ∈ s, ∃ n, cone p n ⊆ s
  isOpen_univ := fun p _ => ⟨0, subset_univ _⟩
  isOpen_inter s t hs ht := by
    intro p hp
    obtain ⟨n,hn⟩ := hs p hp.1
    obtain ⟨m,hm⟩ := ht p hp.2
    exact ⟨max n m, fun q hq =>
      ⟨hn (cone_anti p (le_max_left _ _) hq), hm (cone_anti p (le_max_right _ _) hq)⟩⟩
  isOpen_sUnion s hs := by
    intro p hp
    obtain ⟨t,ht,hpt⟩ := mem_sUnion.mp hp
    obtain ⟨n,hn⟩ := hs t ht p hpt
    exact ⟨n, hn.trans (subset_sUnion_of_mem ht)⟩

private lemma open_cone (p : Point) (n : ℕ) : IsOpen (cone p n) := by
  change ∀ q ∈ cone p n, ∃ m, cone q m ⊆ cone p n
  rintro q (rfl | ⟨k,b,hq,hk,hb,hqp⟩)
  · exact ⟨n, Subset.rfl⟩
  obtain ⟨m,hm⟩ := patch_locally_constant p.2 q.2 k
  refine ⟨max n m, ?_⟩
  rintro r (rfl | ⟨l,c,hr,hl,hc,hrq⟩)
  · exact Or.inr ⟨k,b,hq,hk,hb,hqp⟩
  · refine Or.inr ⟨k,b ++ l :: c, by simp [hr,hq,List.append_assoc],hk,?_,?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hb i hi
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact (le_max_left _ _).trans hl
        · exact (le_max_left _ _).trans (hc i hi)
    · exact (hm r.2 (patch_anti q.2 ((le_max_right _ _).trans hl) hrq)).mpr hqp

private lemma list_bound (a : List ℕ) : ∃ n, ∀ k ∈ a, k < n := by
  induction a with
  | nil => exact ⟨0, by simp⟩
  | cons i a ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨max (i+1) n, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    · exact (hn k hk).trans_le (le_max_right _ _)

private lemma prefix_before_branch {a b c : List ℕ} {k m : ℕ}
    (h : a <+: b ++ k :: c) (hk : m ≤ k) (hb : ∀ l ∈ a, l < m) :
    a <+: b := by
  by_cases hlen : a.length ≤ b.length
  · exact (List.isPrefix_append_of_length hlen).mp h
  · have hpre : b ++ [k] <+: b ++ k :: c := ⟨c, by simp⟩
    obtain ⟨d,hd⟩ := h
    rw [← hd] at hpre
    have hba : b ++ [k] <+: a := (List.isPrefix_append_of_length (by simp; omega)).mp hpre
    exact False.elim ((not_lt_of_ge hk) (hb k (hba.subset (by simp))))

private lemma closed_cone (p : Point) (n : ℕ) : IsClosed (cone p n) := by
  refine ⟨?_⟩
  change ∀ q ∉ cone p n, ∃ m, cone q m ⊆ (cone p n)ᶜ
  intro q hq
  obtain ⟨N,hN⟩ := list_bound p.1
  by_cases hpref : p.1 <+: q.1
  · obtain ⟨b,hb⟩ := hpref
    cases b with
    | nil =>
      have hsame : q.1 = p.1 := by simpa using hb.symm
      have hdiff : q.2 ≠ p.2 := fun he => hq (Or.inl (Prod.ext hsame he))
      obtain ⟨j,hj⟩ := patch_separate hdiff
      refine ⟨max N j, ?_⟩
      rintro r (rfl | ⟨k,c,hr,hk,_,hrq⟩)
      · exact hq
      · intro hp
        rcases hp with rfl | ⟨l,d,hr',_,_,hrp⟩
        · exact (not_lt_of_ge ((le_max_left _ _).trans hk))
            (hN k (hr.symm ▸ List.mem_append.mpr (Or.inr (by simp))))
        · have heq : k :: c = l :: d := List.append_cancel_left
            (by rw [← hr', ← hsame, ← hr])
          have he : k = l := (List.cons.inj heq).1
          exact Set.disjoint_left.mp hj
            (patch_anti q.2 ((le_max_right _ _).trans hk) hrq)
            (patch_anti p.2 ((le_max_right _ _).trans (he ▸ hk)) hrp)
    | cons i b =>
      have hnode : q.1 = p.1 ++ i :: b := hb.symm
      obtain ⟨j,hj⟩ := patch_locally_constant p.2 q.2 i
      refine ⟨max N j, ?_⟩
      rintro r (rfl | ⟨k,c,hr,hk,_,hrq⟩)
      · exact hq
      · intro hp
        rcases hp with rfl | ⟨l,d,hr',hl,hd,hrp⟩
        · exact (not_lt_of_ge ((le_max_left _ _).trans hk))
            (hN k (hr.symm ▸ List.mem_append.mpr (Or.inr (by simp))))
        · have heq : i :: (b ++ k :: c) = l :: d := List.append_cancel_left (as := p.1)
            (by simpa [List.append_assoc] using (show (p.1 ++ i :: b) ++ k :: c = p.1 ++ l :: d by
              rw [← hnode, ← hr, hr']))
          obtain ⟨rfl,rfl⟩ := List.cons.inj heq
          exact hq (Or.inr ⟨i,b,hnode,hl,fun l hl' => hd l (List.mem_append_left _ hl'),
            (hj r.2 (patch_anti q.2 ((le_max_right _ _).trans hk) hrq)).mp hrp⟩)
  · refine ⟨N, ?_⟩
    rintro r (rfl | ⟨k,b,hr,hk,_,_⟩)
    · exact hq
    · intro hp
      have h : p.1 <+: r.1 := by
        rcases hp with rfl | ⟨l,d,hr',_,_,_⟩
        · exact List.prefix_refl _
        · exact ⟨l :: d, hr'.symm⟩
      rw [hr] at h
      exact hpref (prefix_before_branch h hk hN)

private lemma construction_tychonoff : T35Space Point := by
  have : T1Space Point := ⟨fun p => ⟨by
      change ∀ q ∉ ({p} : Set Point), ∃ n, cone q n ⊆ ({p} : Set Point)ᶜ
      intro q hq
      obtain ⟨n,hn⟩ := list_bound p.1
      refine ⟨n, ?_⟩
      rintro r (rfl | ⟨k,b,hr,hk,_,_⟩)
      · exact hq
      · intro hp
        have he := mem_singleton_iff.mp hp
        subst r
        exact (not_lt_of_ge hk) (hn k (hr.symm ▸ List.mem_append.mpr (Or.inr (by simp))))⟩⟩
  have hclopen : IsTopologicalBasis {s : Set Point | IsClopen s} := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun s hs => (show IsClopen s from hs).2) ?_
    intro p s hp hs
    obtain ⟨n,hn⟩ := hs p hp
    exact ⟨cone p n, ⟨closed_cone p n, open_cone p n⟩, mem_cone_self p n, hn⟩
  exact @T35Space.mk Point constructionTopology inferInstance
    (CompletelyRegularSpace.of_isTopologicalBasis_clopens hclopen)

private lemma construction_developable : HasDevelopment Point := by
  let G (n : ℕ) := range (fun p : Point => cone p n)
  refine ⟨G, ?_, ?_, ?_⟩
  · rintro n U ⟨p,rfl⟩
    exact open_cone p n
  · intro n
    exact eq_univ_of_forall fun p => mem_sUnion.mpr ⟨_, mem_range_self p, mem_cone_self p n⟩
  · intro p U hU hp
    obtain ⟨n,hn⟩ := hU p hp
    obtain ⟨m,hm⟩ := list_bound p.1
    refine ⟨max n m, ?_⟩
    rintro V ⟨q,rfl⟩ (rfl | ⟨k,b,hp',hk,_,_⟩)
    · exact (cone_anti p (le_max_left _ _)).trans hn
    · exact False.elim ((not_lt_of_ge ((le_max_right _ _).trans hk))
        (hm k (hp'.symm ▸ List.mem_append.mpr (Or.inr (by simp)))))

private lemma construction_weaklyLindelof : WeaklyLindelof Point := by
  classical
  intro U ho hu
  have pick (p : Point) : ∃ s ∈ U, ∃ n, cone p n ⊆ s := by
    obtain ⟨s,hs,hp⟩ := mem_sUnion.mp (hu.symm ▸ mem_univ p)
    obtain ⟨n,hn⟩ := ho s hs p hp
    exact ⟨s,hs,n,hn⟩
  choose s hs m hm using pick
  choose S hS using fun (a : List ℕ) (n : ℕ) =>
    patch_finite_cover (fun x => max n (m (a,x)))
  let V : Set (Set Point) :=
    ⋃ (a : List ℕ) (n : ℕ), (fun x => s (a,x)) '' (S a n : Set Duplicate)
  refine ⟨V, ?_, ?_, dense_iff_inter_open.mpr ?_⟩
  · intro w hw
    obtain ⟨a,hw⟩ := mem_iUnion.mp hw
    obtain ⟨n,hw⟩ := mem_iUnion.mp hw
    obtain ⟨x,_,rfl⟩ := hw
    exact hs (a,x)
  · exact countable_iUnion fun a => countable_iUnion fun n =>
      (S a n).finite_toSet.countable.image _
  · rintro W hw ⟨⟨a,y⟩,hy⟩
    obtain ⟨n,hn⟩ := hw (a,y) hy
    obtain ⟨x,hx,hxy⟩ := hS a n y
    let k := max n (m (a,x))
    let p : Point := (a ++ [k],y)
    have hW : p ∈ W := hn (Or.inr ⟨k,[],rfl,le_max_left _ _,by simp,mem_patch_self y k⟩)
    have hp : p ∈ s (a,x) := hm (a,x) (Or.inr ⟨k,[],rfl,le_max_right _ _,by simp,hxy⟩)
    refine ⟨p, hW, mem_sUnion.mpr ⟨s (a,x), ?_, hp⟩⟩
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨n, x, hx, rfl⟩⟩

private def cell (x : Bits) : Set Point := {p | p.2 = (x,true)}

private lemma cell_open (x : Bits) : IsOpen (cell x) := by
  change ∀ p ∈ cell x, ∃ n, cone p n ⊆ cell x
  intro p hp
  refine ⟨0, ?_⟩
  rintro q (rfl | ⟨k,b,hq,hk,hb,hqp⟩)
  · exact hp
  · change p.2 = (x,true) at hp
    rw [hp, patch_upper rfl] at hqp
    exact hqp

private lemma bits_uncountable : ¬ Countable Bits := by
  intro h
  obtain ⟨f,hf⟩ := exists_surjective_nat Bits
  let g (i : ℕ) : Fin 2 := if f i i = 0 then 1 else 0
  obtain ⟨i,hi⟩ := hf g
  have he := congrFun hi i
  change f i i = (if f i i = 0 then 1 else 0) at he
  split at he <;> simp_all

private lemma construction_not_ccc : ¬ CountableChainCondition Point := by
  intro h
  have hcount := h (range cell) ?_ ?_
  · apply bits_uncountable
    have : Countable (range cell) := hcount
    refine Function.Injective.countable
      (f := fun x : Bits => (⟨cell x,mem_range_self x⟩ : range cell)) ?_
    intro x y he
    have hcell : cell x = cell y := congrArg Subtype.val he
    have hx : (([],(x,true)) : Point) ∈ cell x := rfl
    rw [hcell] at hx
    change (x,true) = (y,true) at hx
    exact congrArg Prod.fst hx
  · rintro _ ⟨x,rfl⟩
    exact ⟨cell_open x, ⟨([], (x,true)), rfl⟩⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro p hx hy
    have he : x = y := congrArg Prod.fst (hx.symm.trans hy)
    exact hne (congrArg cell he)

theorem OMA.solution : type_of% @OMA.S_mo_269471.main :=
  ⟨Point, constructionTopology, construction_tychonoff, construction_developable,
    construction_weaklyLindelof, construction_not_ccc⟩
