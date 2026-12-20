import OMAStatements.S_mo_281684
open Cardinal OMA.S_mo_281684
open scoped Cardinal
noncomputable section
namespace OMA_Helpers
universe u
open Order
variable {κ μ : Cardinal.{u}} {I A : Type u}
theorem smallU (hk : κ.IsInaccessible) {f : I → Set A} (hi : #I < κ)
    (h : ∀ i, #(f i) < κ) : #(⋃ i, f i) < κ :=
  (card_iUnion_lt_iff_forall_of_isRegular hk.isRegular hi).mpr h

theorem pigeon (hk : κ.IsInaccessible) (hi : κ ≤ #I) (f : I → A) (ha : #A < κ) :
    ∃ S : Set I, κ ≤ #S ∧ ∀ i j : S, f i = f j := by
  obtain ⟨a,h⟩ := infinite_pigeonhole_card f κ hi hk.aleph0_lt.le
    (by rwa [hk.isRegular.cof_ord])
  exact ⟨_,h,fun i j => (show f i = a from i.property).trans
    (show f j = a from j.property).symm⟩

set_option maxHeartbeats 1000000 in
theorem delta (hk : κ.IsInaccessible) (hi : κ ≤ #I) (f : I → Set A)
    (hm : μ < κ) (hf : ∀ i, #(f i) < μ) :
    ∃ (S : Set I) (R : Set A), κ ≤ #S ∧ (∀ i : S, R ⊆ f i) ∧
      ∀ i j : S, i ≠ j → f i ∩ f j ⊆ R := by
  classical
  by_contra hn
  have step (M : Set A) (hM : #M < κ) : ∃ T : Set I, #T < κ ∧
      ∀ i ∉ T, ∃ a ∈ f i, a ∉ M ∧ ∃ j ∈ T, a ∈ f j := by
    have aux (r : ↥(𝒫 M)) : ∃ S : Set I, #S < κ ∧
        ∀ i ∉ S, r.val ⊆ f i → ∃ a ∈ f i, a ∉ r.val ∧ ∃ j ∈ S, a ∈ f j := by
      let F := {S : Set I | (∀ i ∈ S, r.val ⊆ f i) ∧
        S.Pairwise (fun i j => f i ∩ f j ⊆ r.val)}
      have hub : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ s ∈ F, ∀ t ∈ c, t ⊆ s := by
        intro c hc hch
        refine ⟨⋃₀ c, ⟨?_,?_⟩,fun _ h => Set.subset_sUnion_of_mem h⟩
        · rintro i ⟨s,hs,h⟩
          exact (hc hs).1 _ h
        · rintro i ⟨s,hs,h⟩ j ⟨t,ht,k⟩ n
          obtain ⟨u,hu,hsu,htu⟩ := hch.directedOn s hs t ht
          exact (hc hu).2 (hsu h) (htu k) n
      obtain ⟨S,hS,hmax⟩ := zorn_subset F hub
      refine ⟨S,lt_of_not_ge (fun h => hn ⟨S,r.val,h,fun i => hS.1 _ i.property,
        fun i j n => hS.2 i.property j.property (fun e => n (Subtype.ext e))⟩),?_⟩
      intro i ni ri
      by_contra! h
      have hh : insert i S ∈ F := by
        refine ⟨?_,hS.2.insert fun j hj _ => ?_⟩
        · rintro k (rfl | hk')
          · exact ri
          · exact hS.1 _ hk'
        · exact ⟨fun a ha => Classical.byContradiction fun n => h a ha.1 n j hj ha.2,
            fun a ha => Classical.byContradiction fun n => h a ha.2 n j hj ha.1⟩
      exact ni (hmax hh (Set.subset_insert _ _) (Set.mem_insert _ _))
    choose g hg h using aux
    refine ⟨⋃ r, g r, smallU hk ?_ hg, ?_⟩
    · rw [mk_powerset]
      exact hk.isStrongLimit.isStrongPrelimit hM
    intro i ni
    let r : ↥(𝒫 M) := ⟨f i ∩ M,Set.inter_subset_right⟩
    obtain ⟨a,ha,na,j,hj,haj⟩ := h r i (fun hi' => ni (Set.mem_iUnion.mpr ⟨_,hi'⟩))
      Set.inter_subset_left
    exact ⟨a,ha,fun m => na ⟨ha,m⟩,j,Set.mem_iUnion.mpr ⟨_,hj⟩,haj⟩
  let J := μ.ord.ToType
  have hj : #J = μ := by simp [J]
  let L := {T : Set I // #T < κ}
  let next (g : J → L) : L := by
    let M := ⋃ j, ⋃ i : (g j).val, f i
    have hM : #M < κ := smallU hk (hj.trans_lt hm) fun j =>
      smallU hk (g j).property fun i => (hf _).trans hm
    exact ⟨_, (step M hM).choose_spec.1⟩
  have spec (i : I) (g : J → L) (n : i ∉ (next g).val) :
      ∃ a ∈ f i, a ∉ (⋃ j, ⋃ l : (g j).val, f l) ∧ ∃ l ∈ (next g).val, a ∈ f l :=
    (step _ (smallU hk (hj.trans_lt hm) fun j =>
      smallU hk (g j).property fun l => (hf l).trans hm)).choose_spec.2 i n
  let F (j : J) (g : ∀ k : J, k < j → L) :=
    next (fun k => if h : k < j then g k h else ⟨∅,by simpa using hk.isRegular.pos⟩)
  let t := wellFounded_lt.fix F
  obtain ⟨i,hi'⟩ : ∃ i, i ∉ ⋃ j, (t j).val := by
    by_contra! h
    exact (not_lt.mpr hi) ((mk_univ (α := I)).symm.trans_le
      (mk_le_mk_of_subset (show Set.univ ⊆ ⋃ j, (t j).val from fun i _ => h i)) |>.trans_lt
        (smallU hk (hj.trans_lt hm) fun j => (t j).property))
  have aux (j : J) : ∃ a : f i, (∃ l ∈ (t j).val, a.val ∈ f l) ∧
      ∀ k < j, ∀ l ∈ (t k).val, a.val ∉ f l := by
    have ni : i ∉ (t j).val := fun h => hi' (Set.mem_iUnion.mpr ⟨j,h⟩)
    have eq : t j = F j (fun k _ => t k) := WellFounded.fix_eq _ _ _
    rw [eq] at ni ⊢
    unfold F at ni ⊢
    obtain ⟨a,ha,na,h⟩ := spec i _ ni
    refine ⟨⟨a,ha⟩,h,fun k hk' l hl al => na (Set.mem_iUnion.mpr ⟨k,?_⟩)⟩
    exact Set.mem_iUnion.mpr ⟨⟨l,by simpa [hk'] using hl⟩,al⟩
  choose a ha hb using aux
  have ne (j k : J) (h : j < k) : a j ≠ a k := by
    obtain ⟨l,hl,al⟩ := ha j
    intro e
    rw [e] at al
    exact hb k j h l hl al
  exact (not_lt.mpr (hj.symm.trans_le (mk_le_of_injective (f := a)
    (fun j k e => le_antisymm (le_of_not_gt fun h => ne k j h e.symm)
      (le_of_not_gt fun h => ne j k h e))))) (hf i)

variable {X D : Type u}

structure Sys (D X : Type u) where
  cap : D → Cardinal.{u}
  reg : ∀ d, (cap d).IsRegular
  vals : D → Set X
  dep : D → Set (D × X × X)

def supp (p : D → Set (X × X)) := {d | (p d).Nonempty}

structure Cond (C : Sys D X) where
  g : D → Set (X × X)
  fin : #(supp g) < ℵ₀
  size : ∀ d, #(g d) < C.cap d
  uniq : ∀ {d k a b}, (k,a) ∈ g d → (k,b) ∈ g d → a = b
  good : ∀ {d k a}, (k,a) ∈ g d → a ∈ C.vals d
  closed : ∀ {d}, d ∈ supp g → ∀ t ∈ C.dep d, t.2 ∈ g t.1

variable {C : Sys D X}

instance : Preorder (Cond C) where
  le p q := ∀ d, q.g d ⊆ p.g d
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h k d := (k d).trans (h d)

def Fits (p q : Cond C) := ∀ ⦃d k a b⦄, (k,a) ∈ p.g d → (k,b) ∈ q.g d → a = b

theorem merge {p q : Cond C} (h : Fits p q) : ∃ t, t ≤ p ∧ t ≤ q := by
  refine ⟨⟨fun d => p.g d ∪ q.g d, ?_, ?_, ?_, ?_, ?_⟩,
    fun _ => Set.subset_union_left,fun _ => Set.subset_union_right⟩
  · apply lt_of_le_of_lt _ ((mk_union_le _ _).trans_lt
      (add_lt_of_lt le_rfl p.fin q.fin))
    apply mk_le_mk_of_subset
    rintro d ⟨x,hx|hx⟩
    · exact Or.inl ⟨x,hx⟩
    · exact Or.inr ⟨x,hx⟩
  · exact fun d => (mk_union_le _ _).trans_lt
      (add_lt_of_lt (C.reg d).aleph0_le (p.size d) (q.size d))
  · rintro d k a b (ha|ha) (hb|hb)
    exact p.uniq ha hb
    exact h ha hb
    exact (h hb ha).symm
    exact q.uniq ha hb
  · rintro d k a (ha|ha)
    exact p.good ha
    exact q.good ha
  · rintro d ⟨x,hx|hx⟩ t ht
    exact Or.inl (p.closed ⟨x,hx⟩ t ht)
    exact Or.inr (q.closed ⟨x,hx⟩ t ht)

theorem extend (p : Cond C) (d : D) (A : Set X) (v : X) (hv : v ∈ C.vals d)
    (hs : #A < C.cap d) (ha : ∀ k ∈ A, ∀ b, (k,b) ∉ p.g d)
    (hd : ∀ t ∈ C.dep d, t.2 ∈ p.g t.1) :
    ∃ q ≤ p, ∀ k ∈ A, (k,v) ∈ q.g d := by
  let g := fun e => p.g e ∪ {x | e = d ∧ x.1 ∈ A ∧ x.2 = v}
  refine ⟨⟨g,?_,?_,?_,?_,?_⟩,fun _ => Set.subset_union_left,
    fun k hk => Or.inr ⟨rfl,hk,rfl⟩⟩
  · apply lt_of_le_of_lt _ ((mk_union_le (supp p.g) {d}).trans_lt
      (add_lt_of_lt le_rfl p.fin (by rw [mk_singleton]; exact one_lt_aleph0)))
    apply mk_le_mk_of_subset
    rintro e ⟨x,hx|hx⟩
    exact Or.inl ⟨x,hx⟩
    exact Or.inr hx.1
  · intro e
    apply (mk_union_le _ _).trans_lt
    apply add_lt_of_lt (C.reg e).aleph0_le (p.size e)
    by_cases h : e = d
    · subst e
      exact (mk_le_mk_of_subset (show {x : X × X | d = d ∧ x.1 ∈ A ∧ x.2 = v} ⊆
        A ×ˢ {v} from fun _ hx => hx.2)).trans_lt (by simpa using hs)
    · simpa [h] using (C.reg e).pos
  · rintro e k a b (ha'|⟨rfl,hk,rfl⟩) (hb|⟨he,hk',hb'⟩)
    · exact p.uniq ha' hb
    · subst e
      exact (ha k hk' _ ha').elim
    · exact (ha k hk _ hb).elim
    · exact hb'.symm
  · rintro e k a (ha'|⟨rfl,hk,hv'⟩)
    exact p.good ha'
    exact (show a = v from hv').symm ▸ hv
  · rintro e ⟨x,hx|⟨rfl,_⟩⟩ t ht
    exact Or.inl (p.closed ⟨x,hx⟩ t ht)
    exact Or.inl (hd t ht)

theorem nxt (hk : κ.IsInaccessible) (h : μ < κ) : succ μ < κ :=
  (succ_le_of_lt (cantor μ)).trans_lt (hk.isStrongLimit.isStrongPrelimit h)

set_option maxHeartbeats 1000000 in
theorem thin {θ : Cardinal.{u}} (hk : κ.IsInaccessible) (hc : ∀ d, C.cap d < κ)
    (hv : ∀ d, #(C.vals d) < κ) (hm : μ.IsRegular) (hmk : θ < κ)
    (ht : μ ≤ θ) (hi : κ ≤ #I) (f : I → Cond C)
    (gap : ∀ i d, d ∈ supp (f i).g → μ < C.cap d → θ < C.cap d) :
    ∃ (e : θ.out ↪ I) (r : Cond C), ∀ Y : Set θ.out, μ ≤ #Y → ∀ s ≤ r, ∃ i : Y, Fits s (f (e i)) := by
  classical
  obtain ⟨S,R,hS,hR,hdis⟩ := delta hk hi (fun i => supp (f i).g) hk.aleph0_lt
    (fun i => (f i).fin)
  obtain ⟨z⟩ := mk_ne_zero_iff.mp (hk.isRegular.pos.trans_le hS).ne'
  have hr := (mk_le_mk_of_subset (hR z)).trans_lt (f z).fin
  have hrk := hr.trans hk.aleph0_lt
  let ν := succ (max ℵ₀ (⨆ d : R, C.cap d))
  have hn : ν < κ := nxt hk (max_lt hk.aleph0_lt
    (iSup_lt_of_lt_cof_ord (by rwa [hk.isRegular.cof_ord]) fun d => hc _))
  have hn' : ν.IsRegular := isRegular_succ (le_max_left _ _)
  let dom (i : S) := ⋃ d : R, Prod.fst '' (f i).g d
  have small (i : S) : #(dom i) < ν := by
    apply (card_iUnion_lt_iff_forall_of_isRegular hn' (hr.trans_le hn'.aleph0_le)).mpr
    intro d
    exact mk_image_le.trans_lt (((f i).size d).trans_le ((le_ciSup
      (show BddAbove (Set.range fun d : R => C.cap d) from
        ⟨κ, by rintro _ ⟨d,rfl⟩; exact (hc _).le⟩) d).trans
          ((le_max_right _ _).trans (le_succ _))))
  obtain ⟨T,K,hT,hK,hpair⟩ := delta hk hS dom hn small
  obtain ⟨w⟩ := mk_ne_zero_iff.mp (hk.isRegular.pos.trans_le hT).ne'
  have hkk := (mk_le_mk_of_subset (hK w)).trans_lt ((small _).trans hn)
  let V := ⋃ d : R, C.vals d
  have hvk : #V < κ := smallU hk hrk fun _ => hv _
  let M := R ×ˢ (K ×ˢ V)
  have hM : #(↥(𝒫 M)) < κ := by
    rw [mk_powerset]
    apply hk.isStrongLimit.isStrongPrelimit
    simp only [M,mk_setProd]
    exact mul_lt_of_lt hk.aleph0_lt.le hrk (mul_lt_of_lt hk.aleph0_lt.le hkk hvk)
  let pat (i : T) : ↥(𝒫 M) :=
    ⟨{t | t ∈ M ∧ t.2 ∈ (f i.val.val).g t.1},fun _ h => h.1⟩
  obtain ⟨U,hU,hpat⟩ := pigeon hk hT pat hM
  obtain ⟨b⟩ : Nonempty (θ.out ↪ U) := show #θ.out ≤ #U by rw [mk_out]; exact hmk.le.trans hU
  let e : θ.out ↪ I := b.trans ((Function.Embedding.subtype _).trans
    ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)))
  let p := fun i => f (e i)
  have shared {i j : θ.out} (n : i ≠ j) {d : D}
      (a : d ∈ supp (p i).g) (c : d ∈ supp (p j).g) : d ∈ R :=
    hdis (b i).val.val (b j).val.val
      (fun h => n (b.injective (Subtype.ext (Subtype.ext h)))) ⟨a,c⟩
  have copy {i j : θ.out} {d k v} (hd : d ∈ R) (hk' : k ∈ K)
      (a : (k,v) ∈ (p i).g d) : (k,v) ∈ (p j).g d := by
    have H : (d,k,v) ∈ (pat (b i).val).val :=
      ⟨⟨hd,hk',Set.mem_iUnion.mpr ⟨⟨d,hd⟩,(p i).good a⟩⟩,a⟩
    rw [hpat (b i) (b j)] at H
    exact H.2
  have fit (i j) : Fits (p i) (p j) := by
    intro d k v u a c
    by_cases h : i = j
    · subst j
      exact (p i).uniq a c
    have hd := shared h ⟨_,a⟩ ⟨_,c⟩
    have h' : k ∈ K := hpair (b i).val (b j).val
      (fun l => h (b.injective (Subtype.ext l)))
      ⟨Set.mem_iUnion.mpr ⟨⟨d,hd⟩,⟨_,a,rfl⟩⟩,Set.mem_iUnion.mpr ⟨⟨d,hd⟩,⟨_,c,rfl⟩⟩⟩
    exact (p j).uniq (copy hd h' a) c
  obtain ⟨o⟩ := mk_ne_zero_iff.mp (show #θ.out ≠ 0 by rw [mk_out]; exact (hm.pos.trans_le ht).ne')
  let g (d : D) := if d ∈ R ∧ μ < C.cap d then ⋃ i, (p i).g d else (p o).g d
  have base (d) : (p o).g d ⊆ g d := by
    unfold g
    split
    exact Set.subset_iUnion (fun i => (p i).g d) o
    exact Set.Subset.rfl
  have sub : supp g ⊆ supp (p o).g := by
    intro d hd
    by_cases h : d ∈ R
    exact hR (b o).val.val h
    simpa [supp,g,h] using hd
  have mem {d x} (h : x ∈ g d) : ∃ i, x ∈ (p i).g d := by
    unfold g at h
    split at h
    exact Set.mem_iUnion.mp h
    exact ⟨o,h⟩
  let r : Cond C := ⟨g,(mk_le_mk_of_subset sub).trans_lt (p o).fin, by
    intro d
    unfold g
    split
    next h => exact (card_iUnion_lt_iff_forall_of_isRegular (C.reg d)
      (by rw [mk_out]; exact gap _ _ (hR (b o).val.val h.1) h.2)).mpr fun i => (p i).size _
    exact (p o).size _, by
    intro d k a c ha hc'
    obtain ⟨i,hi'⟩ := mem ha
    obtain ⟨j,hj⟩ := mem hc'
    exact fit i j hi' hj, by
    intro d k a ha
    obtain ⟨i,hi'⟩ := mem ha
    exact (p i).good hi',fun h t ht => base _ ((p o).closed (sub h) t ht)⟩
  refine ⟨e,r,?_⟩
  intro Y hy s hs
  by_contra! h
  have bad (i : Y) : ∃ d k a v, (k,a) ∈ s.g d ∧ (k,v) ∈ (p i).g d ∧ a ≠ v := by
    by_contra! hh
    exact h i (fun d k a v ha hv' => hh d k a v ha hv')
  choose d k a v ha hv' ne using bad
  let D' : Y → supp s.g := fun i => ⟨d i,_,ha i⟩
  obtain ⟨l,hl⟩ := infinite_pigeonhole_card D' μ hy hm.aleph0_le
    (by rw [hm.cof_ord]; exact s.fin.trans_le hm.aleph0_le)
  let L := D' ⁻¹' {l}
  have eq (i : L) : d i = l.val := congrArg Subtype.val (show D' i = l from i.property)
  have inj : Function.Injective (fun i : L => k i) := by
    intro i j ij
    change k i = k j at ij
    by_contra n
    have nd : i.val ≠ j.val := fun e => n (Subtype.ext e)
    have hi' := hv' i
    have hj := hv' j
    rw [← ij,(eq j).trans (eq i).symm] at hj
    have hd := shared (fun he => nd (Subtype.ext he)) ⟨_,hi'⟩ ⟨_,hj⟩
    have hk' : k i ∈ K := hpair (b i).val (b j).val
      (fun e => nd (Subtype.ext (b.injective (Subtype.ext e))))
      ⟨Set.mem_iUnion.mpr ⟨⟨_,hd⟩,⟨_,hi',rfl⟩⟩,Set.mem_iUnion.mpr ⟨⟨_,hd⟩,⟨_,hj,rfl⟩⟩⟩
    exact ne i (s.uniq (ha i) (hs _ (base _ (copy hd hk' hi'))))
  by_cases high : μ < C.cap l
  · have one : L.Subsingleton := by
      intro i hi' j hj
      by_contra e
      have ed := (eq ⟨j,hj⟩).trans (eq ⟨i,hi'⟩).symm
      have hj' := hv' j
      rw [ed] at hj'
      have hd := shared (fun he => e (Subtype.ext he)) ⟨_,hv' i⟩ ⟨_,hj'⟩
      apply False.elim
      apply ne i
      apply s.uniq (ha i)
      apply hs
      change _ ∈ g _
      rw [show g (d i) = _ from if_pos (And.intro hd (show μ < C.cap (d i) by
        rw [show d i = _ from eq ⟨i,hi'⟩]; exact high))]
      exact Set.mem_iUnion.mpr ⟨i,hv' i⟩
    exact (not_lt.mpr hl) (one.cardinalMk_le_one.trans_lt (one_lt_aleph0.trans_le hm.aleph0_le))
  · have sub' : Set.range (fun i : L => k i) ⊆ Prod.fst '' s.g l := by
      rintro _ ⟨i,rfl⟩
      exact ⟨_,by rw [← eq i]; exact ha i,rfl⟩
    have bd := (mk_le_mk_of_subset sub').trans mk_image_le
    have hrge := mk_range_eq_of_injective inj
    simp only [lift_id] at hrge
    rw [hrge] at bd
    exact high ((hl.trans bd).trans_lt (s.size _))

section Completion
variable {P : Type u} [Preorder P]

abbrev RO (P : Type u) [Preorder P] := Heyting.Regular (LowerSet P)

def reg (a : LowerSet P) : RO P := ⟨aᶜᶜ, Heyting.isRegular_compl aᶜ⟩

theorem reg_le {a : LowerSet P} {b : RO P} : reg a ≤ b ↔ a ≤ b.val := by
  change aᶜᶜ ≤ b.val ↔ _
  refine ⟨fun h => le_compl_compl.trans h, fun h => ?_⟩
  exact (compl_le_compl (compl_le_compl h)).trans_eq (Heyting.IsRegular.eq b.property)

instance roSup : SupSet (RO P) := ⟨fun S => reg (sSup (Subtype.val '' S))⟩

theorem lub (S : Set (RO P)) : IsLUB S (sSup S) := by
  constructor
  · intro b hb
    exact show b.val ≤ (sSup (Subtype.val '' S) : LowerSet P)ᶜᶜ from
      (le_sSup (Set.mem_image_of_mem _ hb)).trans le_compl_compl
  · intro b hb
    apply reg_le.mpr
    exact sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)

instance roAlgebra : CompleteBooleanAlgebra (RO P) where
  __ := (inferInstance : BooleanAlgebra (RO P))
  sSup := SupSet.sSup
  sInf S := (sSup (Compl.compl '' S))ᶜ
  isLUB_sSup := lub
  isGLB_sInf S := by
    constructor
    · intro b hb
      exact compl_le_iff_compl_le.mpr ((lub _).1 (Set.mem_image_of_mem _ hb))
    · intro b hb
      apply le_compl_iff_le_compl.mpr
      apply (lub _).2
      rintro _ ⟨a, ha, rfl⟩
      exact compl_le_compl (hb ha)

def basic (p : P) := reg (LowerSet.Iic p)

theorem basic_ne (p : P) : basic p ≠ ⊥ := by
  intro h
  have hh := LowerSet.Iic_le.mp (reg_le.mp h.le)
  exact (show False from hh)

theorem basic_mono : Monotone (basic (P := P)) := by
  intro p q hpq
  apply reg_le.mpr
  exact (show LowerSet.Iic p ≤ LowerSet.Iic q from
    LowerSet.Iic_le.mpr hpq).trans le_compl_compl

theorem basic_dense (a : RO P) (ha : a ≠ ⊥) : ∃ p, basic p ≤ a := by
  by_contra! h
  apply ha
  apply bot_unique
  change a.val ≤ (⊥ : LowerSet P)
  intro x hx
  exact False.elim (h x (reg_le.mpr (LowerSet.Iic_le.mpr hx)))

theorem basic_disjoint {p q : P} (h : ∀ r, r ≤ p → r ≤ q → False) :
    Disjoint (basic p) (basic q) := by
  have hd : Disjoint (LowerSet.Iic p) (LowerSet.Iic q) := by
    apply disjoint_iff_inf_le.mpr
    intro r hr
    exact False.elim (h r hr.1 hr.2)
  apply le_compl_iff_disjoint_right.mp
  apply reg_le.mpr
  change LowerSet.Iic p ≤ (LowerSet.Iic q)ᶜᶜᶜ
  rw [Heyting.IsRegular.eq (Heyting.isRegular_compl _)]
  exact le_compl_iff_disjoint_right.mpr hd

theorem refine_basic {p : P} {a : RO P} (h : ¬ Disjoint (basic p) a) :
    ∃ q ≤ p, basic q ≤ a := by
  obtain ⟨q,hq⟩ := basic_dense _ (mt disjoint_iff.mpr h)
  by_contra! hn
  have hd := basic_disjoint (p := p) (q := q) fun r hr hs =>
    hn r hr ((basic_mono hs).trans (hq.trans inf_le_right))
  exact basic_ne q (disjoint_self.mp (hd.mono_left (hq.trans inf_le_left)))

theorem dense_le {a b : RO P} (h : ∀ p, basic p ≤ a → ∃ q ≤ p, basic q ≤ b) :
    a ≤ b := by
  apply disjoint_compl_right_iff.mp
  rw [disjoint_iff]
  by_contra hn
  obtain ⟨p,hp⟩ := basic_dense _ hn
  obtain ⟨q,hq,hb⟩ := h p (hp.trans inf_le_left)
  exact basic_ne q (disjoint_self.mp (disjoint_compl_right.mono hb
    ((basic_mono hq).trans (hp.trans inf_le_right))))

theorem size_bound (hk : κ.IsInaccessible) (hp : #P ≤ κ) (hc : kappaCC κ (RO P)) :
    #(RO P) ≤ κ := by
  have rep (a : RO P) : ∃ S : Set P, #S < κ ∧ (⨆ i : S, basic i.val) = a := by
    let T := {S : Set P | (∀ p ∈ S, basic p ≤ a) ∧ S.Pairwise fun p q => Disjoint (basic p) (basic q)}
    have hub : ∀ c ⊆ T, IsChain (· ⊆ ·) c → ∃ ub ∈ T, ∀ s ∈ c, s ⊆ ub := by
      intro c hct hch
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · rintro b ⟨s, hs, hb⟩
        exact (hct hs).1 _ hb
      · rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ hxy
        obtain ⟨u, hu, hsu, htu⟩ := hch.directedOn s hs t ht
        exact (hct hu).2 (hsu hx) (htu hy) hxy
    obtain ⟨S,hS,hmax⟩ := zorn_subset T hub
    refine ⟨S,?_,le_antisymm (iSup_le fun i => hS.1 _ i.property) ?_⟩
    · have h := hc (basic '' S) (by rintro ⟨p,hp',he⟩; exact basic_ne p he)
        (by rintro _ ⟨p,h,rfl⟩ _ ⟨q,k,rfl⟩ n; exact hS.2 h k (fun e => n (congrArg _ e)))
      apply lt_of_le_of_lt _ h
      apply mk_le_of_injective (f := fun i : S => (⟨basic i.val,Set.mem_image_of_mem _ i.property⟩ : basic '' S))
      intro i j e
      have eq : basic i.val = basic j.val := congrArg Subtype.val e
      apply Subtype.ext
      by_contra n
      have hd : Disjoint (basic i.val) (basic j.val) := hS.2 i.property j.property n
      rw [eq] at hd
      exact basic_ne _ (disjoint_self.mp hd)
    apply disjoint_compl_right_iff.mp
    rw [disjoint_iff]
    by_contra hn
    obtain ⟨p,hp'⟩ := basic_dense _ hn
    have hh := disjoint_compl_left.mono_left (hp'.trans inf_le_right)
    have he : insert p S ∈ T := by
      refine ⟨?_, hS.2.insert fun x hx _ => ?_⟩
      · rintro x (rfl | hx)
        · exact hp'.trans inf_le_left
        · exact hS.1 x hx
      · have d := hh.mono_right (le_iSup (fun i : S => basic i.val) ⟨x,hx⟩)
        exact ⟨d,d.symm⟩
    have hps : p ∈ S := hmax he (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact basic_ne p (disjoint_self.mp (hh.mono_right (le_iSup (fun i : S => basic i.val) ⟨p,hps⟩)))
  choose g hg he using rep
  obtain ⟨e⟩ : Nonempty (P ↪ κ.out) := show #P ≤ #κ.out by rwa [mk_out]
  have bd := mk_subset_mk_lt_cof (show (#κ.out).IsStrongPrelimit by
    rw [mk_out]; exact hk.isStrongLimit.isStrongPrelimit)
  rw [mk_out,hk.isRegular.cof_ord] at bd
  apply le_trans _ bd.le
  apply mk_le_of_injective (f := fun a => (⟨e '' g a,mk_image_le.trans_lt (hg a)⟩ :
    {S : Set κ.out // #S < κ}))
  intro a b h
  have eq : g a = g b := Set.image_injective.mpr e.injective (congrArg Subtype.val h)
  exact (he a).symm.trans (by rw [eq,he])
end Completion

abbrev B (C : Sys D X) := RO (Cond C)

def bit (C : Sys D X) (t : D × X × X) : B C :=
  ⨆ p : Cond C, ⨆ (_ : t.2 ∈ p.g t.1), basic p

theorem hit {p : Cond C} {t : D × X × X} (h : t.2 ∈ p.g t.1) : basic p ≤ bit C t :=
  le_iSup_of_le p (le_iSup_of_le h le_rfl)

theorem sep {d : D} {k a b : X} (h : a ≠ b) :
    Disjoint (bit C (d,k,a)) (bit C (d,k,b)) := by
  simp only [bit,iSup_disjoint_iff,disjoint_iSup_iff]
  intro q hq p hp
  exact basic_disjoint fun r hr hs => h (r.uniq (hr _ hp) (hs _ hq))

theorem below {b : B C} {r : Cond C}
    (h : ∀ s ≤ r, ∃ t ≤ s, basic t ≤ b) : basic r ≤ b := by
  apply disjoint_compl_right_iff.mp
  by_contra hn
  obtain ⟨s,hs,hle⟩ := refine_basic hn
  obtain ⟨t,ht,ht'⟩ := h s hs
  exact basic_ne t (disjoint_self.mp (disjoint_compl_right.mono ht'
    ((basic_mono ht).trans hle)))

theorem fixed (h : CompleteLatticeHom (B C) (B C))
    (hf : ∀ t, h (bit C t) ≤ bit C t) (b : B C) : h b = b := by
  have aux (a : B C) : h a ≤ a := by
    have H (p : Cond C) : h (basic p) ≤ basic p := by
      apply dense_le
      intro q hq
      have fit : Fits q p := by
        intro d k x y hx hy
        by_contra n
        exact basic_ne q (disjoint_self.mp ((sep n).mono (hit hx)
          (hq.trans ((OrderHomClass.mono h (hit hy)).trans (hf _)))))
      obtain ⟨r,hr,hp⟩ := merge fit
      exact ⟨r,hr,basic_mono hp⟩
    have he : a ≤ ⨆ p : Cond C, ⨆ (_ : basic p ≤ a), basic p :=
      dense_le fun p hp => ⟨p,le_rfl,le_iSup_of_le p (le_iSup_of_le hp le_rfl)⟩
    apply (OrderHomClass.mono h he).trans
    simp only [map_iSup]
    exact iSup_le fun p => iSup_le fun hp => (H p).trans hp
  apply le_antisymm (aux b)
  apply disjoint_compl_right_iff.mp
  rw [← map_compl]
  exact disjoint_compl_right.mono_right (aux _)

theorem collapse (d : D) (hc : C.cap d = ℵ₀) (hd : C.dep d = ∅)
    (n : ℕ ↪ X) (v : I ↪ X) (hv : ∀ i, v i ∈ C.vals d) :
    forcesCountable (B C) I := by
  let f (i : I) (j : ℕ) := bit C (d,n j,v i)
  refine ⟨fun i => disjointed (f i),fun i => (iSup_disjointed _).trans ?_,
    fun i => disjoint_disjointed _,fun j i l ne =>
      (sep (v.injective.ne ne)).mono (disjointed_le _ _) (disjointed_le _ _)⟩
  apply top_unique
  apply dense_le
  intro p _
  have small : #(Prod.fst '' p.g d) < ℵ₀ := mk_image_le.trans_lt (hc ▸ p.size d)
  obtain ⟨j,hj⟩ : ∃ j, n j ∉ Prod.fst '' p.g d := by
    by_contra! h
    have fin := mk_lt_aleph0_iff.mp small
    let g : ℕ → ↥(Prod.fst '' p.g d) := fun j => ⟨_,h j⟩
    have : Finite ℕ := Finite.of_injective g fun _ _ e => n.injective (congrArg Subtype.val e)
    exact Set.infinite_univ (Set.toFinite (Set.univ : Set ℕ))
  obtain ⟨q,hq,hq'⟩ := extend p d {n j} _ (hv i)
    (by rw [hc,mk_singleton]; exact one_lt_aleph0)
    (by rintro k rfl b hb; exact hj ⟨_,hb,rfl⟩) (by simp [hd])
  exact ⟨q,hq,le_iSup_of_le j (hit (hq' _ rfl))⟩

theorem cc (hk : κ.IsInaccessible) (hc : ∀ d, C.cap d < κ)
    (hv : ∀ d, #(C.vals d) < κ) : kappaCC κ (B C) := by
  intro A hA hd
  by_contra! hn
  choose f hf using fun i : A => basic_dense i.val (fun e => hA (e ▸ i.property))
  obtain ⟨e,r,hr⟩ := thin hk hc hv isRegular_aleph0 hk.aleph0_lt le_rfl hn f
    (fun _ _ _ h => h)
  let Y : Set (ℵ₀ : Cardinal.{u}).out := Set.univ
  have hy : ℵ₀ ≤ #Y := by simp [Y]
  obtain ⟨i,hi⟩ := hr Y hy r le_rfl
  obtain ⟨s,hs,hs'⟩ := merge hi
  have hY : ℵ₀ ≤ #(Y \ {i.val} : Set (ℵ₀ : Cardinal.{u}).out) := by
    by_contra! h
    exact (not_lt.mpr hy) ((le_mk_sdiff_add_mk Y {i.val}).trans_lt
      (add_lt_of_lt le_rfl h (by rw [mk_singleton]; exact one_lt_aleph0)))
  obtain ⟨j,hj⟩ := hr _ hY s hs
  obtain ⟨t,ht,ht'⟩ := merge hj
  have dis := hd (e j).property (e i).property
    (fun h => j.property.2 (e.injective (Subtype.ext h)))
  exact basic_ne t (disjoint_self.mp (dis.mono ((basic_mono ht').trans (hf _))
    ((basic_mono (ht.trans hs')).trans (hf _))))

theorem code (hk : κ.IsInaccessible) (hx : #X = κ) (hc : ∀ d, C.cap d < κ)
    (hv : ∀ d, #(C.vals d) < κ) (h : CompleteLatticeHom (B C) (B C))
    (t : D × X × X) (d : D) (hm : μ.IsRegular) (hd : C.cap d = succ μ)
    (hd' : C.dep d = {t}) (only : ∀ j, C.cap j = succ μ → j = d)
    (a b : X) (ha : a ∈ C.vals d) (hb : b ∈ C.vals d) (ne : a ≠ b) :
    h (bit C t) ≤ bit C t := by
  let c := bit C t
  let u := h c ⊓ cᶜ
  apply disjoint_compl_right_iff.mp
  rw [disjoint_iff]
  change u = ⊥
  by_contra hu
  let F (i : X) := bit C (d,i,a)
  have gen {w : B C} (H : ∀ p : Cond C, t.2 ∈ p.g t.1 → ∃ q ≤ p, basic q ≤ w) :
      c ≤ w := iSup_le fun p => iSup_le fun ht => below fun s hs => H s (hs _ ht)
  let S := {i | ¬ Disjoint u (h (F i))}
  have hs : κ ≤ #S := by
    by_contra! hS
    have H : c ≤ ⨆ i : ↥(Sᶜ), F i := by
      apply gen
      intro p hp
      obtain ⟨i,hi⟩ : ∃ i, i ∉ S ∪ (Prod.fst '' p.g d) := by
        by_contra! n
        have hh := (mk_union_le _ _).trans_lt (add_lt_of_lt hk.aleph0_lt.le hS
          (show #(Prod.fst '' p.g d) < κ from mk_image_le.trans_lt ((p.size d).trans (hc _))))
        exact (not_lt.mpr hx.ge) ((mk_univ (α := X)).symm.trans_le
          (mk_le_mk_of_subset (Set.univ_subset_iff.mpr (Set.eq_univ_of_forall n))) |>.trans_lt hh)
      obtain ⟨q,hq,hq'⟩ := extend p d {i} _ ha
        (by rw [mk_singleton]; exact one_lt_aleph0.trans_le (C.reg d).aleph0_le)
        (by rintro k rfl l hl; exact hi (Or.inr ⟨_,hl,rfl⟩))
        (by rw [hd']; rintro j rfl; exact hp)
      exact ⟨q,hq,le_iSup_of_le (⟨i,fun h => hi (Or.inl h)⟩ : ↥(Sᶜ)) (hit (hq' _ rfl))⟩
    have hh := OrderHomClass.mono h H
    rw [map_iSup] at hh
    exact hu (disjoint_self.mp (Disjoint.mono_right (inf_le_left.trans hh)
      (disjoint_iSup_iff.mpr fun i => Classical.byContradiction i.property)))
  choose f hf using fun i : S => basic_dense _ (mt disjoint_iff.mpr i.property)
  have gap (i : S) (j) (hj : j ∈ supp (f i).g) (lt : μ < C.cap j) :
      succ μ < C.cap j := by
    apply lt_of_le_of_ne (succ_le_of_lt lt)
    intro e
    have he := only j e.symm
    subst j
    have hle : basic (f i) ≤ c := hit ((f i).closed hj t (by simp [hd']))
    exact basic_ne _ (disjoint_self.mp (disjoint_compl_right.mono hle
      ((hf i).trans inf_le_left |>.trans inf_le_right)))
  have ht := hc d
  rw [hd] at ht
  obtain ⟨e,r,hr⟩ := thin hk hc hv hm ht (le_succ _) hs f gap
  let J := (succ μ).out
  let x : J ↪ X := e.trans (Function.Embedding.subtype _)
  have H (Y : Set J) (hy : μ ≤ #Y) (w : B C)
      (hw : ∀ i : Y, basic (f (e i)) ≤ w) : basic r ≤ w := by
    apply below
    intro s hsr
    obtain ⟨i,hi⟩ := hr Y hy s hsr
    obtain ⟨q,hq,hq'⟩ := merge hi
    exact ⟨q,hq,(basic_mono hq').trans (hw i)⟩
  have hrc : basic r ≤ h c := H Set.univ (by rw [mk_univ,mk_out]; exact le_succ _) _
    fun i => (hf _).trans (inf_le_left.trans inf_le_left)
  let W (Y : Set J) := ⨅ i : Y, (F (x i))ᶜ
  have spl : c ≤ ⨆ Y : Set J, ⨆ (_ : μ ≤ #Y), W Y := by
    apply gen
    intro p hp
    let L := {i : J | x i ∈ Prod.fst '' p.g d}
    have hl : #L ≤ μ := by
      have hh := p.size d
      rw [hd,lt_succ_iff] at hh
      exact (mk_le_of_injective (f := fun i : L => (⟨x i,i.property⟩ : ↥(Prod.fst '' p.g d)))
        (fun i j he => Subtype.ext (x.injective (congrArg (fun y : ↥(Prod.fst '' p.g d) => y.val) he)))).trans
        (mk_image_le.trans hh)
    have hbig : μ ≤ #(↥(Lᶜ)) := by
      by_contra! hsmall
      have hh := (mk_union_le L Lᶜ).trans ((add_le_add hl hsmall.le).trans_eq
        (add_eq_self hm.aleph0_le))
      rw [Set.union_compl_self,mk_univ,mk_out] at hh
      exact (lt_succ μ).not_ge hh
    obtain ⟨z⟩ : Nonempty (μ.out ↪ ↥(Lᶜ)) := show #μ.out ≤ #(↥(Lᶜ)) by rwa [mk_out]
    let Y := Set.range (fun i => (z i).val)
    have hy : #Y = μ := by
      have he := mk_range_eq_of_injective (f := fun i => (z i).val)
        (fun _ _ h' => z.injective (Subtype.ext h'))
      simpa [Y] using he
    obtain ⟨q,hq,hq'⟩ := extend p d (x '' Y) b hb
      (mk_image_le.trans_lt (by rw [hy,hd]; exact lt_succ _))
      (by rintro k ⟨_,⟨i,rfl⟩,rfl⟩ l hl'; exact (z i).property ⟨_,hl',rfl⟩)
      (by rw [hd']; rintro j rfl; exact hp)
    refine ⟨q,hq,le_iSup_of_le Y (le_iSup_of_le hy.ge (le_iInf fun i => ?_))⟩
    exact le_compl_iff_disjoint_right.mpr ((sep ne.symm).mono_left
      (hit (hq' _ (Set.mem_image_of_mem _ i.property))))
  have rr := hrc.trans (OrderHomClass.mono h spl)
  simp only [map_iSup] at rr
  apply basic_ne r
  apply disjoint_self.mp
  apply Disjoint.mono_right rr
  simp only [disjoint_iSup_iff]
  intro Y hy
  apply Disjoint.mono_left (H Y hy (h (W Y))ᶜ ?_)
  · exact disjoint_compl_left
  intro i
  apply le_compl_iff_disjoint_right.mpr
  apply Disjoint.mono_left ((hf (e i)).trans inf_le_right)
  have he : h (W Y) ≤ h ((F (x i))ᶜ) := OrderHomClass.mono h (iInf_le _ i)
  rw [map_compl] at he
  exact disjoint_compl_right.mono_right he

theorem condSize (hk : κ.IsInaccessible) (hc : ∀ d, C.cap d < κ)
    (ht : #(D × X × X) = κ) : #(Cond C) ≤ κ := by
  let G (p : Cond C) := {t : D × X × X | t.2 ∈ p.g t.1}
  have sm (p : Cond C) : #(G p) < κ := by
    let f (d : supp p.g) := Prod.mk d.val '' p.g d
    have H : G p ⊆ ⋃ d, f d := fun t h =>
      Set.mem_iUnion.mpr ⟨⟨t.1,t.2,h⟩,_,h,rfl⟩
    exact (mk_le_mk_of_subset H).trans_lt (smallU hk (p.fin.trans hk.aleph0_lt)
      fun d => mk_image_le.trans_lt ((p.size _).trans (hc _)))
  have bd := mk_subset_mk_lt_cof (show (#(D × X × X)).IsStrongPrelimit by
    rw [ht]; exact hk.isStrongLimit.isStrongPrelimit)
  rw [ht,hk.isRegular.cof_ord] at bd
  apply le_trans _ bd.le
  apply mk_le_of_injective (f := fun p => (⟨G p,sm p⟩ :
    {S : Set (D × X × X) // #S < κ}))
  intro p q e
  have he : G p = G q := congrArg Subtype.val e
  have hh : p.g = q.g := by
    ext d x
    exact Set.ext_iff.mp he (d,x)
  cases p
  cases q
  congr

open Ordinal in
theorem ranks (hk : κ.IsInaccessible) :
    ∃ r : κ.ord.ToType → Cardinal.{u}, StrictMono r ∧
      ∀ i, (r i).IsRegular ∧ r i < κ := by
  have hi (i : κ.ord.ToType) : #(Set.Iio i) < κ := by
    have h := typein_lt_type LT.lt i
    rw [type_toType,Cardinal.lt_ord,card_typein] at h
    exact h
  let R := {c : Cardinal.{u} // c.IsRegular ∧ c < κ}
  let F (i : κ.ord.ToType) (f : ∀ j : κ.ord.ToType, j < i → R) : R :=
    ⟨succ (max ℵ₀ (⨆ j : Set.Iio i, (f j j.property).val)),
      isRegular_succ (le_max_left _ _), nxt hk (max_lt hk.aleph0_lt
        (iSup_lt_of_lt_cof_ord (by rw [hk.isRegular.cof_ord]; exact hi i)
          fun j => (f j j.property).property.2))⟩
  let g := wellFounded_lt.fix F
  refine ⟨fun i => (g i).val,?_,fun i => (g i).property⟩
  intro i j h
  change (g i).val < (g j).val
  rw [show g j = F j (fun k _ => g k) from WellFounded.fix_eq _ _ _]
  exact lt_succ_of_le ((le_ciSup (f := fun k : Set.Iio j => (g k).val)
    ⟨κ, by rintro _ ⟨k,rfl⟩; exact (g k).property.2.le⟩ ⟨i,h⟩).trans (le_max_right _ _))

open Ordinal in
theorem segments {μ : Cardinal.{u}} (h : μ < κ) :
    ∃ i : κ.ord.ToType, #(Set.Iio i) = μ := by
  obtain ⟨i,hi⟩ := (typein_surj (α := κ.ord.ToType) (· < ·)
    (show μ.ord < typeLT κ.ord.ToType by rw [type_toType]; exact ord_lt_ord.mpr h))
  have hh := congrArg Ordinal.card hi
  rw [card_typein,card_ord] at hh
  exact ⟨i,hh⟩

end OMA_Helpers
open OMA_Helpers Order

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_281684.main := by
  intro κ hk
  classical
  let X := κ.ord.ToType
  let D := X ⊕ X
  have hx : #X = κ := by simp [X]
  have ht : #(D × X × X) = κ := by
    simp only [D,mk_prod,mk_sum,lift_id,hx,add_eq_self hk.aleph0_lt.le,mul_eq_self hk.aleph0_lt.le]
  obtain ⟨E⟩ := Cardinal.eq.mp (ht.trans hx.symm)
  obtain ⟨r,hr,hr'⟩ := ranks hk
  have : Infinite X := aleph0_le_mk_iff.mp (hx.ge.trans' hk.aleph0_lt.le)
  let n := Infinite.natEmbedding X
  let a := n 0
  let b := n 1
  let C : Sys D X := {
    cap := Sum.elim (fun _ => ℵ₀) (fun i => succ (r i))
    reg := by
      rintro (i|i)
      exact isRegular_aleph0
      exact isRegular_succ (hr' i).1.aleph0_le
    vals := Sum.elim (fun i => Set.Iio i) (fun _ => {a,b})
    dep := Sum.elim (fun _ => ∅) (fun i => {E.symm i}) }
  have hc : ∀ d, C.cap d < κ := by
    rintro (i|i)
    exact hk.aleph0_lt
    exact nxt hk (hr' i).2
  have hv : ∀ d, #(C.vals d) < κ := by
    rintro (i|i)
    · have h := Ordinal.typein_lt_type (α := κ.ord.ToType) LT.lt i
      rw [Ordinal.type_toType,Cardinal.lt_ord,Ordinal.card_typein] at h
      exact h
    · exact (mk_lt_aleph0_iff.mpr (show Finite ↥({a,b} : Set X) by infer_instance)).trans hk.aleph0_lt
  have chain := cc hk hc hv
  refine ⟨B C,inferInstance,?_,size_bound hk (condSize hk hc ht) chain,chain,?_,?_⟩
  · let p : Cond C := ⟨fun _ => ∅,by simp [supp,aleph0_pos],fun d => by simpa using (C.reg d).pos,
      by simp,by simp,by simp [supp]⟩
    exact ⟨basic p,⊥,basic_ne p⟩
  · intro μ hμ
    obtain ⟨i,hi⟩ := segments hμ
    obtain ⟨v⟩ := Cardinal.eq.mp ((mk_out μ).trans hi.symm)
    exact collapse (C := C) (Sum.inl i) rfl rfl n
      (v.toEmbedding.trans (Function.Embedding.subtype _)) fun j => (v j).property
  · intro h
    apply fixed h
    intro t
    refine code hk hx hc hv h t (Sum.inr (E t)) (hr' (E t)).1 rfl ?_ ?_ a b
      (by simp [C]) (by simp [C]) (n.injective.ne Nat.zero_ne_one)
    · simp [C]
    · rintro (i|i) he
      · exact ((hr' (E t)).1.aleph0_le.trans_lt (lt_succ _)).ne he
        |>.elim
      · exact congrArg Sum.inr (hr.injective (succ_injective he))
