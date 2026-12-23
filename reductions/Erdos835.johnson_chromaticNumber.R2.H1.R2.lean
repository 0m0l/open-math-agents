import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2

/-! Choose one colour on the odd graph. Its radius-one balls partition the
vertices. On each ball the remaining colours form a permutation, and the two
labels on every edge between different balls can be read directly from their
centres. The reduction keeps only these local permutations. The reflection
lemma is adapted, with attribution, from the project's merged two-point
reduction Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1. -/

-- Credit: @ordinarybob
namespace OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R2
open Finset

/-- Fix a perfect code D of the odd graph. For each C in D, its free
points label the k other vertices of its closed neighbourhood. Rule out a
nonzero-colour permutation at each centre satisfying the two-point tests. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Even k → ∀ u : Fin (2*k),
  let free (C : Finset (Fin (2*k))) := (insert u C)ᶜ
  let vertex (B : Finset (Fin (2*k))) := B.card+1=k ∧ u∉B
  let linked (C Y : Finset (Fin (2*k))) (a b : Fin (2*k)) :=
    (C=Y ∧ a=b) ∨ (C≠Y ∧ a≠b ∧ free C ∩ free Y={a,b})
  ¬ ∃ (D : Finset (Finset (Fin (2*k)))) (lab : Finset (Fin (2*k)) → Fin (2*k) → Fin (k+1)),
    (∀ C∈D, vertex C) ∧
    (∀ B, vertex B → ∃! C, C∈D ∧ (B=C ∨ Disjoint B C)) ∧
    (∀ C∈D, ∀ a∈free C, ∀ b∈free C, a≠b → ∃! Y, Y∈D ∧ free C ∩ free Y={a,b}) ∧
    (∀ C∈D, ∀ a∈free C, lab C a≠0) ∧
    (∀ C∈D, ∀ i : Fin (k+1), i≠0 → ∃! a, a∈free C ∧ lab C a=i) ∧
    (∀ C∈D, ∀ a∈free C, ∀ Y∈D, ∀ b∈free Y, ∀ Z∈D, ∀ d∈free Z,
      linked C Y a b → linked C Z a d → lab Y b=lab Z d → Y=Z ∧ b=d)

/-- For two intersecting centres, their labelled neighbours are disjoint
exactly when the two different labels exhaust the points outside both centres. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ (u a b : Fin (2*k)) (C Y : Finset (Fin (2*k))),
  let free (B : Finset (Fin (2*k))) := (insert u B)ᶜ
  C.card+1=k ∧ u∉C → Y.card+1=k ∧ u∉Y → (C∩Y).Nonempty → a∈free C → b∈free Y →
  (Disjoint ((free C).erase a) ((free Y).erase b) ↔ a≠b ∧ free C ∩ free Y={a,b})

private theorem free_card {k u} {B : (Finset (Fin (2*k)))} (h : (B.card+1=k ∧ u∉B)) : (((insert u B)ᶜ)).card=k := by
  rw [card_compl,Fintype.card_fin,card_insert_of_notMem h.2]; have := h.1; omega
private lemma mem_free_iff {k u a} {B : (Finset (Fin (2*k)))} : a∈((insert u B)ᶜ) ↔ a≠u ∧ a∉B := by
  simp
private theorem leaf_vertex {k u a} {B : (Finset (Fin (2*k)))} (h : (B.card+1=k ∧ u∉B)) (ha : a∈((insert u B)ᶜ)) :
    (((((insert u B)ᶜ).erase a)).card+1=k ∧ u∉((((insert u B)ᶜ).erase a))) := by
  refine ⟨(card_erase_add_one ha).trans (free_card h),?_⟩
  intro hu; exact (mem_free_iff.mp (mem_of_mem_erase hu)).1 rfl
private lemma leaf_disjoint {k} (u : (Fin (2*k))) (B : (Finset (Fin (2*k)))) (a : (Fin (2*k))) : Disjoint B ((((insert u B)ᶜ).erase a)) :=
  disjoint_left.mpr (fun _ h m => (mem_free_iff.mp (mem_of_mem_erase m)).2 h)
private theorem leaf_ne {k u} {B : (Finset (Fin (2*k)))} {a b : (Fin (2*k))} (ha : a∈((insert u B)ᶜ))
    (hb : b∈((insert u B)ᶜ)) (eq : (((insert u B)ᶜ).erase a)=(((insert u B)ᶜ).erase b)) : a=b := by
  by_contra hn
  have m : a∈(((insert u B)ᶜ).erase b) := mem_erase.mpr ⟨hn,ha⟩
  rw [←eq] at m
  exact notMem_erase _ _ m

theorem exact_crossing : H2 := by
  intro k hk u a b C Y
  dsimp only
  intro c y shared ha hb
  let R := ((insert u C)ᶜ) ∩ ((insert u Y)ᶜ)
  have unionEq : R=(insert u (C∪Y))ᶜ := by
    ext q; simp [R]; tauto
  have un : u∉C∪Y := fun h => (mem_union.mp h).elim c.2 y.2
  have bound : 2≤R.card := by
    rw [unionEq,card_compl,Fintype.card_fin,card_insert_of_notMem un]
    have h := card_union_add_card_inter C Y
    have m := card_pos.mpr shared
    have ca := c.1; have ya := y.1; omega
  constructor
  · intro dis
    have sub : R⊆{a,b} := by
      intro q h
      have both := mem_inter.mp h
      by_contra no
      have n : q≠a ∧ q≠b := by simpa using no
      exact (disjoint_left.mp dis) (mem_erase.mpr ⟨n.1,both.1⟩) (mem_erase.mpr ⟨n.2,both.2⟩)
    have diff : a≠b := by
      rintro rfl; have hc := card_le_card sub; simp at hc; omega
    have two : ({a,b} : Finset (Fin (2*k))).card=2 := by simp [diff]
    have le : ({a,b} : Finset (Fin (2*k))).card≤R.card := by rw [two]; exact bound
    exact ⟨diff,eq_of_subset_of_card_le sub le⟩
  · rintro ⟨diff,eq⟩
    apply disjoint_left.mpr
    intro q hm hn
    have mem := mem_inter.mpr ⟨mem_of_mem_erase hm,mem_of_mem_erase hn⟩
    rw [eq] at mem
    have either : q=a ∨ q=b := by simpa using mem
    exact either.elim (mem_erase.mp hm).1 (mem_erase.mp hn).1
private theorem intersection_compl {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) : (A ∩ B).card + (A ∩ Bᶜ).card = A.card := by
  have he : A ∩ Bᶜ = A \ B := by
    ext x
    simp
  rw [he, add_comm]
  exact card_sdiff_add_card_inter _ _

private theorem complement_pair {k : ℕ} {S T : Finset (Fin (2*k))}
    (hS : S.card = k) (hT : T.card = k) :
    (Sᶜ ∩ Tᶜ).card = (S ∩ T).card := by
  rw [← compl_union, card_compl, Fintype.card_fin]
  have hh := card_union_add_card_inter S T
  omega

private theorem trace_le_succ {α : Type*} [DecidableEq α] (A S T : Finset α) :
    (A ∩ S).card ≤ (A ∩ T).card + (S \ T).card := by
  have hdiff : (A ∩ S) \ (A ∩ T) ⊆ S \ T := by
    intro z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hsub : (A ∩ S) ∩ (A ∩ T) ⊆ A ∩ T := inter_subset_right
  have hsum := card_sdiff_add_card_inter (A ∩ S) (A ∩ T)
  have := card_le_card hdiff
  have := card_le_card hsub
  omega

/-- Extend a coloring of the closed half by reflecting the other half. -/
theorem extend_half {k : ℕ} (hk : Even k) (A : Finset (Fin (2*k))) (hA : A.card = k)
    (F : Fin (k+1) → Finset (Finset (Fin (2*k))))
    (hpart : ∀ B : Finset (Fin (2*k)), B.card = k → k ≤ 2*(A ∩ B).card → ∃! i, B ∈ F i)
    (hproper : ∀ i B C, B ∈ F i → C ∈ F i → (B ∩ C).card + 1 ≠ k)
    (heq : ∀ i B, B ∈ F i → 2*(A ∩ B).card = k → Bᶜ ∈ F i) :
    ∃ c : Finset (Fin (2*k)) → Fin (k+1),
      (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → c S ≠ c T) ∧
      (∀ S, S.card = k → c Sᶜ = c S) := by
  classical
  let fold (S : Finset (Fin (2*k))) := if k ≤ 2*(A ∩ S).card then S else Sᶜ
  have hcardcompl (S : Finset (Fin (2*k))) (hS : S.card = k) : Sᶜ.card = k := by
    rw [card_compl, Fintype.card_fin, hS]
    omega
  have hfold (S : Finset (Fin (2*k))) (hS : S.card = k) :
      (fold S).card = k ∧ k ≤ 2*(A ∩ fold S).card := by
    by_cases hs : k ≤ 2*(A ∩ S).card
    · simp [fold, hs, hS]
    · simp only [fold, if_neg hs]
      have := intersection_compl A S
      exact ⟨hcardcompl S hS, by omega⟩
  let c (S : Finset (Fin (2*k))) : Fin (k+1) :=
    if h : S.card = k then (hpart (fold S) (hfold S h).1 (hfold S h).2).exists.choose else 0
  have hc (S : Finset (Fin (2*k))) (hS : S.card = k) : fold S ∈ F (c S) := by
    simp only [c, dif_pos hS]
    exact (hpart _ (hfold S hS).1 (hfold S hS).2).exists.choose_spec
  have same (S T : Finset (Fin (2*k))) (hS : S.card = k) (hT : T.card = k)
      (h : fold S = fold T) : c S = c T := by
    obtain ⟨i, _, hu⟩ := hpart _ (hfold S hS).1 (hfold S hS).2
    exact (hu _ (hc S hS)).trans (hu _ (h ▸ hc T hT)).symm
  have hboundary (S : Finset (Fin (2*k))) (hS : S.card = k)
      (hs : k ≤ 2*(A ∩ S).card) : S ∈ F (c S) := by
    simpa only [fold, if_pos hs] using hc S hS
  have hopposite (S : Finset (Fin (2*k))) (hS : S.card = k) : c Sᶜ = c S := by
    have hSc := hcardcompl S hS
    have hsum := intersection_compl A S
    obtain hlt | he | hgt := lt_trichotomy (2*(A ∩ S).card) k
    · apply same _ _ hSc hS
      simp only [fold, if_pos (show k ≤ 2*(A ∩ Sᶜ).card by omega), if_neg (not_le.mpr hlt)]
    · have hsc : k ≤ 2*(A ∩ Sᶜ).card := by omega
      obtain ⟨i, _, hu⟩ := hpart Sᶜ hSc hsc
      exact (hu _ (hboundary _ hSc hsc)).trans
        (hu _ (heq _ _ (hboundary S hS he.ge) he)).symm
    · apply same _ _ hSc hS
      simp only [fold, if_neg (show ¬ k ≤ 2*(A ∩ Sᶜ).card by omega),
        if_pos hgt.le, compl_compl]
  have cross (S T : Finset (Fin (2*k))) (hS : S.card = k) (hT : T.card = k)
      (hadj : (S ∩ T).card + 1 = k) (hs : k ≤ 2*(A ∩ S).card)
      (ht : ¬ k ≤ 2*(A ∩ T).card) : c S ≠ c T := by
    have hdist : (S \ T).card = 1 := by
      have := card_sdiff_add_card_inter S T
      omega
    have htrace := trace_le_succ A S T
    obtain ⟨r, hr⟩ := hk
    have hes : 2*(A ∩ S).card = k := by omega
    have hts := intersection_compl A T
    have ht' : k ≤ 2*(A ∩ Tᶜ).card := by omega
    intro hcol
    have hp := hproper (c S) Sᶜ Tᶜ (heq _ _ (hboundary S hS hs) hes)
      (by rw [hcol, ← hopposite T hT]; exact hboundary _ (hcardcompl T hT) ht')
    exact hp (by rwa [complement_pair hS hT])
  refine ⟨c, ?_, hopposite⟩
  intro S T hS hT hadj
  by_cases hs : k ≤ 2*(A ∩ S).card <;> by_cases ht : k ≤ 2*(A ∩ T).card
  · intro h
    exact hproper _ _ _ (hboundary S hS hs) (h ▸ hboundary T hT ht) hadj
  · exact cross S T hS hT hadj hs ht
  · exact (cross T S hT hS (by simpa only [inter_comm] using hadj) ht hs).symm
  · intro h
    have hs' : fold S = Sᶜ := if_neg hs
    have ht' : fold T = Tᶜ := if_neg ht
    have hp := hproper _ _ _ (hc S hS) (h ▸ hc T hT)
    apply hp
    rw [hs', ht', complement_pair hS hT, hadj]



private theorem incident_valid {k u} {B : (Finset (Fin (2*k)))} (h : (B.card+1=k ∧ u∉B)) {x}
    (hx : x∈insert u (((insert u B)ᶜ))) :
    (((if x=u then B else (((insert u B)ᶜ).erase x))).card+1=k ∧ u∉((if x=u then B else (((insert u B)ᶜ).erase x)))) ∧ (B=((if x=u then B else (((insert u B)ᶜ).erase x))) ∨ Disjoint B ((if x=u then B else (((insert u B)ᶜ).erase x)))) := by
  by_cases e : x=u
  · simp [e,h]
  have xf := (mem_insert.mp hx).resolve_left e
  rw [if_neg e]
  exact ⟨leaf_vertex h xf,.inr (leaf_disjoint _ _ _)⟩

private theorem all_incident {k u} {B C : (Finset (Fin (2*k)))} (hb : (B.card+1=k ∧ u∉B))
    (hc : (C.card+1=k ∧ u∉C)) (close : (B=C ∨ Disjoint B C)) :
    ∃ x∈insert u (((insert u B)ᶜ)), (if x=u then B else (((insert u B)ᶜ).erase x))=C := by
  rcases close with rfl|close
  · exact ⟨u,mem_insert_self _ _,by simp⟩
  have sub : C⊆((insert u B)ᶜ) := by
    intro x xc
    exact mem_free_iff.mpr ⟨fun e => hc.2 (e ▸ xc),fun xb => disjoint_left.mp close xb xc⟩
  have lt : C.card<(((insert u B)ᶜ)).card := by rw [free_card hb]; have := hc.1; omega
  obtain ⟨x,xf,nc⟩ : ∃ x∈((insert u B)ᶜ), x∉C := by
    by_contra! all
    have h := card_le_card (show ((insert u B)ᶜ)⊆C from all); omega
  have xu := (mem_free_iff.mp xf).1
  refine ⟨x,mem_insert_of_mem xf,?_⟩
  rw [if_neg xu]
  symm
  apply eq_of_subset_of_card_le
  · intro y yc; exact mem_erase.mpr ⟨fun e => nc (e ▸ yc),sub yc⟩
  · change ((((insert u B)ᶜ)).erase x).card≤C.card
    rw [card_erase_of_mem xf,free_card hb]; have := hc.1; omega

private theorem top_adj {k} {W : (Finset (Fin (2*k)))} (h : W.card=k+1)
    {x y : (Fin (2*k))} (hx : x∈W) (hy : y∈W) (diff : x≠y) :
    ((W.erase x) ∩ (W.erase y)).card+1=k := by
  have eq : W.erase x ∩ W.erase y=(W.erase x).erase y := by ext z; simp; tauto
  rw [eq,card_erase_of_mem (mem_erase.mpr ⟨diff.symm,hy⟩),card_erase_of_mem hx,h]
  have sub : ({x,y} : Finset ((Fin (2*k))))⊆W := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have := card_le_card sub
  have ge : 2≤W.card := by simpa [diff] using this
  omega

/-- The colouring on the odd graph has a bijective list of colours in
every closed neighbourhood. The element u indexes the centre itself. -/
private theorem local_colors {k} (u : (Fin (2*k))) (C : (Finset (Fin (2*k))) → Fin (k+1))
    (proper : ∀ S T, S.card=k → T.card=k → (S∩T).card+1=k → C S≠C T)
    (antipodal : ∀ S, S.card=k → C Sᶜ=C S) :
    ∀ B, (B.card+1=k ∧ u∉B) → ∀ i : Fin (k+1), ∃! x,
      x∈insert u (((insert u B)ᶜ)) ∧ C (insert u ((if x=u then B else (((insert u B)ᶜ).erase x))))=i := by
  intro B hv i
  let W := insert u (((insert u B)ᶜ))
  have nu : u∉((insert u B)ᶜ) := fun h => (mem_free_iff.mp h).1 rfl
  have hw : W.card=k+1 := (card_insert_of_notMem nu).trans (by rw [free_card hv])
  have hco (x : (Fin (2*k))) (hx : x∈W) : C (insert u ((if x=u then B else (((insert u B)ᶜ).erase x))))=C (W.erase x) := by
    by_cases e : x=u
    · subst x
      rw [show (if u=u then B else (((insert u B)ᶜ).erase u))=B from if_pos rfl,show W.erase u=((insert u B)ᶜ) from erase_insert nu]
      exact (antipodal _ (by rw [card_insert_of_notMem hv.2]; exact hv.1)).symm
    · have hm := (mem_insert.mp hx).resolve_left e
      have xe := (mem_free_iff.mp hm).1
      have ee : insert u ((((insert u B)ᶜ).erase x))=W.erase x := by ext z; simp [W]; grind
      rw [if_neg xe,ee]
  let f (x : W) := C (W.erase x.val)
  have inj : Function.Injective f := by
    intro x y e
    by_contra hn
    have nz : x.val≠y.val := fun eq => hn (Subtype.ext eq)
    have sz (z : W) : (W.erase z.val).card=k := by rw [card_erase_of_mem z.property,hw]; omega
    exact (proper _ _ (sz x) (sz y) (top_adj hw x.property y.property nz)) e
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [hw]⟩
  obtain ⟨x,eq⟩ := bij.2 i
  refine ⟨x.val,⟨x.property,(hco _ x.property).trans eq⟩,?_⟩
  intro y h
  exact congrArg Subtype.val (inj (show f ⟨y,h.1⟩=f x from (hco _ h.1).symm.trans (h.2.trans eq.symm)))

private lemma near_comm {k} {B C : (Finset (Fin (2*k)))} (h : (B=C ∨ Disjoint B C)) : (C=B ∨ Disjoint C B) :=
  h.elim (fun e => .inl e.symm) (fun d => .inr d.symm)

private theorem rainbow {k} (u : (Fin (2*k))) (col : (Finset (Fin (2*k))) → Fin (k+1))
    (localC : ∀ B, (B.card+1=k ∧ u∉B) → ∀ i : Fin (k+1),
      ∃! x, x∈insert u (((insert u B)ᶜ)) ∧ col ((if x=u then B else (((insert u B)ᶜ).erase x)))=i)
    (B : (Finset (Fin (2*k)))) (vb : (B.card+1=k ∧ u∉B)) (i : Fin (k+1)) :
    ∃! Y, (Y.card+1=k ∧ u∉Y) ∧ (B=Y ∨ Disjoint B Y) ∧ col Y=i := by
  obtain ⟨x,⟨hx,ci⟩,unique⟩ := localC B vb i
  have valid := incident_valid vb hx
  refine ⟨(if x=u then B else (((insert u B)ᶜ).erase x)),⟨valid.1,valid.2,ci⟩,?_⟩
  rintro Y ⟨vy,n,cy⟩
  obtain ⟨z,hz,eq⟩ := all_incident vb vy n
  have same := unique z ⟨hz,eq.symm ▸ cy⟩
  rw [←eq,same]

/-- The same colour used to mark the centres supplies exactly one extension
of each codimension-one subset on the ground set with u removed. -/
private lemma star_colors {k} (u : (Fin (2*k))) (C : (Finset (Fin (2*k))) → Fin (k+1))
    (proper : ∀ S T, S.card=k → T.card=k → (S∩T).card+1=k → C S≠C T)
    {T : (Finset (Fin (2*k)))} (sz : T.card+2=k) (nu : u∉T) (i : Fin (k+1)) :
    ∃! Y, (Y.card+1=k ∧ u∉Y) ∧ T⊆Y ∧ C (insert u Y)=i := by
  let Q := insert u T; let R := Qᶜ
  have qsz : Q.card+1=k := by change (insert u T).card+1=k; rw [card_insert_of_notMem nu]; omega
  have rs : R.card=k+1 := by change Qᶜ.card=k+1; rw [card_compl,Fintype.card_fin]; omega
  let f (x : R) := C (insert x.val Q)
  have inj : Function.Injective f := by
    intro x y e; by_contra ne
    have diff : x.val≠y.val := fun h => ne (Subtype.ext h)
    have xn := mem_compl.mp x.property; have yn := mem_compl.mp y.property
    have meet : insert x.val Q ∩ insert y.val Q=Q := by ext j; simp; grind
    exact (proper _ _ (by rw [card_insert_of_notMem xn]; exact qsz)
      (by rw [card_insert_of_notMem yn]; exact qsz) (by rw [meet]; exact qsz)) e
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [rs]⟩
  obtain ⟨x,xe⟩ := bij.2 i
  have xp : x.val≠u ∧ x.val∉T := by simpa [R,Q] using x.property
  refine ⟨insert x.val T,⟨⟨by rw [card_insert_of_notMem xp.2]; omega,
    by simp [xp.1.symm,nu]⟩,subset_insert _ _,?_⟩,?_⟩
  · simpa only [f,Q,insert_comm] using xe
  · rintro Y ⟨vY,tY,ci⟩
    have lt : T.card<Y.card := by have := vY.1; omega
    obtain ⟨y,ym,yt⟩ : ∃ y∈Y, y∉T := by
      by_contra! h; have := card_le_card (show Y⊆T from h); omega
    have yu : y≠u := fun e => vY.2 (e ▸ ym)
    have yr : y∈R := by simp [R,Q,yu,yt]
    have eq : insert y T=Y := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ym,tY⟩)
      (by rw [card_insert_of_notMem yt]; have := vY.1; omega)
    have iy : f ⟨y,yr⟩=i := by simpa only [f,Q,insert_comm,eq] using ci
    have ident : y=x.val := congrArg Subtype.val (inj (iy.trans xe.symm))
    rw [←eq,ident]

/-- Two distinct free points determine one neighbouring centre. Its leaves
with these two labels are connected to the original leaves in the opposite order. -/
private theorem pair_center {k} (hk : 3≤k) (u : (Fin (2*k))) (D : Finset ((Finset (Fin (2*k)))))
    (central : ∀ C∈D, (C.card+1=k ∧ u∉C))
    (meet : ∀ B∈D, ∀ Y∈D, B≠Y → (B∩Y).Nonempty)
    (steiner : ∀ T : (Finset (Fin (2*k))), T.card+2=k → u∉T → ∃! Y, Y∈D ∧ T⊆Y)
    {B : (Finset (Fin (2*k)))} (bd : B∈D) {a b : (Fin (2*k))} (af : a∈((insert u B)ᶜ)) (bf : b∈((insert u B)ᶜ)) (diff : a≠b) :
    ∃! Y, Y∈D ∧ ((insert u B)ᶜ) ∩ ((insert u Y)ᶜ)={a,b} := by
  let T := ((((insert u B)ᶜ)).erase a).erase b
  have ts : T.card+2=k := by
    dsimp [T]; rw [card_erase_of_mem (mem_erase.mpr ⟨diff.symm,bf⟩),
      card_erase_of_mem af,free_card (central _ bd)]; omega
  have tn : u∉T := fun h => (mem_free_iff.mp (mem_of_mem_erase (mem_of_mem_erase h))).1 rfl
  obtain ⟨Y,⟨yd,inc⟩,unique⟩ := steiner T ts tn
  have neq : B≠Y := by
    rintro rfl
    obtain ⟨q,qm⟩ := card_pos.mp (show 0<T.card by omega)
    exact (mem_free_iff.mp (mem_of_mem_erase (mem_of_mem_erase qm))).2 (inc qm)
  obtain ⟨z,zm⟩ := meet B bd Y yd neq
  have zb := (mem_inter.mp zm).1; have zy := (mem_inter.mp zm).2
  have zt : z∉T := fun h => (mem_free_iff.mp (mem_of_mem_erase (mem_of_mem_erase h))).2 zb
  have eqY : insert z T=Y := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨zy,inc⟩)
    (by rw [card_insert_of_notMem zt]; have := (central _ yd).1; omega)
  refine ⟨Y,⟨yd,?_⟩,?_⟩
  · ext q
    simp only [mem_inter,mem_free_iff,mem_insert,mem_singleton]
    have form (j : (Fin (2*k))) : j∈Y ↔ j=z ∨ (j≠b ∧ j≠a ∧ j∈((insert u B)ᶜ)) := by
      rw [←eqY]; simp [T,and_assoc]
    have ap := mem_free_iff.mp af; have bp := mem_free_iff.mp bf
    rw [form,mem_free_iff]; grind
  · rintro Z ⟨zd,ze⟩
    apply unique Z ⟨zd,?_⟩
    intro q tq
    have qb := (mem_erase.mp tq).1
    have qa := (mem_erase.mp (mem_of_mem_erase tq)).1
    have qf := mem_of_mem_erase (mem_of_mem_erase tq)
    by_contra notZ
    have qr : q∈((insert u B)ᶜ) ∩ ((insert u Z)ᶜ) := mem_inter.mpr ⟨qf,mem_free_iff.mpr ⟨(mem_free_iff.mp qf).1,notZ⟩⟩
    rw [ze] at qr
    exact (show q=a ∨ q=b by simpa using qr).elim qa qb

theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R2.H1 := by
  classical
  intro obstruction geom k hk even A hA alleged
  obtain ⟨F,a,_,_,part,proper,equator,_⟩ := alleged
  obtain ⟨C,edge,antipodal⟩ := extend_half even A hA F part proper equator
  let u : (Fin (2*k)) := ⟨0,by omega⟩
  let col (B : (Finset (Fin (2*k)))) := C (insert u B)
  let D := (univ : Finset ((Finset (Fin (2*k))))).filter (fun B => (B.card+1=k ∧ u∉B) ∧ col B=0)
  let lab (B : (Finset (Fin (2*k)))) (x : (Fin (2*k))) := col ((((insert u B)ᶜ).erase x))
  have central (B : (Finset (Fin (2*k)))) : B∈D ↔ (B.card+1=k ∧ u∉B) ∧ col B=0 := by simp [D]
  have localC := local_colors u C edge antipodal
  have owner (B : (Finset (Fin (2*k)))) (vb : (B.card+1=k ∧ u∉B)) : ∃! Y, Y∈D ∧ (B=Y ∨ Disjoint B Y) := by
    obtain ⟨Y,⟨vy,nearY,colY⟩,unique⟩ := rainbow u col localC B vb 0
    refine ⟨Y,⟨(central _).mpr ⟨vy,colY⟩,nearY⟩,?_⟩
    rintro X ⟨inD,nX⟩
    have vx := (central _).mp inD
    exact unique _ ⟨vx.1,nX,vx.2⟩
  have centIntersect (B Y : (Finset (Fin (2*k)))) (bd : B∈D) (yd : Y∈D) (diff : B≠Y) : (B∩Y).Nonempty := by
    by_contra empty
    have d : Disjoint B Y := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp empty)
    have uniq := owner _ ((central _).mp bd).1
    exact diff (uniq.unique ⟨bd,.inl rfl⟩ ⟨yd,.inr d⟩)
  have steiner (T : (Finset (Fin (2*k)))) (ts : T.card+2=k) (tn : u∉T) : ∃! Y, Y∈D ∧ T⊆Y := by
    obtain ⟨Y,⟨vy,tY,colY⟩,un⟩ := star_colors u C edge ts tn 0
    refine ⟨Y,⟨(central _).mpr ⟨vy,colY⟩,tY⟩,?_⟩
    rintro Z ⟨zd,tZ⟩; have vz := (central _).mp zd
    exact un _ ⟨vz.1,tZ,vz.2⟩
  apply obstruction k hk even u
  refine ⟨D,lab,fun B h => ((central _).mp h).1,owner,(fun _ bd _ af _ bf diff => pair_center hk u D (fun E ed => ((central _).mp ed).1) (fun B bd Y yd => centIntersect B Y bd yd) steiner bd af bf diff),?_,?_,?_⟩
  · intro B bd x xf zero
    obtain ⟨vb,cb⟩ := (central _).mp bd
    have xc : x≠u := (mem_free_iff.mp xf).1
    have uniq := localC B vb 0
    apply xc
    apply uniq.unique
    · exact ⟨mem_insert_of_mem xf,by simpa [xc,lab,col] using zero⟩
    · exact ⟨mem_insert_self _ _,by simpa [col] using cb⟩
  · intro B bd i hi
    obtain ⟨vb,cb⟩ := (central _).mp bd
    obtain ⟨x,⟨xm,xc⟩,unique⟩ := localC B vb i
    have xu : x≠u := by
      rintro rfl; exact hi (xc.symm.trans (by simpa [col] using cb))
    have xf := (mem_insert.mp xm).resolve_left xu
    refine ⟨x,⟨xf,by simpa [xu,lab,col] using xc⟩,?_⟩
    rintro y ⟨yf,yi⟩
    have yu := (mem_free_iff.mp yf).1
    exact unique y ⟨mem_insert_of_mem yf,by simpa [yu,lab,col] using yi⟩
  · intro B bd x xf Y yd b bf Z zd d df py pz colors
    have vb := ((central _).mp bd).1
    have vy := ((central _).mp yd).1
    have vz := ((central _).mp zd).1
    have lift (S : (Finset (Fin (2*k)))) (sd : S∈D) (j : (Fin (2*k))) (jf : j∈((insert u S)ᶜ)) (p : ((B=S ∧ x=j) ∨ (B≠S ∧ x≠j ∧ ((insert u B)ᶜ) ∩ ((insert u S)ᶜ)={x,j}))) :
        (((((insert u B)ᶜ).erase x))=((((insert u S)ᶜ).erase j)) ∨ Disjoint ((((insert u B)ᶜ).erase x)) ((((insert u S)ᶜ).erase j))) := by
      obtain ⟨rfl,rfl⟩|⟨diff,ne,eq⟩ := p
      · exact .inl rfl
      · exact .inr ((geom k hk u x j B S vb ((central _).mp sd).1 (centIntersect _ _ bd sd diff) xf jf).mpr ⟨ne,eq⟩)
    have eq : (((insert u Y)ᶜ).erase b)=(((insert u Z)ᶜ).erase d) :=
      (rainbow u col localC _ (leaf_vertex vb xf) (lab Y b)).unique
        ⟨leaf_vertex vy bf,lift Y yd b bf py,rfl⟩
        ⟨leaf_vertex vz df,lift Z zd d df pz,colors.symm⟩
    have ys : (((((insert u Y)ᶜ).erase b))=Y ∨ Disjoint ((((insert u Y)ᶜ).erase b)) Y) := .inr (leaf_disjoint _ _ _).symm
    have zs : (((((insert u Y)ᶜ).erase b))=Z ∨ Disjoint ((((insert u Y)ᶜ).erase b)) Z) := by rw [eq]; exact .inr (leaf_disjoint _ _ _).symm
    obtain rfl := (owner _ (leaf_vertex vy bf)).unique ⟨yd,ys⟩ ⟨zd,zs⟩
    exact ⟨rfl,leaf_ne bf df eq⟩

/-- Reconstruct the odd-graph colouring from the labels on a single colour's balls. -/
theorem recover_coloring {k} (hk : 3≤k) (u : (Fin (2*k))) (D : Finset ((Finset (Fin (2*k)))))
    (lab : (Finset (Fin (2*k))) → (Fin (2*k)) → Fin (k+1)) (central : ∀ C∈D, (C.card+1=k ∧ u∉C))
    (owner : ∀ B, (B.card+1=k ∧ u∉B) → ∃! C, C∈D ∧ (B=C ∨ Disjoint B C))
    (nonzero : ∀ C∈D, ∀ a∈((insert u C)ᶜ), lab C a≠0)
    (bij : ∀ C∈D, ∀ i : Fin (k+1), i≠0 → ∃! a, a∈((insert u C)ᶜ) ∧ lab C a=i)
    (test : ∀ C∈D, ∀ a∈((insert u C)ᶜ), ∀ Y∈D, ∀ b∈((insert u Y)ᶜ), ∀ Z∈D, ∀ d∈((insert u Z)ᶜ),
      ((C=Y ∧ a=b) ∨ (C≠Y ∧ a≠b ∧ ((insert u C)ᶜ) ∩ ((insert u Y)ᶜ)={a,b})) → ((C=Z ∧ a=d) ∨ (C≠Z ∧ a≠d ∧ ((insert u C)ᶜ) ∩ ((insert u Z)ᶜ)={a,d})) → lab Y b=lab Z d → Y=Z ∧ b=d) :
    ∃ col : (Finset (Fin (2*k))) → Fin (k+1), (∀ C∈D,col C=0) ∧
      (∀ C∈D, ∀ a∈((insert u C)ᶜ),col ((((insert u C)ᶜ).erase a))=lab C a) ∧
      ∀ B, (B.card+1=k ∧ u∉B) → ∀ X Y, (X.card+1=k ∧ u∉X) → (Y.card+1=k ∧ u∉Y) → (B=X ∨ Disjoint B X) → (B=Y ∨ Disjoint B Y) →
      col X=col Y → X=Y := by
  classical
  let rep (B : (Finset (Fin (2*k)))) (p : (Finset (Fin (2*k))) × (Fin (2*k))) := p.1∈D ∧ p.2∈((insert u p.1)ᶜ) ∧ (((insert u p.1)ᶜ).erase p.2)=B
  have uniqueRep (B) (v : (B.card+1=k ∧ u∉B)) {p q} (hp : rep B p) (hq : rep B q) : p=q := by
    obtain ⟨C,a⟩ := p; obtain ⟨Y,b⟩ := q
    obtain ⟨cd,af,eq1⟩ := hp; obtain ⟨yd,bf,eq2⟩ := hq
    have sc : (B=C ∨ Disjoint B C) := eq1 ▸ .inr (leaf_disjoint u C a).symm
    have sy : (B=Y ∨ Disjoint B Y) := eq2 ▸ .inr (leaf_disjoint u Y b).symm
    obtain rfl := (owner B v).unique ⟨cd,sc⟩ ⟨yd,sy⟩
    exact Prod.ext rfl (leaf_ne af bf (eq1.trans eq2.symm))
  have notCent (C) (cd : C∈D) (a) (af : a∈((insert u C)ᶜ)) : (((insert u C)ᶜ).erase a)∉D := by
    intro ld
    have lv := leaf_vertex (central C cd) af
    have eq : C=(((insert u C)ᶜ).erase a) := (owner _ lv).unique ⟨cd,.inr (leaf_disjoint _ _ _).symm⟩ ⟨ld,.inl rfl⟩
    obtain ⟨z,zc⟩ := card_pos.mp (show 0<C.card by have := (central C cd).1; omega)
    exact disjoint_left.mp (leaf_disjoint _ _ _) zc (eq ▸ zc)
  have covers (B) (v : (B.card+1=k ∧ u∉B)) (out : B∉D) : ∃ p,rep B p := by
    obtain ⟨C,⟨cd,sc⟩,_⟩ := owner B v
    obtain ⟨a,am,eq⟩ := all_incident (central C cd) v (near_comm sc)
    have au : a≠u := by
      intro e; subst a
      have ee : C=B := by simpa [] using eq
      exact out (ee ▸ cd)
    exact ⟨(C,a),cd,(mem_insert.mp am).resolve_left au,by simpa [au] using eq⟩
  let col (B : (Finset (Fin (2*k)))) := if h : ∃ p, rep B p then lab h.choose.1 h.choose.2 else 0
  have centCol (C) (cd : C∈D) : col C=0 := by
    have no : ¬∃ p,rep C p := by
      rintro ⟨⟨Y,b⟩,yd,bf,eq⟩
      exact notCent Y yd b bf (eq.symm ▸ cd)
    exact dif_neg no
  have labCol (C) (cd : C∈D) (a) (af : a∈((insert u C)ᶜ)) : col ((((insert u C)ᶜ).erase a))=lab C a := by
    let X := (((insert u C)ᶜ).erase a)
    have rp : rep X (C,a) := ⟨cd,af,rfl⟩
    have ex : ∃ p,rep X p := ⟨_,rp⟩
    change (if h : ∃ p,rep X p then lab h.choose.1 h.choose.2 else 0)=lab C a
    rw [dif_pos ex,uniqueRep X (leaf_vertex (central C cd) af) ex.choose_spec rp]
  have labInj (C) (cd : C∈D) {a b} (af : a∈((insert u C)ᶜ)) (bf : b∈((insert u C)ᶜ))
      (eq : lab C a=lab C b) : a=b :=
    (bij C cd _ (nonzero C cd b bf)).unique ⟨af,eq⟩ ⟨bf,rfl⟩
  have colZero (X) (vx : (X.card+1=k ∧ u∉X)) : col X=0 → X∈D := by
    intro zero; by_contra out
    obtain ⟨⟨C,a⟩,cd,af,eq⟩ := covers X vx out
    rw [←eq,labCol C cd a af] at zero
    exact nonzero C cd a af zero
  have ports (C) (cd : C∈D) (a) (af : a∈((insert u C)ᶜ)) (Y) (yd : Y∈D) (b) (bf : b∈((insert u Y)ᶜ))
      (n : (((((insert u C)ᶜ).erase a))=((((insert u Y)ᶜ).erase b)) ∨ Disjoint ((((insert u C)ᶜ).erase a)) ((((insert u Y)ᶜ).erase b)))) : ((C=Y ∧ a=b) ∨ (C≠Y ∧ a≠b ∧ ((insert u C)ᶜ) ∩ ((insert u Y)ᶜ)={a,b})) := by
    by_cases same : C=Y
    · subst Y
      rcases n with e|d
      · exact .inl ⟨rfl,leaf_ne af bf e⟩
      obtain ⟨z,zm⟩ := card_pos.mp (show 0<(((((insert u C)ᶜ)).erase a).erase b).card by
        have h := free_card (central C cd)
        by_cases e : b=a
        · subst b; rw [Finset.erase_idem,card_erase_of_mem af,h]; omega
        · rw [card_erase_of_mem (mem_erase.mpr ⟨e,bf⟩),card_erase_of_mem af,h]; omega)
      exact ((disjoint_left.mp d) (mem_of_mem_erase zm)
        (mem_erase.mpr ⟨(mem_erase.mp zm).1,mem_of_mem_erase (mem_of_mem_erase zm)⟩)).elim
    have shared : (C∩Y).Nonempty := by
      by_contra no
      have dis := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp no)
      exact same ((owner C (central C cd)).unique ⟨cd,.inl rfl⟩ ⟨yd,.inr dis⟩)
    rcases n with e|dis
    · have eq := uniqueRep _ (leaf_vertex (central C cd) af)
        (show rep ((((insert u C)ᶜ).erase a)) (C,a) from ⟨cd,af,rfl⟩) (show rep ((((insert u C)ᶜ).erase a)) (Y,b) from ⟨yd,bf,e.symm⟩)
      exact (same (congrArg Prod.fst eq)).elim
    · exact .inr ⟨same,(exact_crossing k hk u a b C Y (central C cd) (central Y yd) shared af bf).mp dis⟩
  refine ⟨col,centCol,labCol,?_⟩
  intro B vb X Y vx vy bx by' xy
  by_cases xd : X∈D
  · have yd := colZero Y vy (xy.symm.trans (centCol X xd))
    exact (owner B vb).unique ⟨xd,bx⟩ ⟨yd,by'⟩
  have yd : Y∉D := fun h => xd (colZero X vx (xy.trans (centCol Y h)))
  obtain ⟨⟨P,i⟩,pd,ifree,xi⟩ := covers X vx xd
  obtain ⟨⟨Q,j⟩,qd,jfree,yj⟩ := covers Y vy yd
  subst X; subst Y
  rw [labCol P pd i ifree,labCol Q qd j jfree] at xy
  by_cases bd : B∈D
  · have px : (((((insert u P)ᶜ).erase i))=P ∨ Disjoint ((((insert u P)ᶜ).erase i)) P) := .inr (leaf_disjoint _ _ _).symm
    have qy : (((((insert u Q)ᶜ).erase j))=Q ∨ Disjoint ((((insert u Q)ᶜ).erase j)) Q) := .inr (leaf_disjoint _ _ _).symm
    obtain rfl := (owner _ vx).unique ⟨pd,px⟩ ⟨bd,near_comm bx⟩
    obtain rfl := (owner _ vy).unique ⟨qd,qy⟩ ⟨bd,near_comm by'⟩
    rw [labInj _ bd ifree jfree xy]
  · obtain ⟨⟨C,a⟩,cd,af,eq⟩ := covers B vb bd
    subst B
    obtain ⟨e,e'⟩ := test C cd a af P pd i ifree Q qd j jfree
      (ports C cd a af P pd i ifree bx) (ports C cd a af Q qd j jfree by') xy
    rw [e,e']

end OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R2
