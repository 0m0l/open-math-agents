-- Credit: @Qwert-ly
import OMAReductions.R_mo_210811_R1
import Mathlib

namespace OMA.R_mo_210811_R1_H2_R1

def H1 : Prop :=
  ∀ (m : ℕ), 7 ≤ m →
    ∀ (B : SimpleGraph (Fin m)) [DecidableRel B.Adj],
      B.Connected →
      (∀ x : Fin m, OMA.S_mo_210811.comps B {x} = 1) →
      (∀ X : Finset (Fin m), X.Nonempty →
        OMA.S_mo_210811.comps B X ≤ 2 * X.card) →
      (∃ x : Fin m, 4 ≤ B.degree x) →
      (∃ A : Finset (Fin m), 2 ≤ A.card ∧
        ∀ x ∈ A, ∃ L : Finset (Fin m), 3 ≤ L.card ∧
          (∀ y ∈ L, B.Adj x y) ∧
          (∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ B.Adj y z)) →
      (∀ u v : Fin m, B.Adj u v →
        ∃ X : Finset (Fin m), 2 ≤ X.card ∧ u ∉ X ∧ v ∉ X ∧
          OMA.S_mo_210811.comps B X = 2 * X.card ∧
          OMA.S_mo_210811.comps (B.deleteEdges {s(u, v)}) X =
            2 * X.card + 1) →
      False

def H2 : Prop :=
  ∀ (m : ℕ), 7 ≤ m →
    ∀ (B : SimpleGraph (Fin m)) [DecidableRel B.Adj] (r : Fin m),
      B.Connected →
      (∀ x : Fin m, OMA.S_mo_210811.comps B {x} = 1) →
      (∀ X : Finset (Fin m), X.Nonempty →
        OMA.S_mo_210811.comps B X ≤ X.card + (X.erase r).card) →
      (∃ x : Fin m, x ≠ r ∧ 4 ≤ B.degree x) →
      (∃ A : Finset (Fin m), r ∉ A ∧ 2 ≤ A.card ∧
        ∀ x ∈ A, ∃ L : Finset (Fin m), 3 ≤ L.card ∧
          (∀ y ∈ L, B.Adj x y) ∧
          (∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ B.Adj y z)) →
      (∀ u v : Fin m, B.Adj u v →
        ∃ X : Finset (Fin m), (X = {r} ∨ 2 ≤ X.card) ∧
          u ∉ X ∧ v ∉ X ∧
          OMA.S_mo_210811.comps B X = X.card + (X.erase r).card ∧
          OMA.S_mo_210811.comps (B.deleteEdges {s(u, v)}) X =
            X.card + (X.erase r).card + 1) →
      False

section Helpers

open Finset SimpleGraph OMA.S_mo_210811
open scoped Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {B : SimpleGraph (Fin m)}
  {C : Type} {X : Finset (Fin m)} {f : Fin m → C}

private def Stable (B : SimpleGraph (Fin m)) (X : Finset (Fin m)) (f : Fin m → C) :=
  ∀ ⦃a b⦄, a ∉ X → b ∉ X → B.Adj a b → f a = f b

private lemma along {V : Type} {H : SimpleGraph V} (g : V → C)
    (h : ∀ ⦃a b⦄, H.Adj a b → g a = g b) {a b : V} (p : H.Reachable a b) :
    g a = g b := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

private lemma upper [DecidableEq C] (h : Stable B X f) :
    ((Xᶜ).image f).card ≤ comps B X := by
  let U := (X : Set (Fin m))ᶜ
  let H := B.induce U
  let g : U → C := fun a => f a.val
  let F : H.ConnectedComponent → C :=
    Quot.lift g (fun a b (p : H.Reachable a b) =>
      along (H := H) g (fun x y e => h x.property y.property e) p)
  have hs : (Xᶜ).image f ⊆ univ.image F := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨H.connectedComponentMk ⟨a, mem_compl.mp ha⟩, mem_univ _, rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (by
    rw [card_univ, comps, Nat.card_eq_fintype_card] <;> exact le_rfl))

private lemma colors (B : SimpleGraph (Fin m)) (X : Finset (Fin m)) :
    ∃ (C : Type) (inst : DecidableEq C) (f : Fin m → C),
      letI := inst
      Stable B X f ∧ ((Xᶜ).image f).card = comps B X := by
  let U := (X : Set (Fin m))ᶜ
  let H := B.induce U
  let f : Fin m → Option H.ConnectedComponent := fun x =>
    if h : x ∈ U then some (H.connectedComponentMk ⟨x,h⟩) else none
  have hf : Stable B X f := by
    intro a b ha hb e
    have ha' : a ∈ U := ha
    have hb' : b ∈ U := hb
    simp only [f, dif_pos ha', dif_pos hb', Option.some.injEq]
    exact ConnectedComponent.sound (show H.Adj ⟨a,ha⟩ ⟨b,hb⟩ from e).reachable
  refine ⟨_, inferInstance, f, hf, le_antisymm (upper hf) ?_⟩
  have hs : univ.image (@Option.some H.ConnectedComponent) ⊆ (Xᶜ).image f := by
    intro c hc
    obtain ⟨d, _, rfl⟩ := mem_image.mp hc
    obtain ⟨a, rfl⟩ := Quot.exists_rep d
    exact mem_image.mpr ⟨a.val, mem_compl.mpr a.property, by simp only [f, dif_pos a.property]; rfl⟩
  have t := card_le_card hs
  rw [card_image_of_injective _ (Option.some_injective _), card_univ] at t
  rw [comps, Nat.card_eq_fintype_card]
  exact t

private lemma constant [DecidableEq C] (h : Stable B X f) (hc : comps B X ≤ 1)
    {a b} (ha : a ∉ X) (hb : b ∉ X) : f a = f b :=
  card_le_one.mp ((upper h).trans hc) _ (mem_image_of_mem _ (mem_compl.mpr ha))
    _ (mem_image_of_mem _ (mem_compl.mpr hb))

private lemma halfBound (ht : Tough G (1/2)) (S : Finset (Fin n)) (hs : S.Nonempty) :
    comps G S ≤ 2 * S.card := by
  by_cases h : 2 ≤ comps G S
  · have t := ht S h
    have : (comps G S : ℝ) ≤ 2 * S.card := by linarith
    exact_mod_cast this
  · have := card_pos.mpr hs
    omega

-- Merging the two endpoint colors loses at most one color.
private lemma edgeBound (B : SimpleGraph (Fin m)) (u v : Fin m) (X : Finset (Fin m)) :
    comps (B.deleteEdges {s(u,v)}) X ≤ comps B X + 1 := by
  obtain ⟨C, inst, f, hf, eq⟩ := colors (B.deleteEdges {s(u,v)}) X
  letI := inst
  let g := fun a => if f a = f u then f v else f a
  have hg : Stable B X g := by
    intro a b ha hb e
    by_cases h : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [g]
    · have z := hf ha hb (deleteEdges_adj.mpr ⟨e,h⟩)
      simp only [g,z]
  have hs : (Xᶜ).image f ⊆ insert (f u) ((Xᶜ).image g) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    by_cases h : f a = f u
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_image.mpr ⟨a,ha,if_neg h⟩))
  rw [← eq]
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (upper hg) 1))

private def Side (G : SimpleGraph (Fin n)) (t : Fin n) (A : Finset (Fin n)) :=
  A.Nonempty ∧ t ∉ A ∧ ∀ ⦃a b⦄, a ∈ A → G.Adj a b → b ≠ t → b ∈ A

private lemma smallest (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) :
    ∃ t A, Side G t A ∧ ∀ y D, Side G y D → A.card ≤ D.card := by
  let t : Fin n := ⟨0,by omega⟩
  let P := univ.filter (fun A : Finset (Fin n) => ∃ y, Side G y A)
  have h : P.Nonempty := by
    refine ⟨univ.erase t, mem_filter.mpr ⟨mem_univ _, t, ?_, by simp, ?_⟩⟩
    · exact ⟨⟨1,by omega⟩, by simp [t, Fin.ext_iff]⟩
    · exact fun _ _ _ _ ne => mem_erase.mpr ⟨ne,mem_univ _⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image P Finset.card h
  obtain ⟨y,hy⟩ := (mem_filter.mp hA).2
  exact ⟨y,A,hy,fun z D hd => hmin D (mem_filter.mpr ⟨mem_univ _,z,hd⟩)⟩

private structure Block (G : SimpleGraph (Fin n)) (B : SimpleGraph (Fin m)) where
  i : Fin m → Fin n
  p : Fin n → Fin m
  r : Fin m
  left : Function.LeftInverse p i
  adj : ∀ a b, B.Adj a b ↔ G.Adj (i a) (i b)
  closed : ∀ ⦃a b⦄, a ≠ r → G.Adj (i a) b → i (p b) = b
  large : ∃ a, a ≠ r
  minimal : ∀ y D, Side G y D → m ≤ D.card + 1

namespace Block

variable (K : Block G B)

private lemma build (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) :
    ∃ (m : ℕ) (B : SimpleGraph (Fin m)), Nonempty (Block G B) := by
  obtain ⟨t,A,h,hmin⟩ := smallest G hn
  let U := insert t A
  let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let i := fun a => (e a).val
  let r := e.symm ⟨t,mem_insert_self _ _⟩
  let p := fun b => if hb : b ∈ U then e.symm ⟨b,hb⟩ else r
  have ip (b) (hb : b ∈ U) : i (p b) = b := by simp [i,p,hb]
  have ir : i r = t := by simp [i,r]
  have inj : Function.Injective i := fun _ _ z => e.injective (Subtype.ext z)
  refine ⟨_,G.comap i,⟨⟨i,p,r,fun a => inj (ip _ (e a).property),
    fun _ _ => Iff.rfl,?_,?_,?_⟩⟩⟩
  · intro a b ne hab
    apply ip
    have ha : i a ∈ U := (e a).property
    have hA := (mem_insert.mp ha).resolve_left (fun z => ne (inj (z.trans ir.symm)))
    exact mem_insert.mpr (or_iff_not_imp_left.mpr (h.2.2 hA hab))
  · obtain ⟨a,ha⟩ := h.1
    refine ⟨p a, fun z => h.2.1 ?_⟩
    have at' := (ip a (mem_insert_of_mem ha)).symm.trans ((congrArg i z).trans ir)
    exact at' ▸ ha
  · intro y D hd
    rw [Fintype.card_coe, show U = insert t A from rfl, card_insert_of_notMem h.2.1]
    exact Nat.add_le_add_right (hmin y D hd) 1

private def out : Finset (Fin n) := univ.filter (fun b => K.i (K.p b) ≠ b)

private lemma outside {b} : b ∈ K.out ↔ K.i (K.p b) ≠ b := by simp [out]

private lemma inside (a) : K.i a ∉ K.out := by simp [K.outside,K.left a]

private lemma cross {a b} (ha : a ∉ K.out) (hb : b ∈ K.out) (e : G.Adj a b) :
    a = K.i K.r := by
  have z := not_not.mp (mt K.outside.mpr ha)
  have E : G.Adj (K.i (K.p a)) b := by rwa [z]
  have q : K.p a = K.r := by
    by_contra ne
    exact K.outside.mp hb (K.closed ne E)
  exact z.symm.trans (congrArg K.i q)

private lemma pull {a} : K.i a ∈ X.image K.i ↔ a ∈ X :=
  by
    constructor
    · intro h
      obtain ⟨b,hb,eq⟩ := mem_image.mp h
      exact K.left.injective eq ▸ hb
    · exact mem_image_of_mem _

set_option maxHeartbeats 500000 in
include K in
private lemma noCut (x : Fin m) : comps B {x} = 1 := by
  obtain ⟨C,inst,f,hf,eq⟩ := colors B {x}
  letI := inst
  obtain ⟨w,hw⟩ := K.large
  have hex : ∃ a, a ≠ x := by
    by_cases h : w = x
    · exact ⟨K.r,fun q => hw (h.trans q.symm)⟩
    · exact ⟨w,h⟩
  obtain ⟨a,ha⟩ := hex
  rw [← eq]
  have pos := card_pos.mpr (show ((({x} : Finset _ )ᶜ).image f).Nonempty from
    ⟨f a,mem_image_of_mem _ (by simp [ha])⟩)
  by_contra bad
  obtain ⟨c,hc,d,hd,ne⟩ := one_lt_card.mp (show 1 < ((({x} : Finset _)ᶜ).image f).card by omega)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
  simp only [mem_compl,mem_singleton] at hu hv
  obtain ⟨y,z,hy,hz,hne,hr⟩ :
      ∃ y z, y ≠ x ∧ z ≠ x ∧ f y ≠ f z ∧ (K.r ≠ x → f y ≠ f K.r) := by
    by_cases h : f u = f K.r
    · exact ⟨v,u,hv,hu,Ne.symm ne,fun _ => by grind⟩
    · exact ⟨u,v,hu,hv,ne,fun _ => h⟩
  let D := univ.filter (fun b => b ≠ x ∧ f b = f y)
  have side : Side G (K.i x) (D.image K.i) := by
    refine ⟨⟨K.i y,mem_image_of_mem _ (by simp [D,hy])⟩,?_,?_⟩
    · rw [K.pull]
      simp [D]
    intro b c hb e nc
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    obtain ⟨bx,be⟩ := (mem_filter.mp hb').2
    have br : b' ≠ K.r := by grind
    have ic := K.closed br e
    have cx : K.p c ≠ x := fun h => nc (ic.symm.trans (congrArg K.i h))
    have E := (K.adj b' (K.p c)).mpr (by rwa [ic])
    have ce := hf (a := b') (b := K.p c) (by simpa using bx) (by simpa using cx) E
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,cx,ce.symm.trans be⟩,ic⟩
  have lo := K.minimal _ _ side
  rw [card_image_of_injective _ K.left.injective] at lo
  have hi := Finset.card_le_univ (insert x (insert z D))
  have nx : x ∉ insert z D := by simp [D,Ne.symm hz]
  have nz : z ∉ D := by simp [D,Ne.symm hne]
  rw [Fintype.card_fin,card_insert_of_notMem nx,card_insert_of_notMem nz] at hi
  omega

include K in
private lemma connected (h : G.Connected) : B.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,⟨K.r⟩⟩
  intro a b
  let g := fun y => if y ∈ K.out then K.r else K.p y
  have step : ∀ ⦃x y⦄, G.Adj x y → B.connectedComponentMk (g x) = B.connectedComponentMk (g y) := by
    intro x y e
    by_cases hx : x ∈ K.out <;> by_cases hy : y ∈ K.out
    · simp [g,hx,hy]
    · have z := congrArg K.p (K.cross hy hx e.symm)
      simp [g,hx,hy,z,K.left K.r]
    · have z := congrArg K.p (K.cross hx hy e)
      simp [g,hx,hy,z,K.left K.r]
    · simp only [g,if_neg hx,if_neg hy]
      apply ConnectedComponent.sound
      apply Adj.reachable
      rw [K.adj,not_not.mp (mt K.outside.mpr hx),not_not.mp (mt K.outside.mpr hy)]
      exact e
  have z := along (fun y => B.connectedComponentMk (g y)) step (h (K.i a) (K.i b))
  apply ConnectedComponent.exact
  simpa [g,K.inside,K.left a,K.left b] using z

private def cost (X : Finset (Fin m)) :=
  if K.out.Nonempty then X.card + (X.erase K.r).card else 2 * X.card

set_option maxHeartbeats 500000 in
private lemma bound (ht : Tough G (1/2)) (hx : X.Nonempty) : comps B X ≤ K.cost X := by
  obtain ⟨C,inst,f,hf,eq⟩ := colors B X
  letI := inst
  let g := fun y => if y ∈ K.out then
    (if K.r ∈ X then none else some (f K.r)) else some (f (K.p y))
  have gi (a) : g (K.i a) = some (f a) := by simp [g,K.inside,K.left a]
  have hg : Stable G (X.image K.i) g := by
    intro a b ha hb e
    by_cases h : a ∈ K.out <;> by_cases j : b ∈ K.out
    · simp [g,h,j]
    · have z := K.cross j h e.symm
      subst b
      simp [g,h,K.inside,K.left K.r,mt K.pull.mpr hb]
    · have z := K.cross h j e
      subst a
      simp [g,j,K.inside,K.left K.r,mt K.pull.mpr ha]
    · have ia := not_not.mp (mt K.outside.mpr h)
      have ib := not_not.mp (mt K.outside.mpr j)
      have E := (K.adj (K.p a) (K.p b)).mpr (by rwa [ia,ib])
      simp only [g,if_neg h,if_neg j,Option.some.injEq]
      exact hf (fun q => ha (mem_image.mpr ⟨_,q,ia⟩)) (fun q => hb (mem_image.mpr ⟨_,q,ib⟩)) E
  let T := ((Xᶜ).image f).image some
  have ct : T.card = comps B X := (card_image_of_injective _ (Option.some_injective _)).trans eq
  have sub : T ⊆ ((X.image K.i)ᶜ).image g := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨_,mem_compl.mpr (mt K.pull.mp (mem_compl.mp ha)),gi a⟩
  have hi := (upper hg).trans (halfBound ht _ (hx.image _))
  rw [card_image_of_injective _ K.left.injective] at hi
  have le := (card_le_card sub).trans hi
  unfold cost
  split
  next ho =>
    by_cases hr : K.r ∈ X
    · obtain ⟨a,ha⟩ := ho
      have na : a ∉ X.image K.i := by
        intro h
        obtain ⟨b,_,rfl⟩ := mem_image.mp h
        exact K.inside b ha
      have hn : none ∈ ((X.image K.i)ᶜ).image g :=
        mem_image.mpr ⟨a,mem_compl.mpr na,by simp [g,ha,hr]⟩
      have l := (card_le_card (insert_subset hn sub)).trans hi
      have nt : none ∉ T := by simp [T]
      rw [card_insert_of_notMem nt] at l
      have := card_erase_add_one hr
      omega
    · rw [erase_eq_of_notMem hr]
      omega
  next => omega

set_option maxHeartbeats 800000 in
private lemma extra [DecidableEq C] (ht : Tough G (1/2)) (hc : G.Connected)
    {u v : Fin m} {S : Finset (Fin n)} {g : Fin n → C}
    (hg : Stable (G.deleteEdges {s(K.i u,K.i v)}) S g)
    (hx : ∀ a, a ∈ X ↔ K.i a ∈ S) (hu : u ∉ X) :
    let T := (Xᶜ).image (g ∘ K.i)
    let E := (Sᶜ).image g \ T
    E.card + K.cost X ≤ 2 * S.card := by
  intro T E
  let Y := S \ X.image K.i
  let Z := if K.r ∈ X then insert (K.i K.r) Y else Y
  have sub : X.image K.i ⊆ S := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (hx a).mp ha
  have cy : Y.card + X.card = S.card := by
    have := card_sdiff_add_card_eq_card sub
    rwa [card_image_of_injective _ K.left.injective] at this
  have iy (a) : K.i a ∉ Y := by simp [Y,K.pull,hx a]
  have yz : Y ⊆ Z := by unfold Z; split <;> simp
  let F := fun a => if a ∈ K.out ∧ g a ∈ E then some (g a) else none
  have fi (a) : F (K.i a) = none := by simp [F,K.inside]
  have touch : ∀ a b, a ∉ Z → b ∉ Z → a ∉ K.out → b ∈ K.out → G.Adj a b → F a = F b := by
    intro a b ha hb ia ob e
    have z := K.cross ia ob e
    subst a
    have nr : K.r ∉ X := by intro h; exact ha (by simp [Z,h])
    have ns : b ∉ S := by
      intro bs
      apply hb
      apply yz
      refine mem_sdiff.mpr ⟨bs,?_⟩
      intro h
      obtain ⟨c,_,rfl⟩ := mem_image.mp h
      exact K.inside c ob
    have ne : s(K.i K.r,b) ≠ s(K.i u,K.i v) := by
      have bu : b ≠ K.i u := by rintro rfl; exact K.inside _ ob
      have bv : b ≠ K.i v := by rintro rfl; exact K.inside _ ob
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact bv h
      · exact bu h
    have eq := hg (mt (hx _).mpr nr) ns (deleteEdges_adj.mpr ⟨e,ne⟩)
    have gb : g b ∈ T := mem_image.mpr ⟨K.r,mem_compl.mpr nr,eq⟩
    have no : g b ∉ E := fun h => (mem_sdiff.mp h).2 gb
    simp [F,ia,no]
  have hf : Stable G Z F := by
    intro a b ha hb e
    by_cases oa : a ∈ K.out <;> by_cases ob : b ∈ K.out
    · have ns : ∀ c, c ∈ K.out → c ∉ Z → c ∉ S := by
        intro c oc nc sc
        apply nc
        apply yz
        refine mem_sdiff.mpr ⟨sc,?_⟩
        intro h
        obtain ⟨d,_,rfl⟩ := mem_image.mp h
        exact K.inside _ oc
      have ne : s(a,b) ≠ s(K.i u,K.i v) := by
        have au : a ≠ K.i u := by rintro rfl; exact K.inside _ oa
        have av : a ≠ K.i v := by rintro rfl; exact K.inside _ oa
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact au h
        · exact av h
      have eq := hg (ns _ oa ha) (ns _ ob hb) (deleteEdges_adj.mpr ⟨e,ne⟩)
      simp only [F,oa,ob,eq]
    · exact (touch b a hb ha ob oa e.symm).symm
    · exact touch a b ha hb oa ob e
    · simp [F,oa,ob]
  have zs : Z ⊆ S := by
    unfold Z
    split
    next h => exact insert_subset ((hx _).mp h) sdiff_subset
    next => exact sdiff_subset
  have lower : insert none (E.image some) ⊆ (Zᶜ).image F := by
    apply insert_subset
    · exact mem_image.mpr ⟨_,mem_compl.mpr (fun h => hu ((hx u).mpr (zs h))),fi u⟩
    intro c h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_sdiff.mp hd).1
    have oa : a ∈ K.out := by
      by_contra no
      have z := not_not.mp (mt K.outside.mpr no)
      apply (mem_sdiff.mp hd).2
      exact mem_image.mpr ⟨K.p a,mem_compl.mpr (by rw [hx,z]; exact mem_compl.mp ha),
        congrArg g z⟩
    exact mem_image.mpr ⟨a,mem_compl.mpr (fun q => mem_compl.mp ha (zs q)),by simp [F,oa,hd]⟩
  have low := (card_le_card lower).trans (upper hf)
  have nt : none ∉ E.image some := by simp
  rw [card_insert_of_notMem nt,card_image_of_injective _ (Option.some_injective _)] at low
  by_cases ho : K.out.Nonempty
  · rw [cost,if_pos ho]
    by_cases hr : K.r ∈ X
    · have h := halfBound ht Z (by simp [Z,hr])
      have cz : Z.card = Y.card + 1 := by simp [Z,hr,iy]
      have := card_erase_add_one hr
      omega
    · rw [erase_eq_of_notMem hr]
      have z : Z = Y := if_neg hr
      rw [z] at low
      rcases Y.eq_empty_or_nonempty with h|h
      · rw [h] at low
        have := OMA.R_mo_210811_R1.comps_empty_le_one_of_connected hc
        omega
      · have := halfBound ht Y h
        omega
  · rw [cost,if_neg ho]
    have em : E = ∅ := by
      by_contra he
      obtain ⟨c,hc'⟩ := nonempty_iff_ne_empty.mpr he
      obtain ⟨a,_,ha⟩ := mem_image.mp (lower (mem_insert_of_mem (mem_image_of_mem some hc')))
      have no : a ∉ K.out := fun h => ho ⟨a,h⟩
      simp [F,no] at ha
    rw [em,card_empty]
    omega

include K in
private lemma alternate [DecidableRel G.Adj] (deg : ∀ a, 2 ≤ G.degree a)
    {u v : Fin m} (ne : u ≠ v) (nr : u ≠ K.r) :
    ∃ w, w ≠ v ∧ B.Adj u w := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp
    (show 1 < (G.neighborFinset (K.i u)).card from deg _)
  obtain ⟨c,hc,nc⟩ : ∃ c, c ∈ G.neighborFinset (K.i u) ∧ c ≠ K.i v := by
    by_cases h : a = K.i v
    · exact ⟨b,hb,fun z => ab (h.trans z.symm)⟩
    · exact ⟨a,ha,h⟩
  have e := (G.mem_neighborFinset _ _).mp hc
  have z := K.closed nr e
  exact ⟨K.p c,fun h => nc (z.symm.trans (congrArg K.i h)),(K.adj _ _).mpr (by rwa [z])⟩

set_option maxHeartbeats 800000 in
private lemma cert [DecidableRel G.Adj] (ht : MinTough G (1/2)) (hc : G.Connected)
    (deg : ∀ a, 2 ≤ G.degree a) (u v : Fin m) (e : B.Adj u v) :
    ∃ X : Finset (Fin m), ((K.out.Nonempty ∧ X = {K.r}) ∨ 2 ≤ X.card) ∧
      u ∉ X ∧ v ∉ X ∧ comps B X = K.cost X ∧
      comps (B.deleteEdges {s(u,v)}) X = K.cost X + 1 := by
  have bad := ht.2 s(K.i u,K.i v) (G.mem_edgeSet.mpr ((K.adj _ _).mp e))
  unfold Tough at bad
  push Not at bad
  obtain ⟨S,hs,lt⟩ := bad
  obtain ⟨C,inst,g,hg,eq⟩ := colors (G.deleteEdges {s(K.i u,K.i v)}) S
  letI := inst
  have big : 2 * S.card < ((Sᶜ).image g).card := by
    rw [eq]
    have h : 2 * (S.card : ℝ) < comps (G.deleteEdges {s(K.i u,K.i v)}) S := by linarith
    exact_mod_cast h
  have diff : ¬ Stable G S g := by
    intro h
    have le := upper h
    rcases S.eq_empty_or_nonempty with z|z
    · subst S
      have := OMA.R_mo_210811_R1.comps_empty_le_one_of_connected hc
      omega
    · exact big.not_ge (le.trans (halfBound ht.1 S z))
  have ends : K.i u ∉ S ∧ K.i v ∉ S ∧ g (K.i u) ≠ g (K.i v) := by
    by_contra hn
    apply diff
    intro a b ha hb ab
    by_cases he : s(a,b) = s(K.i u,K.i v)
    · rw [Sym2.eq_iff] at he
      grind
    exact hg ha hb (deleteEdges_adj.mpr ⟨ab,he⟩)
  let X := univ.filter (fun a => K.i a ∈ S)
  have hx (a) : a ∈ X ↔ K.i a ∈ S := by simp [X]
  have hu := mt (hx u).mp ends.1
  have hv := mt (hx v).mp ends.2.1
  let f := g ∘ K.i
  have hf : Stable (B.deleteEdges {s(u,v)}) X f := by
    intro a b ha hb ab
    obtain ⟨E,N⟩ := deleteEdges_adj.mp ab
    apply hg (mt (hx a).mpr ha) (mt (hx b).mpr hb)
    refine deleteEdges_adj.mpr ⟨(K.adj _ _).mp E,?_⟩
    simpa only [Set.mem_singleton_iff,Sym2.eq_iff,K.left.injective.eq_iff] using N
  have non : X.Nonempty := by
    by_contra hn
    have em := not_nonempty_iff_eq_empty.mp hn
    have same (x y : Fin m) (o : x = u ∧ y = v ∨ x = v ∧ y = u)
        (nr : x ≠ K.r) : f x = f y := by
      have xy : x ≠ y := by have := e.ne; grind
      obtain ⟨w,wy,ew⟩ := K.alternate deg xy nr
      have h : Stable B {x} f := by
        intro a b ha hb ab
        simp only [mem_singleton] at ha hb
        apply hf (by simp [em]) (by simp [em])
        rw [deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
        grind
      have fw : f x = f w := by
        apply hf (by simp [em]) (by simp [em])
        rw [deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
        grind
      exact fw.trans (constant h (K.noCut x).le (a := w) (b := y) (by simp [ew.ne.symm]) (by simp [xy.symm]))
    apply ends.2.2
    by_cases nr : u = K.r
    · exact (same v u (.inr ⟨rfl,rfl⟩) (by have := e.ne; grind)).symm
    · exact same u v (.inl ⟨rfl,rfl⟩) nr
  have E := K.extra ht.1 hc hg hx hu
  have sub : (Xᶜ).image f ⊆ (Sᶜ).image g := by
    intro c h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨K.i a,mem_compl.mpr (mt (hx a).mpr (mem_compl.mp ha)),rfl⟩
  have sum := card_sdiff_add_card_eq_card sub
  have low := upper hf
  have high := edgeBound B u v X
  have bound' := K.bound ht.1 non
  change ((Sᶜ).image g \ (Xᶜ).image f).card + K.cost X ≤ 2 * S.card at E
  have tight : comps B X = K.cost X := by omega
  refine ⟨X,?_,hu,hv,tight,by omega⟩
  by_cases sz : 2 ≤ X.card
  · exact .inr sz
  obtain ⟨x,hX⟩ := card_eq_one.mp (show X.card = 1 by have := card_pos.mpr non; omega)
  rw [hX] at tight ⊢
  rw [K.noCut,cost] at tight
  by_cases ho : K.out.Nonempty
  · by_cases h : x = K.r
    · exact .inl ⟨ho,by rw [h]⟩
    · simp [ho,erase_eq_of_notMem (show K.r ∉ ({x} : Finset _) by simp [Ne.symm h])] at tight
  · simp [ho] at tight

end Block

private def Star (B : SimpleGraph (Fin m)) (x : Fin m) :=
  ∃ L : Finset (Fin m), 3 ≤ L.card ∧ (∀ y ∈ L, B.Adj x y) ∧
    (∀ y ∈ L, ∀ z ∈ L, y ≠ z → ¬ B.Adj y z)

variable [DecidableEq C]

private noncomputable def hits (B : SimpleGraph (Fin m)) (X : Finset (Fin m)) (f : Fin m → C) (x : Fin m) :=
  ((Xᶜ).filter (fun y => B.Adj x y)).image f

private lemma restore (hf : Stable B X f) {x} (hx : x ∈ X) :
    ((Xᶜ).image f).card + 1 ≤ comps B (X.erase x) + (hits B X f x).card := by
  let T := hits B X f x
  let g := fun a => if a ∈ X ∨ f a ∈ T then none else some (f a)
  have hg : Stable B (X.erase x) g := by
    intro a b ha hb e
    simp only [mem_erase,not_and] at ha hb
    by_cases ia : a ∈ X <;> by_cases ib : b ∈ X
    · simp [g,ia,ib]
    · have ax : a = x := by grind
      subst a
      have h : f b ∈ T := mem_image_of_mem _ (mem_filter.mpr ⟨mem_compl.mpr ib,e⟩)
      simp [g,hx,h]
    · have bx : b = x := by grind
      subst b
      have h : f a ∈ T := mem_image_of_mem _ (mem_filter.mpr ⟨mem_compl.mpr ia,e.symm⟩)
      simp [g,hx,h]
    · simp [g,ia,ib,hf ia ib e]
  have sub : insert none (((Xᶜ).image f \ T).image some) ⊆ ((X.erase x)ᶜ).image g := by
    apply insert_subset
    · exact mem_image.mpr ⟨x,by simp,by simp [g,hx]⟩
    intro c hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    obtain ⟨h,nt⟩ := mem_sdiff.mp hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have na := mem_compl.mp ha
    exact mem_image.mpr ⟨a,by simp [na],by simp [g,na,nt]⟩
  have l := (card_le_card sub).trans (upper hg)
  have nt : none ∉ ((Xᶜ).image f \ T).image some := by simp
  rw [card_insert_of_notMem nt,card_image_of_injective _ (Option.some_injective _)] at l
  have q : ((Xᶜ).image f).card ≤ ((Xᶜ).image f \ T).card + T.card := card_le_card_sdiff_add_card
  change _ ≤ _ + T.card
  omega

private lemma starOfHits (hf : Stable B X f) {x} (h : 3 ≤ (hits B X f x).card) :
    Star B x := by
  let T := hits B X f x
  have ex : ∀ c : C, ∃ y, c ∈ T → y ∉ X ∧ B.Adj x y ∧ f y = c := by
    intro c
    by_cases hc : c ∈ T
    · obtain ⟨y,hy,eq⟩ := mem_image.mp hc
      obtain ⟨ny,e⟩ := mem_filter.mp hy
      exact ⟨y,fun _ => ⟨mem_compl.mp ny,e,eq⟩⟩
    · exact ⟨x,fun h => (hc h).elim⟩
  choose g hg using ex
  refine ⟨T.image g,?_,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact h
    intro a ha b hb eq
    exact (hg a ha).2.2.symm.trans ((congrArg f eq).trans (hg b hb).2.2)
  · intro a ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    exact (hg c hc).2.1
  · intro a ha b hb ne e
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    have eq := hf (hg c hc).1 (hg d hd).1 e
    rw [(hg c hc).2.2,(hg d hd).2.2] at eq
    exact ne (congrArg g eq)

private lemma twice (conn : B.Connected) (hf : Stable B X f) (single : ∀ x, comps B {x} = 1)
    (many : 2 ≤ ((Xᶜ).image f).card) {c} (hc : c ∈ (Xᶜ).image f) :
    2 ≤ (X.filter (fun x => c ∈ hits B X f x)).card := by
  let T := X.filter (fun x => c ∈ hits B X f x)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
  obtain ⟨d,hd,e,he,de⟩ := one_lt_card.mp many
  obtain ⟨b,hb,ne⟩ : ∃ b, b ∈ Xᶜ ∧ f a ≠ f b := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    by_cases h : f a = f u
    · exact ⟨v,hv,fun z => de (h.symm.trans z)⟩
    · exact ⟨u,hu,h⟩
  by_contra hn
  have small : T.card ≤ 1 := by change ¬ 2 ≤ T.card at hn; omega
  haveI : Nonempty (Fin m) := ⟨a⟩
  obtain ⟨x,hx⟩ := card_le_one_iff_subset_singleton.mp small
  let P := fun y => y ∉ X ∧ f y = f a
  have step : ∀ y z, P y → B.Adj y z → z ∉ T → P z := by
    intro y z hy yz nz
    have out : z ∉ X := by
      intro hz
      exact nz (mem_filter.mpr ⟨hz,mem_image.mpr
        ⟨y,mem_filter.mpr ⟨mem_compl.mpr hy.1,yz.symm⟩,hy.2⟩⟩)
    exact ⟨out,(hf hy.1 out yz).symm.trans hy.2⟩
  have stable : Stable B T P := by
    intro y z ny nz yz
    exact propext ⟨fun h => step _ _ h yz nz,fun h => step _ _ h yz.symm ny⟩
  have le : comps B T ≤ 1 := by
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h]
      exact OMA.R_mo_210811_R1.comps_empty_le_one_of_connected conn
    · have eq : T = {x} := eq_of_subset_of_card_le hx (by simpa using card_pos.mpr h)
      rw [eq,single] <;> exact le_rfl
  have eq := constant stable le (a := a) (b := b)
    (fun h => mem_compl.mp ha (mem_filter.mp h).1)
    (fun h => mem_compl.mp hb (mem_filter.mp h).1)
  exact ne (show P b from eq ▸ (show P a from ⟨mem_compl.mp ha,rfl⟩)).2.symm

private lemma mem_hits_adj {x : Fin m} {c : C} (h : c ∈ hits B X f x) :
    ∃ y, B.Adj x y ∧ f y = c := by
  obtain ⟨y, hy, rfl⟩ := mem_image.mp h
  exact ⟨y, (mem_filter.mp hy).2, rfl⟩

private lemma highDegree [DecidableRel B.Adj] (conn : B.Connected)
    (single : ∀ x, comps B {x} = 1) (hf : Stable B X f)
    (sz : 2 ≤ X.card) (eq : ((Xᶜ).image f).card = 2 * X.card) :
    ∃ x ∈ X, 4 ≤ B.degree x := by
  let D := (Xᶜ).image f
  let I := fun x c => if c ∈ hits B X f x then (1 : ℕ) else 0
  have lo : ∑ _c ∈ D, 2 ≤ ∑ c ∈ D, ∑ x ∈ X, I x c := by
    apply sum_le_sum
    intro c hc
    simp only [I,sum_boole,Nat.cast_id]
    exact twice conn hf single (by omega) hc
  by_contra hn
  have hi : ∑ x ∈ X, ∑ c ∈ D, I x c ≤ ∑ _x ∈ X, 3 := by
    apply sum_le_sum
    intro x hx
    simp only [I,sum_boole,Nat.cast_id]
    have sub : D.filter (fun c => c ∈ hits B X f x) ⊆ hits B X f x :=
      fun _ h => (mem_filter.mp h).2
    have t : hits B X f x ⊆ (B.neighborFinset x).image f := by
      intro c h
      obtain ⟨y, hy, rfl⟩ := mem_hits_adj h
      exact mem_image_of_mem _ ((B.mem_neighborFinset x y).mpr hy)
    have small : B.degree x ≤ 3 := by
      have : ¬ 4 ≤ B.degree x := fun q => hn ⟨x,hx,q⟩
      omega
    exact (card_le_card (sub.trans t)).trans (card_image_le.trans small)
  rw [sum_comm] at hi
  have le := lo.trans hi
  simp only [sum_const,smul_eq_mul,D,eq] at le
  omega

set_option maxHeartbeats 500000 in
private lemma finish (h1 : H1) (h2 : H2) [DecidableRel G.Adj]
    (ht : MinTough G (1/2)) (hc : G.Connected) (deg : ∀ a, 2 ≤ G.degree a)
    (K : Block G B) : False := by
  letI : DecidableRel B.Adj := fun _ _ => Classical.propDecidable _
  have conn := K.connected hc
  have single := K.noCut
  have bound := fun (X : Finset (Fin m)) (h : X.Nonempty) => K.bound ht.1 h
  have cert := K.cert ht hc deg
  obtain ⟨w,hw⟩ := K.large
  haveI : Nontrivial (Fin m) := ⟨⟨w,K.r,hw⟩⟩
  obtain ⟨v,e⟩ := conn.preconnected.exists_adj_of_nontrivial K.r
  obtain ⟨A,sz,nr,_,tight,splitEq⟩ := cert K.r v e
  have two : 2 ≤ A.card := sz.resolve_left (fun h => nr (by simp [h.2]))
  have cost : K.cost A = 2 * A.card := by
    unfold Block.cost
    rw [erase_eq_of_notMem nr]
    split <;> omega
  rw [cost] at tight splitEq
  have size : 7 ≤ m := by
    obtain ⟨D,inst,g,_,eq⟩ := colors (B.deleteEdges {s(K.r,v)}) A
    letI := inst
    have l : ((Aᶜ).image g).card ≤ (Aᶜ).card := card_image_le
    rw [eq,card_compl,Fintype.card_fin] at l
    omega
  obtain ⟨D,inst,g,hg,eq⟩ := colors B A
  letI := inst
  rw [tight] at eq
  obtain ⟨x,hx,dx⟩ := highDegree conn single hg two eq
  have stars : ∀ y ∈ A, Star B y := by
    intro y hy
    have card := card_erase_add_one hy
    have l := bound (A.erase y) (card_pos.mp (by omega))
    have q : K.cost (A.erase y) ≤ 2 * (A.erase y).card := by
      unfold Block.cost
      have := card_le_card (erase_subset K.r (A.erase y))
      split <;> omega
    have t := restore hg hy
    apply starOfHits hg
    omega
  by_cases ho : K.out.Nonempty
  · refine h2 m size B K.r conn single ?_ ⟨x,fun h => nr (h ▸ hx),dx⟩ ⟨A,nr,two,stars⟩ ?_
    · intro X h
      simpa only [Block.cost,if_pos ho] using bound X h
    · intro a b ab
      obtain ⟨X,s,u,v',t,d⟩ := cert a b ab
      rw [Block.cost,if_pos ho] at t d
      exact ⟨X,s.imp (fun h => h.2) id,u,v',t,d⟩
  · refine h1 m size B conn single ?_ ⟨x,dx⟩ ⟨A,two,stars⟩ ?_
    · intro X h
      simpa only [Block.cost,if_neg ho] using bound X h
    · intro a b ab
      obtain ⟨X,s,u,v',t,d⟩ := cert a b ab
      rw [Block.cost,if_neg ho] at t d
      exact ⟨X,s.resolve_left (fun h => ho h.1),u,v',t,d⟩

end Helpers

theorem main : H1 → H2 → OMA.R_mo_210811_R1.H2 := by
  intro h1 h2
  refine ⟨1/2,by norm_num,le_rfl,?_⟩
  intro n hn G inst ht _ _
  have hn' : 2 ≤ n := by omega
  have hc := OMA.R_mo_210811_R1.connected_of_tough (n := n) (t := 1/2) (by omega) (by norm_num) ht.1
  by_contra no
  have deg := OMA.R_mo_210811_R1.degree_ge_two_of_connected_no_leaf hn' hc no
  obtain ⟨m,B,⟨K⟩⟩ := Block.build G hn'
  exact finish h1 h2 ht hc deg K

end OMA.R_mo_210811_R1_H2_R1
