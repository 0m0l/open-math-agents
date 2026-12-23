import OMAReductions.R_arxiv_2402_17255_R1

/-!
# Proof of Step H2 of arxiv-2402.17255 (Linear bounds on treewidth in terms of excluded planar minors)

-- Credit: @evstki

Proves `OMA.R_arxiv_2402_17255_R1.H2` following Proposition 5.3 of Gollin–Hendrey–Oum–Reed
(arXiv:2402.17255):
1. Vertex Menger's Theorem, Lemma 4.1, and Seymour–Thomas Bramble–Treewidth Duality
   (`Arxiv240217255.BrambleDuality`).
2. Subcubic Erdős–Pósa theorem (`Arxiv240217255.SubcubicEP`).
3. Birmelé–Bondy–Reed cycle-hitting lemma and prefix bramble splitting
   (`Arxiv240217255.CycleHitting`).
4. Inductive cycle-union minor extraction by bramble order and `OMA.solution` with `C₂ = 141`
   (`Arxiv240217255.Main`).
-/


-- ==================== BrambleDuality.lean ====================
/-!
# Brambles and disjoint paths

Vertex Menger, the subbramble linkage lemma of arXiv:2402.17255, and the hard
direction of Seymour and Thomas, *Graph Searching and a Min-Max Theorem for Tree-Width*.
-/

namespace Arxiv240217255.BrambleDuality

open Classical
section Order

/-- Two vertex sets touch in `G` if they intersect or have an edge between them. -/
def Touches {V : Type} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  (∃ v, v ∈ A ∧ v ∈ B) ∨ (∃ a ∈ A, ∃ b ∈ B, G.Adj a b)

/-- A bramble in `G` is a finite collection of nonempty connected vertex sets that pairwise touch. -/
structure Bramble {V : Type} (G : SimpleGraph V) where
  sets : Finset (Finset V)
  nonempty : ∀ B ∈ sets, B.Nonempty
  connected : ∀ B ∈ sets, (G.induce (B : Set V)).Connected
  touch : ∀ B₁ ∈ sets, ∀ B₂ ∈ sets, Touches G B₁ B₂

/-- `H` is a hitting set (cover) of bramble `B` if `H` intersects every set in `B`. -/
def IsHittingSet {V : Type} {G : SimpleGraph V} (B : Bramble G) (H : Finset V) : Prop :=
  ∀ S ∈ B.sets, ∃ v ∈ S, v ∈ H

/-- The order of a bramble is the minimum cardinality of a hitting set. -/
noncomputable def Bramble.order {V : Type} [Fintype V] {G : SimpleGraph V} (B : Bramble G) : ℕ :=
  Nat.find (⟨Fintype.card V, Finset.univ,
    fun S hS => let ⟨v, hv⟩ := B.nonempty S hS; ⟨v, hv, Finset.mem_univ v⟩,
    Finset.card_univ⟩ : ∃ n, ∃ H : Finset V, IsHittingSet B H ∧ H.card = n)

/-- Filter a bramble to a subbramble. -/
noncomputable def Bramble.filter {V : Type} {G : SimpleGraph V} (B : Bramble G)
    (P : Finset V → Prop) : Bramble G where
  sets := B.sets.filter P
  nonempty := fun S hS => B.nonempty S (Finset.mem_filter.mp hS).1
  connected := fun S hS => B.connected S (Finset.mem_filter.mp hS).1
  touch := fun S₁ h₁ S₂ h₂ => B.touch S₁ (Finset.mem_filter.mp h₁).1 S₂ (Finset.mem_filter.mp h₂).1

private theorem mem_filtered {V : Type} {G : SimpleGraph V} {B : Bramble G} {P : Finset V → Prop} {S : Finset V} :
    S ∈ (B.filter P).sets ↔ S ∈ B.sets ∧ P S := Finset.mem_filter

theorem Bramble.exists_min_hittingSet {V : Type} [Fintype V] {G : SimpleGraph V}
    (B : Bramble G) :
    ∃ H : Finset V, IsHittingSet B H ∧ H.card = B.order := by
  unfold Bramble.order
  exact Nat.find_spec (p := fun n => ∃ H, IsHittingSet B H ∧ H.card = n) (show ∃ n, ∃ H, IsHittingSet B H ∧ H.card = n from ⟨_, Finset.univ, fun S h => by obtain ⟨v,hv⟩ := B.nonempty S h; exact ⟨v,hv,Finset.mem_univ _⟩, rfl⟩)
theorem Bramble.le_order_iff {V : Type} [Fintype V] {G : SimpleGraph V}
    (B : Bramble G) (k : ℕ) :
    k ≤ B.order ↔ ∀ H : Finset V, IsHittingSet B H → k ≤ H.card := by
  constructor
  · intro h H hh
    unfold Bramble.order at h
    exact h.trans (Nat.find_min' _ ⟨H, hh, rfl⟩)
  · intro h
    obtain ⟨H, hh, he⟩ := B.exists_min_hittingSet
    exact he ▸ h H hh
theorem Bramble.order_mono {V : Type} [Fintype V] {G : SimpleGraph V}
    {B₁ B₂ : Bramble G} (h : B₁.sets ⊆ B₂.sets) :
    B₁.order ≤ B₂.order := by
  exact (B₂.le_order_iff _).mpr fun H hh =>
    (B₁.le_order_iff _).mp le_rfl H fun S hs => hh S (h hs)
theorem Bramble.order_le_add_of_subset_union {V : Type} [Fintype V] {G : SimpleGraph V}
    (B B₁ B₂ : Bramble G) (h : B.sets ⊆ B₁.sets ∪ B₂.sets) :
    B.order ≤ B₁.order + B₂.order := by
  obtain ⟨X, hx, ex⟩ := B₁.exists_min_hittingSet
  obtain ⟨Y, hy, ey⟩ := B₂.exists_min_hittingSet
  rw [← ex, ← ey]
  refine le_trans ((B.le_order_iff _).mp le_rfl (X ∪ Y) ?_) (Finset.card_union_le _ _)
  intro S hs
  rcases Finset.mem_union.mp (h hs) with h1 | h2
  · obtain ⟨v,hv,hm⟩ := hx S h1
    exact ⟨v,hv,Finset.mem_union_left _ hm⟩
  · obtain ⟨v,hv,hm⟩ := hy S h2
    exact ⟨v,hv,Finset.mem_union_right _ hm⟩
theorem Bramble.order_le_order_avoiding_add_card {V : Type} [Fintype V] {G : SimpleGraph V}
    (B : Bramble G) (S : Finset V) :
    B.order ≤ (B.filter (fun X => Disjoint X S)).order + S.card := by
  obtain ⟨X,hx,ex⟩ := (B.filter (fun T => Disjoint T S)).exists_min_hittingSet
  rw [← ex]
  refine le_trans ((B.le_order_iff _).mp le_rfl (X ∪ S) ?_) (Finset.card_union_le _ _)
  intro T ht
  by_cases hd : Disjoint T S
  · obtain ⟨v,hv,hm⟩ := hx T (mem_filtered.mpr ⟨ht,hd⟩)
    exact ⟨v,hv,Finset.mem_union_left _ hm⟩
  · obtain ⟨v,hv,hm⟩ := Finset.not_disjoint_iff.mp hd
    exact ⟨v,hv,Finset.mem_union_right _ hm⟩
theorem Bramble.order_hitting_insert_le {V : Type} [Fintype V] {G : SimpleGraph V}
    (B : Bramble G) (S : Finset V) (v : V) :
    (B.filter (fun X => (X ∩ insert v S).Nonempty)).order ≤
      (B.filter (fun X => (X ∩ S).Nonempty)).order + 1 := by
  obtain ⟨X,hx,ex⟩ := (B.filter (fun T => (T ∩ S).Nonempty)).exists_min_hittingSet
  rw [← ex]
  refine le_trans ((Bramble.le_order_iff _ _).mp le_rfl (insert v X) ?_)
    (Finset.card_insert_le _ _)
  intro T ht
  obtain ⟨hT,w,hw⟩ := mem_filtered.mp ht
  obtain ⟨htw,hm⟩ := Finset.mem_inter.mp hw
  rcases Finset.mem_insert.mp hm with rfl | hs
  · exact ⟨w,htw,Finset.mem_insert_self ..⟩
  obtain ⟨z,hz,h⟩ := hx T (mem_filtered.mpr ⟨hT,w,Finset.mem_inter.mpr ⟨htw,hs⟩⟩)
  exact ⟨z,hz,Finset.mem_insert_of_mem h⟩

end Order

open SimpleGraph SimpleGraph.Walk

variable {V : Type} {A B Y : Finset V} {R : V → V → Prop} {k : ℕ}

-- Every predicate closed under directed steps inside D propagates from A to B.
private def Link (R : V → V → Prop) (A B : Finset V) (D : V → Prop) :=
  ∀ P : V → Prop, (∀ a ∈ A, D a → P a) →
    (∀ a b, R a b → D a → D b → P a → P b) → ∃ b ∈ B, D b ∧ P b

private def Cut (R : V → V → Prop) (A B Y : Finset V) :=
  ¬ Link R A B (fun v => v ∉ Y)

private def Bound (R : V → V → Prop) (A B : Finset V) (k : ℕ) :=
  ∀ Y, Cut R A B Y → k ≤ Y.card

private def Pack (R : V → V → Prop) (A B : Finset V) (k : ℕ) :=
  ∃ D : Fin k → V → Prop, (∀ i, Link R A B (D i)) ∧
    ∀ i j x, D i x → D j x → i = j

private theorem flipLink {D : V → Prop} (h : Link R A B D) : Link (flip R) B A D := by
  intro P ha hs
  by_contra! hn
  obtain ⟨b,hb,hd,hp⟩ := h (fun x => ¬ P x) hn
    (fun a b e da db np p => np (hs b a e db da p))
  exact hp (ha b hb hd)

private theorem side {L : V → Prop} {x y : V} {S : V → V → Prop}
    (hb : Bound S A B k) (ha : ∀ a ∈ A, a ∉ Y → L a)
    (hz : ∀ b ∈ B, b ∉ Y → ¬ L b)
    (hs : ∀ a b, S a b → R a b ∨ (a = x ∧ b = y))
    (hc : ∀ a b, R a b → a ∉ Y → b ∉ Y → L a → L b) :
    Bound R A (insert x Y) k := by
  intro Z h
  apply hb Z
  intro l
  apply h
  intro P start step
  by_contra! hn
  have avoid : ∀ a, a ∉ Z → P a → a ∉ insert x Y :=
    fun a az pa m => hn a m az pa
  obtain ⟨b,bm,bz,pb,lb⟩ := l (fun a => P a ∧ L a) (by
    intro a am az
    have p := start a am az
    exact ⟨p, ha a am fun ay => avoid a az p (Finset.mem_insert_of_mem ay)⟩) (by
    rintro a b e az bz ⟨pa,la⟩
    rcases hs a b e with r | ⟨rfl,_⟩
    · have p := step a b r az bz pa
      exact ⟨p,hc a b r (fun ay => avoid a az pa (Finset.mem_insert_of_mem ay))
        (fun by' => avoid b bz p (Finset.mem_insert_of_mem by')) la⟩
    · exact (avoid a az pa (Finset.mem_insert_self ..)).elim)
  exact hz b bm (fun by' => avoid b bz pb (Finset.mem_insert_of_mem by')) lb

private def tip (Y : Finset V) (x : V) (i : Option ↥Y) : V :=
  i.elim x Subtype.val

private theorem halves {L : V → Prop} {x : V}
    (hx : x ∉ Y) (lx : L x) (ha : ∀ a ∈ A, a ∉ Y → L a)
    (hc : ∀ a b, R a b → a ∉ Y → b ∉ Y → L a → L b)
    (pk : Pack R A (insert x Y) k) (sz : (insert x Y).card ≤ k) :
    ∃ D : Option ↥Y → V → Prop,
      (∀ i, Link R A {tip Y x i} (D i)) ∧
      (∀ i j z, D i z → D j z → i = j) ∧
      ∀ i z, D i z → (L z ∧ z ∉ Y) ∨ ∃ h : z ∈ Y, i = some ⟨z,h⟩ := by
  obtain ⟨D,l,d⟩ := pk
  choose t ht dt _ using fun i => l i (fun _ => True) (by simp) (by simp)
  let f : Fin k → ↥(insert x Y) := fun i => ⟨t i,ht i⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq : t i = t j := congrArg Subtype.val e
    exact d i j (t i) (dt i) (eq.symm ▸ dt j)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective f inj) (by simpa using sz)⟩).2
  have mt (i : Option ↥Y) : tip Y x i ∈ insert x Y := by
    cases i with
    | none => exact Finset.mem_insert_self ..
    | some a => exact Finset.mem_insert_of_mem a.property
  choose g hg using fun i => sur ⟨_,mt i⟩
  have eq (i) : t (g i) = tip Y x i := congrArg Subtype.val (hg i)
  have unique (i) (z) (dz : D (g i) z) (m : z ∈ insert x Y) : z = tip Y x i := by
    obtain ⟨j,hj⟩ := sur ⟨z,m⟩
    have e : t j = z := congrArg Subtype.val hj
    have ji := d j (g i) z (e ▸ dt j) dz
    exact e.symm.trans ((congrArg t ji).trans (eq i))
  let Q := fun i z => (L z ∧ z ∉ Y) ∨ z = tip Y x i
  refine ⟨fun i z => D (g i) z ∧ Q i z, ?_, ?_, ?_⟩
  · intro i P start step
    by_contra hn
    obtain ⟨b,bm,db,qb,pb⟩ := l (g i) (fun z => Q i z ∧ P z) (by
      intro a am da
      have q : Q i a := by
        by_cases h : a ∈ Y
        · exact .inr (unique i a da (Finset.mem_insert_of_mem h))
        exact .inl ⟨ha a am h,h⟩
      exact ⟨q,start a am ⟨da,q⟩⟩) (by
      rintro a b r da db ⟨qa,pa⟩
      by_cases endA : a = tip Y x i
      · -- stop propagation once the target has been reached
        exact (hn ⟨a,Finset.mem_singleton.mpr endA,⟨da,qa⟩,pa⟩).elim
      have q : Q i b := by
        by_cases h : b ∈ Y
        · exact .inr (unique i b db (Finset.mem_insert_of_mem h))
        have aL := Or.resolve_right qa endA
        exact .inl ⟨hc a b r aL.2 h aL.1,h⟩
      exact ⟨q,step a b r ⟨da,qa⟩ ⟨db,q⟩ pa⟩)
    exact hn ⟨b,Finset.mem_singleton.mpr (unique i b db bm),⟨db,qb⟩,pb⟩
  · intro i j z hi hj
    have e : tip Y x i = tip Y x j :=
      (eq i).symm.trans ((congrArg t (d _ _ z hi.1 hj.1)).trans (eq j))
    cases i <;> cases j <;> simp [tip] at e ⊢
    · exact (hx (e.symm ▸ ‹↥Y›.property)).elim
    · exact (hx (e ▸ ‹↥Y›.property)).elim
    · exact e
  · rintro i z ⟨_,h|rfl⟩
    · exact .inl h
    cases i with
    | none => exact .inl ⟨lx,hx⟩
    | some a => exact .inr ⟨a.property,rfl⟩

-- Delete one ordered edge. A new small cut gives two linkages indexed by the cut
-- vertices and one extra index for the deleted edge.
private theorem packing [Fintype V] (E : Finset (V × V))
    (h : Bound (fun a b => (a,b) ∈ E) A B k) : Pack (fun a b => (a,b) ∈ E) A B k := by
  induction E using Finset.strongInductionOn generalizing A B with
  | _ E ih =>
  rcases E.eq_empty_or_nonempty with rfl | ⟨⟨x,y⟩,he⟩
  · have sz := h (A ∩ B) (by
      intro l
      obtain ⟨b,bm,bn,ba⟩ := l (fun a => a ∈ A) (fun _ m _ => m) (by simp)
      exact bn (Finset.mem_inter.mpr ⟨ba,bm⟩))
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card ↥(A ∩ B) by simpa only [Fintype.card_fin,Fintype.card_coe] using sz)
    refine ⟨fun i a => a = (f i).val, ?_, ?_⟩
    · intro i P start _
      obtain ⟨a,b⟩ := Finset.mem_inter.mp (f i).property
      exact ⟨_,b,rfl,start _ a rfl⟩
    · exact fun i j _ hi hj => f.injective (Subtype.ext (hi.symm.trans hj))
  let R := fun a b => (a,b) ∈ E.erase (x,y)
  let S := fun a b => (a,b) ∈ E
  have sub : ∀ a b, R a b → S a b := fun _ _ e => Finset.mem_of_mem_erase e
  have split : ∀ a b, S a b → R a b ∨ (a = x ∧ b = y) := by
    intro a b e
    by_cases q : (a,b) = (x,y)
    · exact .inr (Prod.mk.inj q)
    exact .inl (Finset.mem_erase.mpr ⟨q,e⟩)
  by_cases ok : Bound R A B k
  · obtain ⟨D,l,d⟩ := ih _ (Finset.erase_ssubset he) ok
    exact ⟨D,fun i P st s => l i P st fun a b r => s a b (sub a b r),d⟩
  unfold Bound at ok
  push Not at ok
  obtain ⟨Y,cut,lt⟩ := ok
  unfold Cut Link at cut
  push Not at cut
  obtain ⟨L,ha,hc,hz⟩ := cut
  have cross : x ∉ Y ∧ y ∉ Y ∧ L x ∧ ¬ L y := by
    by_contra hn
    apply lt.not_ge (h Y ?_)
    intro l
    obtain ⟨b,bm,bn,bl⟩ := l L ha (by
      intro a b e an bn al
      rcases split a b e with r | ⟨rfl,rfl⟩
      · exact hc a b r an bn al
      exact byContradiction fun n => hn ⟨an,bn,al,n⟩)
    exact hz b bm bn bl
  obtain ⟨xn,yn,xl,yl⟩ := cross
  have left := side h ha hz split hc
  have rev : Bound (flip S) B A k := fun Z c => h Z fun l => c (flipLink l)
  have hr : ∀ a b, flip R a b → a ∉ Y → b ∉ Y → ¬ L a → ¬ L b :=
    fun a b r an bn na lb => na (hc b a r bn an lb)
  have right := side (x := y) (y := x) rev hz (fun a m n p => p (ha a m n))
    (fun a b e => (split b a e).imp id And.symm) hr
  have rb : Bound R (insert y Y) B k := fun Z c => right Z fun l => c (flipLink l)
  obtain ⟨D,ld,dd,sd⟩ := halves xn xl ha hc (ih _ (Finset.erase_ssubset he) left)
    ((Finset.card_insert_le ..).trans lt)
  obtain ⟨U,lu,du⟩ := ih _ (Finset.erase_ssubset he) rb
  obtain ⟨F,lf,df,sf⟩ := halves yn yl hz hr ⟨U,fun i => flipLink (lu i),du⟩
    ((Finset.card_insert_le ..).trans lt)
  have size := left (insert x Y) (by
    intro l
    obtain ⟨b,m,n,_⟩ := l (fun _ => True) (by simp) (by simp)
    exact n m)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (Option ↥Y) by
      simpa [Finset.card_insert_of_notMem xn] using size)
  have mixed (i j z) (a : D i z) (b : F j z) : i = j := by
    rcases sd i z a with ⟨l,n⟩ | ⟨m,rfl⟩ <;>
      rcases sf j z b with ⟨nl,nn⟩ | ⟨p,rfl⟩
    · contradiction
    · contradiction
    · contradiction
    · rfl
  refine ⟨fun i z => D (f i) z ∨ F (f i) z, ?_, ?_⟩
  · intro i; change Link S A B (fun z => D (f i) z ∨ F (f i) z); generalize f i = idx; intro P st s
    obtain ⟨a,ma,da,pa⟩ := ld idx P (fun z m d => st z m (.inl d))
      (fun a b r d e => s a b (sub a b r) (.inl d) (.inl e))
    rw [Finset.mem_singleton] at ma
    subst a
    obtain ⟨b,bm,fb,pb⟩ := flipLink (lf idx) P (by
      intro z m dz
      rw [Finset.mem_singleton] at m
      subst z
      cases idx
      · exact s x y he (.inl da) (.inr dz) pa
      · exact pa
      ) (fun a b r d e => s a b (sub a b r) (.inr d) (.inr e))
    exact ⟨b,bm,.inr fb,pb⟩
  · intro i j z a b
    apply f.injective
    rcases a with a|a <;> rcases b with b|b
    · exact dd _ _ z a b
    · exact mixed _ _ z a b
    · exact (mixed _ _ z b a).symm
    · exact df _ _ z a b

private theorem propagate {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {D P : V → Prop} (d : ∀ z ∈ p.support, D z)
    (s : ∀ a b, G.Adj a b → D a → D b → P a → P b) (h : P u) : P v := by
  induction p with
  | nil => exact h
  | cons e p ih =>
    rw [support_cons] at d
    exact ih (fun z m => d z (List.mem_cons_of_mem _ m))
      (s _ _ e (d _ List.mem_cons_self) (d _ (List.mem_cons_of_mem _ p.start_mem_support)) h)

private theorem extractPath {G : SimpleGraph V} {D : V → Prop} (l : Link G.Adj A B D) :
    ∃ a b, ∃ (p : G.Walk a b), a ∈ A ∧ b ∈ B ∧ p.IsPath ∧ (∀ z ∈ p.support, D z) ∧
      (∀ z ∈ p.support, z ∈ A → z = a) ∧ (∀ z ∈ p.support, z ∈ B → z = b) := by
  have ex : ∃ n, ∃ a b, ∃ (p : G.Walk a b), a ∈ A ∧ b ∈ B ∧
      (∀ z ∈ p.support, D z) ∧ p.length = n := by
    obtain ⟨b,hb,_,a,ha,p,hp⟩ := l (fun b => ∃ a ∈ A, ∃ p : G.Walk a b,
      ∀ z ∈ p.support, D z) (fun a m d => ⟨a,m,nil,by simpa⟩) (by
        rintro x y e _ dy ⟨a,m,p,hp⟩
        refine ⟨a,m,p.append e.toWalk,fun z hz => ?_⟩
        rcases (mem_support_append_iff ..).mp hz with h|h
        · exact hp z h
        simp at h
        rcases h with rfl|rfl
        · exact hp _ p.end_mem_support
        · exact dy)
    exact ⟨_,a,b,p,ha,hb,hp,rfl⟩
  obtain ⟨a,b,p,ha,hb,d,eq⟩ := Nat.find_spec ex
  have sub := p.support_bypass_subset_support
  refine ⟨a,b,p.bypass,ha,hb,p.bypass_isPath,fun z m => d z (sub m),?_,?_⟩
  · intro z m az
    have h := sub m
    have le := Nat.find_min' ex ⟨z,b,p.dropUntil z h,az,hb,
      fun t ht => d t (p.support_dropUntil_subset_support h ht),rfl⟩
    have sum := congrArg Walk.length (p.take_spec h)
    rw [length_append] at sum
    exact (eq_of_length_eq_zero (p := p.takeUntil z h) (by omega)).symm
  · intro z m bz
    have h := sub m
    have le := Nat.find_min' ex ⟨a,z,p.takeUntil z h,ha,bz,
      fun t ht => d t (p.support_takeUntil_subset_support h ht),rfl⟩
    have sum := congrArg Walk.length (p.take_spec h)
    rw [length_append] at sum
    exact eq_of_length_eq_zero (p := p.dropUntil z h) (by omega)
/-- Vertex Menger's Theorem (with internally-avoiding `A`-`B` paths). -/
theorem vertex_menger {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ)
    (hsep : ∀ X : Finset V,
      (∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, ∃ x ∈ p.support, x ∈ X) → k ≤ X.card) :
    ∃ (u v : Fin k → V) (p : ∀ i, G.Walk (u i) (v i)),
      (∀ i, u i ∈ A) ∧ (∀ i, v i ∈ B) ∧ (∀ i, (p i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ (p i).support → x ∉ (p j).support) ∧
      (∀ i, ∀ x ∈ (p i).support, x ∈ A → x = u i) ∧
      (∀ i, ∀ x ∈ (p i).support, x ∈ B → x = v i) := by
  have bound : Bound G.Adj A B k := by
    intro X c
    apply hsep
    intro a am b bm p
    by_contra! hn
    exact c fun P st s => ⟨b,bm,hn b p.end_mem_support,propagate p hn s
      (st a am (hn a p.start_mem_support))⟩
  let E := Finset.univ.filter (fun z : V × V => G.Adj z.1 z.2)
  have eq : (fun a b => (a,b) ∈ E) = G.Adj := by ext; simp [E]
  have pk := packing (A := A) (B := B) (k := k) E (eq.symm ▸ bound)
  rw [eq] at pk
  obtain ⟨D,l,d⟩ := pk
  choose u v p a b path sub sa sb using fun i => extractPath (l i)
  exact ⟨u,v,p,a,b,path,fun i j ne z m n => ne (d i j z (sub i z m) (sub j z n)),sa,sb⟩

private theorem spread {G : SimpleGraph V} {S : Finset V}
    (c : (G.induce (S : Set V)).Connected) {P : V → Prop}
    (s : ∀ a b, G.Adj a b → a ∈ S → b ∈ S → P a → P b)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (p : P a) : P b := by
  obtain ⟨w⟩ := c.preconnected ⟨a,ha⟩ ⟨b,hb⟩
  exact propagate w (P := fun z => P z.val) (D := fun _ => True) (by simp)
    (fun x y e _ _ => s _ _ e x.property y.property) p
/-- Lemma 4.1 of arXiv:2402.17255: disjoint paths between hitting sets of two subbrambles. -/
theorem exists_disjoint_paths_of_subbrambles {V : Type} [Fintype V] (G : SimpleGraph V)
    (B B₁ B₂ : Bramble G) (h₁ : B₁.sets ⊆ B.sets) (h₂ : B₂.sets ⊆ B.sets)
    (A₁ A₂ : Finset V) (hA₁ : IsHittingSet B₁ A₁) (hA₂ : IsHittingSet B₂ A₂)
    (k : ℕ) (hk₁ : k ≤ B₁.order) (hk₂ : k ≤ B₂.order) :
    ∃ (u v : Fin k → V) (p : ∀ i, G.Walk (u i) (v i)),
      (∀ i, u i ∈ A₁) ∧ (∀ i, v i ∈ A₂) ∧ (∀ i, (p i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ (p i).support → x ∉ (p j).support) ∧
      (∀ i, ∀ x ∈ (p i).support, x ∈ A₁ → x = u i) ∧
      (∀ i, ∀ x ∈ (p i).support, x ∈ A₂ → x = v i) := by
  apply vertex_menger
  intro X sep
  by_contra! lt
  have miss (D : Bramble G) (h : k ≤ D.order) :
      ∃ S ∈ D.sets, ∀ z ∈ S, z ∉ X := by
    by_contra! n
    exact lt.not_ge ((D.le_order_iff k).mp h X n)
  obtain ⟨S,hs,ds⟩ := miss B₁ hk₁
  obtain ⟨T,ht,dt⟩ := miss B₂ hk₂
  obtain ⟨a,as',am⟩ := hA₁ S hs
  obtain ⟨b,bt,bm⟩ := hA₂ T ht
  have l : Link G.Adj A₁ A₂ (fun z => z ∉ X) := by
    intro P st step
    have ps : ∀ z ∈ S, P z := fun _ hz => spread (B₁.connected S hs)
      (fun i j e hi hj => step i j e (ds i hi) (ds j hj)) as' hz (st a am (ds a as'))
    have pt : ∃ z ∈ T, P z := by
      rcases B.touch S (h₁ hs) T (h₂ ht) with ⟨z,m,n⟩ | ⟨z,m,w,n,e⟩
      · exact ⟨z,n,ps z m⟩
      exact ⟨w,n,step z w e (ds z m) (dt w n) (ps z m)⟩
    obtain ⟨z,m,p⟩ := pt
    exact ⟨b,bm,dt b bt,spread (B₂.connected T ht)
      (fun i j e hi hj => step i j e (dt i hi) (dt j hj)) m bt p⟩
  obtain ⟨u,v,p,hu,hv,_,avoid,_⟩ := extractPath l
  obtain ⟨z,m,n⟩ := sep u hu v hv p
  exact avoid z m n

-- Connectivity by propagation across edges, including the empty set.
private def Coh {I : Type} (r : I → I → Prop) (D : I → Prop) :=
  ∀ P : I → Prop, (∀ a b, r a b → D a → D b → (P a ↔ P b)) →
    ∀ a b, D a → D b → P a → P b

private theorem induced {I : Type} {G : SimpleGraph I} {D : I → Prop}
    (ne : ∃ i, D i) (h : Coh G.Adj D) : (G.induce {i | D i}).Connected := by
  obtain ⟨i,m⟩ := ne
  let inst : Nonempty ↥({i | D i} : Set I) := ⟨⟨i,m⟩⟩
  refine ⟨?_⟩
  intro a b
  let T := G.induce {i | D i}
  let P := fun j => ∃ hj : D j, T.Reachable a ⟨j,hj⟩
  have s (u v) (e : G.Adj u v) (hu : D u) (hv : D v) : P u → P v := by
    rintro ⟨_,p⟩
    exact ⟨hv,p.trans (Adj.reachable (G := T) (u := ⟨u,hu⟩) (v := ⟨v,hv⟩) e)⟩
  exact (h P (fun u v e m n => ⟨s u v e m n,s v u e.symm n m⟩)
    a b a.property b.property ⟨a.property,Reachable.refl _⟩).choose_spec

private structure Frame where
  I : Type
  r : I → I → Prop
  all : Coh r (fun _ => True)
  bridge : ∀ a b, r a b → ∃ P : I → Prop, P a ∧ ¬ P b ∧
    ∀ u v, r u v → ¬ (P u ↔ P v) → u = a ∧ v = b

private inductive Join {J : Type} (T : J → Frame) (root : ∀ j, (T j).I) :
    Option (Σ j, (T j).I) → Option (Σ j, (T j).I) → Prop
  | stem (j) : Join T root none (some ⟨j,root j⟩)
  | branch (j a b) : (T j).r a b → Join T root (some ⟨j,a⟩) (some ⟨j,b⟩)

private def joinFrame {J : Type} (T : J → Frame) (root : ∀ j, (T j).I) : Frame where
  I := Option (Σ j, (T j).I)
  r := Join T root
  all := by
    intro P h a b _ _
    have eq (z) : P none ↔ P z := by
      rcases z with _ | ⟨j,t⟩
      · rfl
      refine (h _ _ (.stem j) trivial trivial).trans ?_
      have c := (T j).all (fun u => P (some ⟨j,u⟩))
        (fun u v e _ _ => h _ _ (.branch j u v e) trivial trivial)
      exact ⟨c _ _ trivial trivial,c _ _ trivial trivial⟩
    exact (eq b).mp ∘ (eq a).mpr
  bridge := by
    intro a b e
    cases e with
    | stem j =>
      refine ⟨fun z => ∀ s, z = some s → s.1 ≠ j,by simp,by simp,?_⟩
      intro u v r n
      cases r with
      | stem i =>
        by_cases h : i = j
        · subst i; exact ⟨rfl,rfl⟩
        simp [h] at n
      | branch => simp at n
    | branch j a b r =>
      obtain ⟨P,pa,pb,h⟩ := (T j).bridge a b r
      let Q : Option (Σ i, (T i).I) → Prop
        | none => P (root j)
        | some ⟨i,t⟩ => if e : i = j then P (e ▸ t) else P (root j)
      refine ⟨Q,by simpa [Q],by simpa [Q],?_⟩
      intro u v r' n
      cases r' with
      | stem i =>
        by_cases m : i = j
        · subst i; simp [Q] at n
        simp [Q,m] at n
      | branch i x y d =>
        by_cases m : i = j
        · subst i
          obtain ⟨rfl,rfl⟩ := h x y d (by simpa [Q] using n)
          exact ⟨rfl,rfl⟩
        simp [Q,m] at n

private theorem Frame.tree (T : Frame) [Nonempty T.I] : (fromRel T.r).IsTree := by
  let G := fromRel T.r
  constructor
  · refine ⟨?_⟩
    intro a b
    apply T.all (G.Reachable a) _ a b trivial trivial (Reachable.refl _)
    intro x y e _ _
    by_cases h : x = y
    · rw [h]
    have r : G.Reachable x y := Adj.reachable ((fromRel_adj ..).mpr ⟨h,.inl e⟩)
    exact ⟨fun p => p.trans r,fun p => p.trans r.symm⟩
  apply isAcyclic_iff_forall_isBridge.mpr
  have br (a b) (e : T.r a b) : G.IsBridge s(a,b) := by
    obtain ⟨P,pa,pb,h⟩ := T.bridge a b e
    rw [isBridge_iff]
    rintro ⟨p⟩
    apply pb
    refine propagate p (D := fun _ => True) (by simp) ?_ pa
    intro u v d _ _ pu
    obtain ⟨uv,ne⟩ := deleteEdges_adj.mp d
    by_contra nv
    apply ne
    rcases ((fromRel_adj ..).mp uv).2 with r|r
    · obtain ⟨rfl,rfl⟩ := h u v r (fun q => nv (q.mp pu))
      rfl
    · obtain ⟨rfl,rfl⟩ := h v u r (fun q => nv (q.mpr pu))
      exact Sym2.eq_swap
  rintro ⟨a,b⟩ e
  rcases ((fromRel_adj ..).mp e).2 with r|r
  · exact br a b r
  change G.IsBridge s(a,b)
  rw [Sym2.eq_swap]
  exact br b a r

variable {G : SimpleGraph V} {w : ℕ}

private def Near (G : SimpleGraph V) (x y : V) := x = y ∨ G.Adj x y

private theorem ns {x y : V} (h : Near G x y) : Near G y x :=
  h.imp Eq.symm Adj.symm

private def Far (G : SimpleGraph V) (F : V → Prop) (S : Finset V) :=
  ∀ x y, F x → y ∈ S → ¬ Near G x y

-- At each node, free vertices occur only there. All other vertices count toward w.
-- Good requires each nonempty free set to miss a bramble member and its neighbors.
private structure Model (G : SimpleGraph V) (w : ℕ) (D : V → Prop) where
  T : Frame
  root : T.I
  bag : T.I → V → Prop
  free : T.I → V → Prop
  cover : ∀ x y, D x → D y → Near G x y → ∃ t, bag t x ∧ bag t y
  coh : ∀ x, Coh T.r (fun t => bag t x)
  dom : ∀ t x, bag t x → D x
  own : ∀ t x, free t x → bag t x
  uniq : ∀ t u x, free t x → bag u x → t = u
  small : ∀ t, ∃ U : Finset V, U.card ≤ w ∧ ∀ x, bag t x → ¬ free t x → x ∈ U

private def Good {D : V → Prop} (M : Model G w D) (B : Bramble G) :=
  ∀ t, (∃ x, M.free t x) → ∃ S ∈ B.sets, Far G (M.free t) S

private def Zone (G : SimpleGraph V) (X C : Finset V) (v : V) :=
  v ∈ C ∨ (v ∈ X ∧ ∃ z ∈ C, Near G v z)

private structure Piece (G : SimpleGraph V) (X : Finset V) where
  C : Finset V
  ne : C.Nonempty
  conn : (G.induce (C : Set V)).Connected
  out : ∀ x ∈ C, x ∉ X
  closed : ∀ a b, a ∈ C → Near G a b → b ∉ X → b ∈ C

variable {X : Finset V}

private theorem pieceEq {i j : Piece G X} {x} (a : x ∈ i.C) (b : x ∈ j.C) : i = j := by
  have sub (u v : Piece G X) (m : x ∈ u.C) (n : x ∈ v.C) : u.C ⊆ v.C := by
    intro z h
    exact spread (P := fun y => y ∈ v.C) u.conn
      (fun p q e _ mq mp => v.closed p q mp (.inr e) (u.out q mq)) m h n
  have e := Finset.Subset.antisymm (sub i j a b) (sub j i b a)
  cases i; cases j; congr

private theorem pieces [Fintype V] (G : SimpleGraph V) {x : V} (hx : x ∉ X) :
    ∃ i : Piece G X, x ∈ i.C := by
  let D := fun a => a ∉ X
  let H := G.induce {a | D a}
  let P := fun a => ∃ h : D a, H.Reachable ⟨x,hx⟩ ⟨a,h⟩
  let C := Finset.univ.filter P
  have mem (a) : a ∈ C ↔ P a := by simp [C]
  have m := (mem x).mpr ⟨hx,Reachable.refl _⟩
  have out (a) (h : a ∈ C) : a ∉ X := ((mem a).mp h).choose
  refine ⟨⟨C,⟨x,m⟩,?_,out,?_⟩,m⟩
  · apply induced (D := fun a => a ∈ C) ⟨x,m⟩
    intro Q step a b ma mb
    have go (y) (my : y ∈ C) (R : V → Prop)
        (s : ∀ u v, G.Adj u v → u ∈ C → v ∈ C → R u → R v) (rx : R x) : R y := by
      obtain ⟨hy,⟨p⟩⟩ := (mem y).mp my
      have h := propagate p (D := fun _ => True) (P := fun z => z.val ∈ C ∧ R z.val)
        (by simp) (by
          rintro u v e _ _ ⟨mu,ru⟩
          have r : H.Reachable ⟨x,hx⟩ u := ((mem u.val).mp mu).choose_spec
          have mv := (mem v.val).mpr ⟨v.property,r.trans e.reachable⟩
          exact ⟨mv,s _ _ e mu mv ru⟩) ⟨m,rx⟩
      exact h.2
    intro qa
    apply go b mb Q (fun u v e mu mv => (step u v e mu mv).mp)
    by_contra n
    exact go a ma (fun z => ¬ Q z) (fun u v e mu mv => mt (step u v e mu mv).mpr) n qa
  · intro a b ma e bn
    rcases e with rfl|e
    · exact ma
    obtain ⟨h,r⟩ := (mem a).mp ma
    exact (mem b).mpr ⟨bn,r.trans (Adj.reachable (G := H) (u := ⟨a,h⟩) (v := ⟨b,bn⟩) e)⟩

private def Ready (i : Piece G X) (B : Bramble G) (M : Model G w (Zone G X i.C)) :=
  Good M B ∧ (∀ t x, M.free t x → x ∈ i.C) ∧
  ∀ x, Zone G X i.C x → x ∈ X → M.bag M.root x

private theorem combine [Fintype V] (B : Bramble G) (sz : X.card ≤ w)
    (parts : ∀ i : Piece G X, ∃ M : Model G w (Zone G X i.C), Ready i B M) :
    ∃ M : Model G w (fun _ => True), Good M B := by
  choose M h using parts
  let T := joinFrame (fun i => (M i).T) (fun i => (M i).root)
  let bag : Option (Σ i, (M i).T.I) → V → Prop
    | none => fun x => x ∈ X
    | some ⟨i,t⟩ => (M i).bag t
  let free : Option (Σ i, (M i).T.I) → V → Prop
    | none => fun _ => False
    | some ⟨i,t⟩ => (M i).free t
  have inside (i) (t) (x) (m : (M i).bag t x) (n : x ∉ X) : x ∈ i.C :=
    ((M i).dom t x m).resolve_right fun q => n q.1
  refine ⟨⟨T,none,bag,free,?_,?_,fun _ _ _ => trivial,?_,?_,?_⟩,?_⟩
  · intro x y _ _ e
    have go (a b) (n : a ∉ X) (r : Near G a b) : ∃ t, bag t a ∧ bag t b := by
      obtain ⟨i,m⟩ := pieces G n
      have z : Zone G X i.C b := by
        by_cases q : b ∈ X
        · exact .inr ⟨q,a,m,ns r⟩
        exact .inl (i.closed a b m r q)
      obtain ⟨t,p⟩ := (M i).cover _ _ (.inl m) z r
      exact ⟨some ⟨i,t⟩,p⟩
    by_cases a : x ∈ X
    · by_cases b : y ∈ X
      · exact ⟨none,a,b⟩
      obtain ⟨t,p,q⟩ := go y x b (ns e)
      exact ⟨t,q,p⟩
    exact go x y a e
  · intro x P step a b ma mb
    have branch (i) := (M i).coh x (fun t => P (some ⟨i,t⟩))
      (fun u v r => step _ _ (Join.branch i u v r))
    by_cases m : x ∈ X
    · have eq (z) (mz : bag z x) : P none ↔ P z := by
        rcases z with _ | ⟨i,t⟩
        · rfl
        have root := (h i).2.2 x ((M i).dom t x mz) m
        exact (step _ _ (Join.stem i) m root).trans
          ⟨branch i _ _ root mz,branch i _ _ mz root⟩
      exact (eq b mb).mp ∘ (eq a ma).mpr
    rcases a with _|⟨i,t⟩
    · exact (m ma).elim
    rcases b with _|⟨j,u⟩
    · exact (m mb).elim
    have e := pieceEq (inside i t x ma m) (inside j u x mb m)
    subst j
    exact branch i _ _ ma mb
  · rintro (_|⟨i,t⟩) x m
    · contradiction
    exact (M i).own t x m
  · rintro (_|⟨i,t⟩) z x m n
    · contradiction
    have cx := (h i).2.1 t x m
    have nx := i.out x cx
    rcases z with _|⟨j,u⟩
    · exact (nx n).elim
    have e := pieceEq cx (inside j u x n nx)
    subst j
    rw [(M i).uniq t u x m n]
  · rintro (_|⟨i,t⟩)
    · exact ⟨X,sz,fun _ m _ => m⟩
    exact (M i).small t
  · rintro (_|⟨i,t⟩) ⟨x,m⟩
    · contradiction
    exact (h i).1 t ⟨x,m⟩

private theorem walkCoh {a b : V} (p : G.Walk a b) :
    Coh G.Adj (fun z => z ∈ p.support) := by
  intro P s u v hu hv
  have go (x) (m : x ∈ p.support) : P a ↔ P x := by
    have d := fun z (h : z ∈ (p.takeUntil x m).support) => p.support_takeUntil_subset_support m h
    exact ⟨propagate (p.takeUntil x m) (D := fun z => z ∈ p.support) d
      (fun i j e di dj => (s i j e di dj).mp),
      fun px => byContradiction fun n => propagate (p.takeUntil x m)
        (D := fun z => z ∈ p.support) (P := fun z => ¬ P z) d
        (fun i j e di dj => mt (s i j e di dj).mpr) n px⟩
  exact (go v hv).mp ∘ (go u hu).mpr

private theorem routes [Fintype V] (B : Bramble G) (hx : IsHittingSet B X)
    (sz : X.card = B.order) (i : Piece G X) (W : Finset V)
    (hw : IsHittingSet B W) (out : ∀ z ∈ W, z ∉ i.C) :
    ∃ D : V → V → Prop, (∀ x ∈ X, D x x) ∧
      (∀ x ∈ X, ∃ z ∈ W, D x z) ∧ (∀ x ∈ X, Coh G.Adj (D x)) ∧
      (∀ x ∈ X, ∀ z, D x z → z ∉ i.C) ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ z, D x z → D y z → x = y := by
  obtain ⟨u,v,p,a,b,path,d,first,_⟩ := exists_disjoint_paths_of_subbrambles G B B B
    (by rfl) (by rfl) X W hx hw B.order le_rfl le_rfl
  let f : Fin B.order → ↥X := fun j => ⟨u j,a j⟩
  have inj : Function.Injective f := by
    intro j l e
    have eq : u j = u l := congrArg Subtype.val e
    exact byContradiction fun n => d j l n _ (p j).start_mem_support
      (eq.symm ▸ (p l).start_mem_support)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [sz]⟩).2
  have ex (x) (m : x ∈ X) : ∃ j, u j = x := by
    obtain ⟨j,e⟩ := sur ⟨x,m⟩
    exact ⟨j,congrArg Subtype.val e⟩
  refine ⟨fun x z => ∃ j, u j = x ∧ z ∈ (p j).support,?_,?_,?_,?_,?_⟩
  · intro x m
    obtain ⟨j,rfl⟩ := ex x m
    exact ⟨j,rfl,(p j).start_mem_support⟩
  · intro x m
    obtain ⟨j,rfl⟩ := ex x m
    exact ⟨_,b j,j,rfl,(p j).end_mem_support⟩
  · intro x m
    obtain ⟨j,rfl⟩ := ex x m
    have eq : (fun z => ∃ l, u l = u j ∧ z ∈ (p l).support) =
        (fun z => z ∈ (p j).support) := by
      ext z
      constructor
      · rintro ⟨l,e,h⟩
        have hlj : l = j := inj (Subtype.ext e)
        subst l; exact h
      exact fun h => ⟨j,rfl,h⟩
    change Coh G.Adj (fun z => ∃ l, u l = u j ∧ z ∈ (p l).support)
    rw [eq]
    exact walkCoh _
  · rintro x _ z ⟨j,rfl,h⟩ cz
    have tailX (y) (m : y ∈ (p j).support) (n : y ≠ u j) : y ∉ X :=
      fun q => n (first j y m q)
    by_cases e : z = u j
    · exact i.out z cz (e.symm ▸ a j)
    have nd := (path j).support_nodup
    rw [← cons_tail_support] at nd h
    have no (t) (mt' : t ∈ (p j).tail.support) : t ∉ X := by
      have m : t ∈ (p j).support.tail := by
        rw [← (p j).support_tail_of_not_nil (by
          intro n
          have emp := nil_iff_support_eq.mp n
          simp [emp,e] at h)]
        exact mt'
      exact tailX t (by rw [← cons_tail_support]; exact List.mem_cons_of_mem _ m)
        (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ m))
    have hz : z ∈ (p j).tail.support := by
      rw [(p j).support_tail_of_not_nil (by
        intro n
        have emp := nil_iff_support_eq.mp n
        simp [emp,e] at h)]
      exact (List.mem_cons.mp h).resolve_left e
    apply out _ (b j)
    exact walkCoh (p j).tail (fun t => t ∈ i.C)
      (fun r t edge mr mt' => ⟨fun cr => i.closed r t cr (.inr edge) (no t mt'),
        fun ct => i.closed t r ct (.inr edge.symm) (no r mr)⟩)
      z _ hz (p j).tail.end_mem_support cz
  · rintro x _ y _ z ⟨j,rfl,m⟩ ⟨l,rfl,n⟩
    exact congrArg u (byContradiction fun ne => d j l ne z m n)

private theorem neighbor (M : Model G w (fun _ => True)) {t x y}
    (m : M.free t x) (e : Near G x y) : M.bag t y := by
  obtain ⟨u,a,b⟩ := M.cover x y trivial trivial e
  exact (M.uniq t u x m a).symm ▸ b

private theorem traceCoh (M : Model G w (fun _ => True)) {D : V → Prop}
    (c : Coh G.Adj D) : Coh M.T.r (fun t => ∃ z, D z ∧ M.bag t z) := by
  rintro P step a b ⟨x,dx,ax⟩ ⟨y,dy,by'⟩ pa
  let Q := fun z => ∀ t, M.bag t z → P t
  have move (z) (d : D z) (u) (m : M.bag u z) (p : P u) : Q z :=
    fun t n => M.coh z P (fun r s e h k => step r s e ⟨z,d,h⟩ ⟨z,d,k⟩) u t m n p
  apply c Q _ x y dx dy (move x dx a ax pa) b by'
  intro u v e du dv
  obtain ⟨t,m,n⟩ := M.cover u v trivial trivial (.inr e)
  exact ⟨fun q => move v dv t n (q t m),fun q => move u du t m (q t n)⟩

-- Restrict to the component and its boundary. Each boundary vertex follows its
-- path to the distinguished node. A path meeting a bag must meet its counted part,
-- since otherwise the entire path would be private to that node.
private theorem shift [Fintype V] (B : Bramble G) (hx : IsHittingSet B X)
    (sz : X.card = B.order) (i : Piece G X) (M : Model G w (fun _ => True))
    (ok : ∀ t, (∃ x, M.free t x) →
      Far G (M.free t) i.C ∨ ∃ S ∈ B.sets, Far G (M.free t) S)
    (bad : ¬ Good M B) :
    ∃ N : Model G w (Zone G X i.C), Ready i B N := by
  unfold Good at bad
  push Not at bad
  obtain ⟨r,ne,hit⟩ := bad
  have far := (ok r ne).resolve_right (by rintro ⟨s,m,h⟩; exact hit s m h)
  let W := Finset.univ.filter (fun y => ∃ x, M.free r x ∧ Near G x y)
  have mem (y) : y ∈ W ↔ ∃ x, M.free r x ∧ Near G x y := by simp [W]
  have hw : IsHittingSet B W := by
    intro S m
    by_contra! h
    exact hit S m fun x y f n e => h y n ((mem y).mpr ⟨x,f,e⟩)
  have out (z) (m : z ∈ W) : z ∉ i.C := by
    obtain ⟨x,f,e⟩ := (mem z).mp m
    exact fun n => far x z f n e
  obtain ⟨D,start,finish,conn,avoid,dis⟩ := routes B hx sz i W hw out
  let Z := Zone G X i.C
  let bag := fun t x => Z x ∧ (if x ∈ X then ∃ z, D x z ∧ M.bag t z else M.bag t x)
  let free := fun t x => x ∈ i.C ∧ M.free t x
  have keep (t x) (z : Z x) (m : M.bag t x) : bag t x := by
    refine ⟨z,?_⟩
    split
    · exact ⟨x,start x ‹_›,m⟩
    exact m
  have old (t x) (c : x ∈ i.C) (h : bag t x) : M.bag t x := by
    simpa [i.out x c] using h.2
  have pay (t x) (m : bag t x) (n : ¬ free t x) :
      ∃ z, M.bag t z ∧ ¬ M.free t z ∧
        ((x ∈ i.C ∧ z = x) ∨ (x ∈ X ∧ D x z)) := by
    rcases m.1 with c | ⟨mx,y,cy,e⟩
    · exact ⟨x,old t x c m,fun f => n ⟨c,f⟩,.inl ⟨c,rfl⟩⟩
    obtain ⟨z,dz,bz⟩ := (show ∃ z, D x z ∧ M.bag t z by simpa only [if_pos mx] using m.2)
    by_contra! hn
    have force (a) (da : D x a) (ba : M.bag t a) : M.free t a := by
      by_contra nf
      exact (hn a ba nf).2 mx da
    have all (a) (da : D x a) : M.free t a := by
      exact conn x mx (M.free t) (fun u v edge du dv =>
        ⟨fun f => force v dv (neighbor M f (.inr edge)),
         fun f => force u du (neighbor M f (.inr edge.symm))⟩)
        z a dz da (force z dz bz)
    obtain ⟨b,mb,db⟩ := finish x mx
    obtain ⟨a,fa,ab⟩ := (mem b).mp mb
    have eq := M.uniq t r b (all b db) (neighbor M fa ab)
    subst t
    exact far x y (all x (start x mx)) cy e
  refine ⟨⟨M.T,r,bag,free,?_,?_,fun _ _ h => h.1,?_,?_,?_⟩,?_,fun _ _ h => h.1,?_⟩
  · intro x y a b e
    obtain ⟨t,p,q⟩ := M.cover x y trivial trivial e
    exact ⟨t,keep t x a p,keep t y b q⟩
  · intro x P step a b ma mb
    by_cases h : x ∈ X
    · have eq (t) : bag t x ↔ ∃ z, D x z ∧ M.bag t z := by simp [bag,h,ma.1]
      exact traceCoh M (conn x h) P
        (fun u v e p q => step u v e ((eq u).mpr p) ((eq v).mpr q))
        a b ((eq a).mp ma) ((eq b).mp mb)
    have c := ma.1.resolve_right (fun p => h p.1)
    exact M.coh x P (fun u v e p q => step u v e (keep u x ma.1 p) (keep v x ma.1 q))
      a b (old a x c ma) (old b x c mb)
  · exact fun t x h => keep t x (.inl h.1) (M.own t x h.2)
  · exact fun t u x h m => M.uniq t u x h.2 (old u x h.1 m)
  · intro t
    obtain ⟨U,szU,hu⟩ := M.small t
    let L := Finset.univ.filter (fun x => bag t x ∧ ¬ free t x)
    have memL (x) : x ∈ L ↔ bag t x ∧ ¬ free t x := by simp [L]
    refine ⟨L,le_trans ?_ szU,fun x m n => (memL x).mpr ⟨m,n⟩⟩
    have ex (x : ↥L) := pay t x.val ((memL _).mp x.property).1 ((memL _).mp x.property).2
    choose f bf nf rel using ex
    let g : ↥L → ↥U := fun x => ⟨f x,hu _ (bf x) (nf x)⟩
    have inj : Function.Injective g := by
      intro x y e
      have eq : f x = f y := congrArg Subtype.val e
      apply Subtype.ext
      have ry := rel y
      rw [← eq] at ry
      rcases rel x with ⟨cx,ex'⟩|⟨mx,dx⟩ <;> rcases ry with ⟨cy,ey⟩|⟨my,dy⟩
      · exact ex'.symm.trans ey
      · exact (avoid _ my _ dy (ex'.symm ▸ cx)).elim
      · exact (avoid _ mx _ dx (ey.symm ▸ cy)).elim
      · exact dis _ mx _ my _ dx dy
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
  · rintro t ⟨x,c,f⟩
    rcases ok t ⟨x,f⟩ with no|⟨S,m,h⟩
    · exact (no x x f c (.inl rfl)).elim
    exact ⟨S,m,fun a b p => h a b p.2⟩
  · intro x z m
    obtain ⟨b,mb,db⟩ := finish x m
    obtain ⟨a,fa,e⟩ := (mem b).mp mb
    exact ⟨z,by rw [if_pos m]; exact ⟨b,db,neighbor M fa e⟩⟩

private theorem touchSwap {S T : Finset V} (h : Touches G S T) : Touches G T S := by
  rcases h with ⟨x,a,b⟩|⟨x,a,y,b,e⟩
  · exact .inl ⟨x,b,a⟩
  exact .inr ⟨y,b,x,a,e.symm⟩

private theorem easy (B : Bramble G) (sz : X.card ≤ w) (i : Piece G X)
    (S : Finset V) (m : S ∈ B.sets) (n : ¬ Touches G i.C S) :
    ∃ M : Model G w (Zone G X i.C), Ready i B M := by
  let T : Frame := ⟨Unit,fun _ _ => False,by
    intro P _ a b _ _
    rw [Subsingleton.elim a b]
    exact id,by simp⟩
  refine ⟨⟨T,(),fun _ => Zone G X i.C,fun _ x => x ∈ i.C,
    fun _ _ a b _ => ⟨(),a,b⟩,?_,fun _ _ h => h,fun _ _ h => .inl h,
    fun _ _ _ _ _ => Subsingleton.elim (α := Unit) _ _,?_⟩,?_,fun _ _ h => h,fun _ h _ => h⟩
  · intro x P _ a b _ _
    have eq : a = b := Subsingleton.elim (α := Unit) _ _
    rw [eq]; exact id
  · exact fun _ => ⟨X,sz,fun _ h q => (h.resolve_left q).1⟩
  · intro t _
    refine ⟨S,m,?_⟩
    rintro a b ca sb (rfl|e)
    · exact n (.inl ⟨a,ca,sb⟩)
    exact n (.inr ⟨a,ca,b,sb,e⟩)

-- Induct on the number of sets still available to extend the bramble.
private theorem goodModel [Fintype V] (bound : ∀ B : Bramble G, B.order ≤ w)
    (B : Bramble G) : ∃ M : Model G w (fun _ => True), Good M B := by
  by_contra fail
  obtain ⟨X,hx,sz⟩ := B.exists_min_hittingSet
  have sm := sz.trans_le (bound B)
  apply fail
  apply combine B sm
  intro i
  by_cases touch : ∀ S ∈ B.sets, Touches G i.C S
  · have fresh : i.C ∉ B.sets := by
      intro h
      obtain ⟨x,m,n⟩ := hx i.C h
      exact i.out x m n
    let B' : Bramble G := {
      sets := insert i.C B.sets
      nonempty := by
        intro S m
        rcases Finset.mem_insert.mp m with rfl|h
        · exact i.ne
        exact B.nonempty S h
      connected := by
        intro S m
        rcases Finset.mem_insert.mp m with rfl|h
        · exact i.conn
        exact B.connected S h
      touch := by
        intro S m T n
        rcases Finset.mem_insert.mp m with rfl|h <;>
          rcases Finset.mem_insert.mp n with rfl|k
        · obtain ⟨x,mx⟩ := i.ne
          exact .inl ⟨x,mx,mx⟩
        · exact touch T k
        · exact touchSwap (touch S h)
        exact B.touch S h T k }
    obtain ⟨M,ok⟩ := goodModel bound B'
    refine shift B hx sz i M ?_ (fun h => fail ⟨M,h⟩)
    intro t h
    obtain ⟨S,m,f⟩ := ok t h
    rcases Finset.mem_insert.mp m with rfl|s
    · exact .inl f
    exact .inr ⟨S,s,f⟩
  push Not at touch
  obtain ⟨S,m,n⟩ := touch
  exact easy B sm i S m n
termination_by Fintype.card (Finset V) - B.sets.card
decreasing_by
  have le := Finset.card_le_univ B'.sets
  have eq : B'.sets.card = B.sets.card + 1 := Finset.card_insert_of_notMem fresh
  change Fintype.card (Finset V) - B'.sets.card < Fintype.card (Finset V) - B.sets.card
  rw [eq] at le ⊢
  omega

/-- Seymour–Thomas (1993) Bramble–Treewidth Duality Theorem (hard direction). -/
theorem hasTreewidthLE_of_bramble_order_le {m : ℕ} (G : SimpleGraph (Fin m)) (k : ℕ)
    (hB : ∀ B : Bramble G, B.order ≤ k + 1) :
    OMA.S_arxiv_2402_17255.HasTreewidthLE G k := by
  let B : Bramble G := ⟨∅,by simp,by simp,by simp⟩
  obtain ⟨M,h⟩ := goodModel hB B
  let inst : Nonempty M.T.I := ⟨M.root⟩
  let bag := fun t => Finset.univ.filter (M.bag t)
  have mem (t x) : x ∈ bag t ↔ M.bag t x := by simp [bag]
  have cover (x) : ∃ t, x ∈ bag t := by
    obtain ⟨t,a,_⟩ := M.cover x x trivial trivial (.inl rfl)
    exact ⟨t,(mem t x).mpr a⟩
  refine ⟨_,_,bag,M.T.tree,cover,?_,?_,?_⟩
  · intro x y e
    obtain ⟨t,a,b⟩ := M.cover x y trivial trivial (.inr e)
    exact ⟨t,(mem t x).mpr a,(mem t y).mpr b⟩
  · intro x
    apply induced (D := fun t => x ∈ bag t) (cover x)
    intro P step a b ma mb
    refine M.coh x P ?_ a b ((mem a x).mp ma) ((mem b x).mp mb)
    intro u v e p q
    by_cases eq : u = v
    · rw [eq]
    exact step u v ((fromRel_adj ..).mpr ⟨eq,.inl e⟩) ((mem u x).mpr p) ((mem v x).mpr q)
  · intro t
    obtain ⟨U,sz,sub⟩ := M.small t
    refine le_trans (Finset.card_le_card ?_) sz
    intro x m
    apply sub x ((mem t x).mp m)
    intro f
    obtain ⟨S,n,_⟩ := h t ⟨x,f⟩
    exact Finset.notMem_empty S n

end Arxiv240217255.BrambleDuality


-- ==================== SubcubicErdosPosa.lean ====================
/-!
# Cycle packing in subcubic graphs

For the reduction of arXiv:2402.17255, count paths by the number of degree-three
vertices they pass. Two different paths to the same endpoint give a short cycle
in this measure.
-/

namespace Arxiv240217255.SubcubicEP

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {m : ℕ} {G H : SimpleGraph (Fin m)} {S B : Finset (Fin m)}

private def cost (B : Finset (Fin m)) (l : List (Fin m)) :=
  (l.filter (fun x => x ∈ B)).length

private lemma cost_cons (x : Fin m) (l : List (Fin m)) :
    cost B (x :: l) = cost B l + if x ∈ B then 1 else 0 := by
  by_cases h : x ∈ B <;> simp [cost, h]

private lemma cost_mono {l t : List (Fin m)} (h : l.Sublist t) : cost B l ≤ cost B t :=
  (h.filter _).length_le

private lemma cost_tail (l : List (Fin m)) : cost B l.tail ≤ cost B l :=
  cost_mono (List.tail_sublist _)

private def OnSet (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) :=
  ∀ ⦃u v⦄, G.Adj u v → u ∈ S ∧ v ∈ S

private lemma grow {d : ℕ}
    (hs : OnSet G S)
    (hd : ∀ x ∈ S, G.degree x = 2 + if x ∈ B then 1 else 0)
    (hn : ∀ x (c : G.Walk x x), c.IsCycle → 2 * d + 2 < cost B c.support)
    {u v : Fin m} (p : G.Walk u v) (hp : p.IsPath) (hu : u ∈ S)
    (n : ℕ) (hw : cost B p.support.tail + n = d) :
    ∃ T : Finset (Fin m), T ⊆ B ∧ 2 ^ n ≤ T.card ∧
      ∀ x ∈ T, ∃ q : G.Walk x v, q.IsPath ∧ cost B q.support ≤ d + 1 ∧
        p.support <:+ q.support := by
  have he : cost B p.support = cost B p.support.tail + if u ∈ B then 1 else 0 := by
    cases p <;> exact cost_cons _ _
  have hb : cost B p.support ≤ d + 1 := by split at he <;> omega
  let A := (G.neighborFinset u).erase p.snd
  have ha : G.degree u ≤ A.card + 1 := by
    rw [← card_neighborFinset_eq_degree]
    by_cases h : p.snd ∈ G.neighborFinset u
    · unfold A
      rw [card_erase_of_mem h]
      omega
    · simp [A, erase_eq_of_notMem h]
  have step (i : ℕ) (hi : cost B p.support + i = d) (x : Fin m) (hx : x ∈ A) :
      ∃ T : Finset (Fin m), T ⊆ B ∧ 2 ^ i ≤ T.card ∧
        ∀ y ∈ T, ∃ q : G.Walk y v, q.IsPath ∧ cost B q.support ≤ d + 1 ∧
          (x :: p.support) <:+ q.support := by
    obtain ⟨hne, had⟩ := mem_erase.mp hx
    have h : G.Adj u x := by simpa using had
    have hnew : x ∉ p.support := by
      intro hx'
      have hc : ((p.takeUntil x hx').cons h.symm).IsCycle := by
        refine (cons_isCycle_iff ..).2 ⟨hp.takeUntil hx', fun hmem => hne ?_⟩
        apply hp.eq_snd_of_mem_edges
        rw [Sym2.eq_swap]
        exact p.edges_takeUntil_subset_edges hx' hmem
      have hh := hn _ _ hc
      rw [support_cons, cost_cons] at hh
      have hl : cost B (p.takeUntil x hx').support ≤ cost B p.support :=
        cost_mono (p.support_takeUntil_prefix_support hx').sublist
      split at hh <;> omega
    have hpath := (cons_isPath_iff h.symm p).2 ⟨hp, hnew⟩
    exact grow hs hd hn _ hpath (hs h).2 i (by simpa using hi)
  have hdeg := hd u hu
  by_cases h : u ∈ B
  · rw [if_pos h] at he hdeg
    cases n with
    | zero => exact ⟨{u}, singleton_subset_iff.mpr h, by simp,
        by simpa using (show ∃ q : G.Walk u v, q.IsPath ∧ cost B q.support ≤ d + 1 ∧
          p.support <:+ q.support from ⟨p, hp, hb, List.suffix_rfl⟩)⟩
    | succ i =>
      obtain ⟨a, ha', b, hb', hab⟩ := one_lt_card.mp (show 1 < A.card by omega)
      obtain ⟨T, ht, hct, pt⟩ := step i (by omega) a ha'
      obtain ⟨U, hu', hcu, pu⟩ := step i (by omega) b hb'
      have dis : Disjoint T U := by
        refine disjoint_left.mpr fun x xt xu => ?_
        obtain ⟨q, hq, cq, l, el⟩ := pt x xt
        obtain ⟨z, hz, cz, k, ek⟩ := pu x xu
        by_cases eq : q = z
        · subst z
          exact hab (List.cons.inj (List.append_inj_right' (el.trans ek.symm) rfl)).1
        obtain ⟨w, _, _, c, hc, hsub⟩ := hq.exists_isCycle_sublist_of_ne hz eq
        have hle := cost_mono (B := B) hsub
        have hr := cost_tail (B := B) z.support.reverse
        simp only [cost, List.filter_append, List.length_append, List.filter_reverse,
          List.length_reverse] at hle hr cq cz
        exact (hn w c hc).not_ge (by unfold cost; omega)
      refine ⟨T ∪ U, union_subset ht hu', ?_, fun x hx => ?_⟩
      · rw [card_union_of_disjoint dis, pow_succ]
        omega
      · rcases mem_union.mp hx with hx | hx
        · obtain ⟨q, hq, cq, sq⟩ := pt x hx
          exact ⟨q, hq, cq, (List.suffix_cons ..).trans sq⟩
        · obtain ⟨q, hq, cq, sq⟩ := pu x hx
          exact ⟨q, hq, cq, (List.suffix_cons ..).trans sq⟩
  · rw [if_neg h] at he hdeg
    obtain ⟨a, ha'⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨T, ht, hct, pt⟩ := step n (by omega) a ha'
    refine ⟨T, ht, hct, fun x hx => ?_⟩
    obtain ⟨q, hq, cq, sq⟩ := pt x hx
    exact ⟨q, hq, cq, (List.suffix_cons ..).trans sq⟩
termination_by m - p.length
decreasing_by
  have hl := hpath.length_lt
  simp only [Fintype.card_fin, length_cons] at hl ⊢
  omega


private lemma edgeCard (G : SimpleGraph (Fin m)) (i j : Fintype G.edgeSet) :
    (@SimpleGraph.edgeFinset _ G i).card = (@SimpleGraph.edgeFinset _ G j).card := by
  rw [Subsingleton.elim i j]

private def delInc (H : SimpleGraph (Fin m)) (x : Fin m) : SimpleGraph (Fin m) :=
  H.deleteIncidenceSet x

private def delEdge (H : SimpleGraph (Fin m)) (e : Sym2 (Fin m)) : SimpleGraph (Fin m) :=
  H.deleteEdges (↑({e} : Finset _) : Set _)

private lemma trim {D : ℕ} (hs : OnSet G S) (hd : ∀ x ∈ S, G.degree x ≤ 3)
    (he : S.card + D ≤ G.edgeFinset.card) :
    ∃ (H : SimpleGraph (Fin m)) (T B : Finset (Fin m)), H ≤ G ∧ OnSet H T ∧
      H.edgeFinset.card = T.card + D ∧ B ⊆ T ∧ B.card = 2 * D ∧
      ∀ x ∈ T, H.degree x = 2 + if x ∈ B then 1 else 0 := by
  let P (n : ℕ) := ∃ (H : SimpleGraph (Fin m)) (T : Finset (Fin m)),
    H ≤ G ∧ T ⊆ S ∧ OnSet H T ∧ T.card + D ≤ H.edgeFinset.card ∧
      T.card + H.edgeFinset.card = n
  have hex : ∃ n, P n := ⟨_, G, S, le_rfl, Subset.rfl, hs, he, rfl⟩
  obtain ⟨H, T, hg, ht, hst, hE, hmin⟩ := Nat.find_spec hex
  have low (x) (hx : x ∈ T) : 2 ≤ H.degree x := by
    by_contra! h
    let J := delInc H x
    have hj : J.edgeFinset.card = H.edgeFinset.card - H.degree x :=
      (edgeCard (H.deleteIncidenceSet x) _ _).trans (H.card_edgeFinset_deleteIncidenceSet x)
    have hc := card_erase_of_mem hx
    have hjs : OnSet J (T.erase x) := by
      intro a b hab
      obtain ⟨ha, ax, bx⟩ := deleteIncidenceSet_adj.mp hab
      exact ⟨mem_erase.mpr ⟨ax, (hst ha).1⟩, mem_erase.mpr ⟨bx, (hst ha).2⟩⟩
    have hpos := card_pos.mpr ⟨x, hx⟩
    have bound : (T.erase x).card + D ≤ J.edgeFinset.card := by rw [hj]; omega
    have := Nat.find_min' hex (m := (T.erase x).card + J.edgeFinset.card)
      ⟨J, T.erase x, (H.deleteIncidenceSet_le x).trans hg,
        (erase_subset _ _).trans ht, hjs, bound, rfl⟩
    omega
  have eq : H.edgeFinset.card = T.card + D := by
    by_contra! h
    obtain ⟨e, he'⟩ := card_pos.mp (show 0 < H.edgeFinset.card by omega)
    let J := delEdge H e
    have hj : J.edgeFinset.card = H.edgeFinset.card - 1 := by
      calc J.edgeFinset.card
          = (@SimpleGraph.edgeFinset _ (H.deleteEdges (↑({e} : Finset _) : Set _)) _).card := edgeCard _ _ _
        _ = (H.edgeFinset \ {e}).card := by rw [edgeFinset_deleteEdges]
        _ = H.edgeFinset.card - 1 := by
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr he'), card_singleton]
    have jl : J ≤ H := H.deleteEdges_le _
    have bound : T.card + D ≤ J.edgeFinset.card := by rw [hj]; omega
    have := Nat.find_min' hex (m := T.card + J.edgeFinset.card)
      ⟨J, T, jl.trans hg, ht, fun _ _ hab => hst (jl hab), bound, rfl⟩
    omega
  let B := T.filter (fun x => H.degree x = 3)
  have deg (x) (hx : x ∈ T) : H.degree x = 2 + if x ∈ B then 1 else 0 := by
    have hu : H.degree x ≤ 3 := (degree_le_of_le hg).trans (hd x (ht hx))
    have hl := low x hx
    simp only [B, mem_filter, hx, true_and]
    split <;> omega
  refine ⟨H, T, B, hg, hst, eq, filter_subset .., ?_, deg⟩
  have sum : 2 * H.edgeFinset.card = T.card * 2 + B.card := by
    rw [← H.sum_degrees_eq_twice_card_edges,
      ← sum_subset (subset_univ T) (f := fun x => H.degree x) (by
        intro x _ hx
        by_contra! hh
        obtain ⟨y, hy⟩ := (H.degree_pos_iff_exists_adj x).mp (Nat.pos_of_ne_zero hh)
        exact hx (hst hy).1),
      sum_congr rfl deg, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter]
    have hf : T.filter (fun x => x ∈ B) = B := by
      ext x
      simp [B]
    simp [hf]
  omega


private lemma removeWalk {u v : Fin m} (p : G.Walk u v)
    (hd : ∀ x, G.degree x ≤ 2 + if x ∈ B then 1 else 0)
    (hl : H ≤ G) (hs : OnSet H S) (a : ℕ) (ha : H.degree u + 1 ≤ G.degree u + a) :
    ∃ (J : SimpleGraph (Fin m)) (T : Finset (Fin m)), J ≤ H ∧ OnSet J T ∧
      (∀ x ∈ p.support, x ∉ T) ∧
      H.edgeFinset.card + T.card ≤ J.edgeFinset.card + S.card + cost B p.support + a := by
  induction p generalizing H S a with
  | @nil u =>
    refine ⟨delInc H u, S.erase u, H.deleteIncidenceSet_le u, ?_, ?_, ?_⟩
    · intro x y h
      obtain ⟨hxy, hx, hy⟩ := deleteIncidenceSet_adj.mp h
      exact ⟨mem_erase.mpr ⟨hx, (hs hxy).1⟩, mem_erase.mpr ⟨hy, (hs hxy).2⟩⟩
    · simp
    · have hdi : (delInc H u).edgeFinset.card = H.edgeFinset.card - H.degree u :=
        (edgeCard (H.deleteIncidenceSet u) _ _).trans (H.card_edgeFinset_deleteIncidenceSet u)
      rw [hdi, support_nil, cost_cons]
      have := hd u
      by_cases h : u ∈ S
      · rw [card_erase_of_mem h]
        have := card_pos.mpr ⟨u, h⟩
        omega
      · have hz : H.degree u = 0 := by
          by_contra! hh
          obtain ⟨y, hy⟩ := (H.degree_pos_iff_exists_adj u).mp (Nat.pos_of_ne_zero hh)
          exact h (hs hy).1
        rw [erase_eq_of_notMem h]
        omega
  | @cons u w v h p ih =>
    let K := delInc H u
    have kl : K ≤ H := H.deleteIncidenceSet_le u
    have ks : OnSet K (S.erase u) := by
      intro x y h'
      obtain ⟨hxy, hx, hy⟩ := deleteIncidenceSet_adj.mp h'
      exact ⟨mem_erase.mpr ⟨hx, (hs hxy).1⟩, mem_erase.mpr ⟨hy, (hs hxy).2⟩⟩
    have drop : K.degree w + 1 ≤ G.degree w + 0 := by
      rw [add_zero, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      apply card_lt_card
      constructor
      · intro x hx
        simp only [mem_neighborFinset] at hx ⊢
        exact hl (kl hx)
      · intro sub
        have hx := sub ((G.mem_neighborFinset w u).mpr h.symm)
        exact (deleteIncidenceSet_adj.mp ((K.mem_neighborFinset w u).mp hx)).2.2 rfl
    obtain ⟨J, T, jl, js, jt, je⟩ := ih (kl.trans hl) ks 0 drop
    refine ⟨J, T.erase u, jl.trans kl, ?_, ?_, ?_⟩
    · intro x y h'
      have hm := ks (jl h')
      exact ⟨mem_erase.mpr ⟨(mem_erase.mp hm.1).1, (js h').1⟩,
        mem_erase.mpr ⟨(mem_erase.mp hm.2).1, (js h').2⟩⟩
    · intro x hx hx'
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (mem_erase.mp hx').1 rfl
      · exact jt x hx (mem_erase.mp hx').2
    · rw [support_cons, cost_cons]
      have hc : K.edgeFinset.card = H.edgeFinset.card - H.degree u :=
        (edgeCard (H.deleteIncidenceSet u) _ _).trans (H.card_edgeFinset_deleteIncidenceSet u)
      have ht : (T.erase u).card ≤ T.card := card_erase_le
      have := hd u
      by_cases hu : u ∈ S
      · rw [card_erase_of_mem hu] at je
        have := card_pos.mpr ⟨u, hu⟩
        omega
      · have hz : H.degree u = 0 := by
          by_contra! hh
          obtain ⟨y, hy⟩ := (H.degree_pos_iff_exists_adj u).mp (Nat.pos_of_ne_zero hh)
          exact hu (hs hy).1
        rw [erase_eq_of_notMem hu] at je
        omega


private lemma inside (hs : OnSet G S) {u v : Fin m} (p : G.Walk u v) (hu : u ∈ S) :
    ∀ x ∈ p.support, x ∈ S := by
  induction p with
  | nil => simpa using hu
  | cons h p ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · exact ih (hs h).2 x hx

private abbrev Loop (G : SimpleGraph (Fin m)) := Σ x, G.Walk x x

private lemma pack {M d : ℕ} (hm : 2 * d + 3 ≤ M) (k : ℕ)
    (hn : 2 * (k * M) < 2 ^ d)
    (hs : OnSet G S) (hd : ∀ x ∈ S, G.degree x ≤ 3)
    (he : S.card + k * M ≤ G.edgeFinset.card) :
    ∃ f : Fin k → Loop G, (∀ i, (f i).2.IsCycle) ∧
      ∀ i j, i ≠ j → ∀ x, x ∈ (f i).2.support → x ∉ (f j).2.support := by
  induction k generalizing G S with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨H, T, B, hg, ht, eq, bt, bc, deg⟩ := trim hs hd he
    have short : ∃ (x : Fin m) (c : H.Walk x x), c.IsCycle ∧ cost B c.support ≤ 2 * d + 2 := by
      by_contra! h
      obtain ⟨u, hu⟩ := card_pos.mp (show 0 < B.card by
        rw [bc, Nat.succ_mul k M]
        omega)
      obtain ⟨U, ub, hc, _⟩ := grow ht deg h (.nil : H.Walk u u) (by simp)
        (bt hu) d (by simp [cost])
      exact hn.not_ge ((hc.trans (card_le_card ub)).trans_eq bc)
    obtain ⟨u, c, hc, hw⟩ := short
    have hd' (x) : H.degree x ≤ 2 + if x ∈ B then 1 else 0 := by
      by_cases hx : x ∈ T
      · exact (deg x hx).le
      · have hz : H.degree x = 0 := by
          by_contra! hh
          obtain ⟨y, hy⟩ := (H.degree_pos_iff_exists_adj x).mp (Nat.pos_of_ne_zero hh)
          exact hx (ht hy).1
        omega
    obtain ⟨J, U, jl, js, avoid, je⟩ := removeWalk c hd' le_rfl ht 1 le_rfl
    have jg := jl.trans hg
    have jd (x) (_ : x ∈ U) : J.degree x ≤ 3 := by
      have hh : J.degree x ≤ H.degree x := degree_le_of_le jl
      have := hd' x
      split at this <;> omega
    rw [Nat.succ_mul k M] at eq hn
    obtain ⟨f, hf, dis⟩ := ih (by omega) js jd (by omega)
    let g : Fin k → Loop G := fun i => ⟨(f i).1, (f i).2.mapLe jg⟩
    let z : Loop G := ⟨u, c.mapLe hg⟩
    have sep (i : Fin k) (x) (hx : x ∈ z.2.support) (hy : x ∈ (g i).2.support) : False := by
      simp only [z, g, support_mapLe_eq_support] at hx hy
      apply avoid x hx
      have hu : (f i).1 ∈ U := (js ((f i).2.adj_snd (hf i).not_nil)).1
      exact inside js _ hu x hy
    refine ⟨Fin.cons (α := fun _ => Loop G) z g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hc.mapLe hg
      | succ i => exact (hf i).mapLe jg
    · intro i j hij x
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => exact sep j x
      | succ i =>
        cases j using Fin.cases with
        | zero => exact fun h₁ h₂ => sep i x h₂ h₁
        | succ j =>
          change x ∈ (g i).2.support → x ∉ (g j).2.support
          simp only [g, support_mapLe_eq_support]
          exact dis i j (fun h => hij (congrArg Fin.succ h)) x


private lemma expBound (L : ℕ) : 8 * L + 20 ≤ 2 ^ (2 * L + 5) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [show 2 * (L + 1) + 5 = 2 * L + 5 + 2 by omega, pow_add]
    omega

open Classical in
theorem exists_disjoint_cycles_subcubic_on {m : ℕ} (G : SimpleGraph (Fin m))
    (S : Finset (Fin m)) (r : ℕ) (hr : 2 ≤ r)
    (hsub : ∀ u v, G.Adj u v → u ∈ S ∧ v ∈ S)
    (hdeg : ∀ v ∈ S, G.degree v ≤ 3)
    (hedge : (S.card : ℝ) + 2 * (32 : ℝ) * (r : ℝ) * Real.log (r : ℝ) ≤ (G.edgeFinset.card : ℝ)) :
    ∃ (v : Fin r → Fin m) (c : ∀ i, G.Walk (v i) (v i)),
      (∀ i, (c i).IsCycle) ∧
      (∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support) := by
  let L := Nat.log 2 r
  let M := 8 * L + 20
  let d := 3 * L + 7
  have hn : 2 * (r * M) < 2 ^ d := by
    have hr' : r < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
    rw [show d = 1 + ((L + 1) + (2 * L + 5)) by unfold d; omega, pow_add, pow_one, pow_add]
    exact Nat.mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hr' (show 0 < M by unfold M; omega))
        (Nat.mul_le_mul_left _ (expBound L))) (by norm_num)
  have hl : (L : ℝ) * Real.log 2 ≤ Real.log r := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (Nat.pow_log_le_self 2 (show r ≠ 0 by omega)))
  have hr' : Real.log 2 ≤ Real.log r :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hr)
  have hm : (M : ℝ) ≤ 64 * Real.log r := by
    unfold M
    push_cast
    nlinarith [Real.log_two_gt_d9, mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]
  have he : S.card + r * M ≤ G.edgeFinset.card := by
    have h : (S.card : ℝ) + r * (M : ℝ) ≤ G.edgeFinset.card := by
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) r)]
    exact_mod_cast h
  obtain ⟨f, hf, dis⟩ := pack (show 2 * d + 3 ≤ M by unfold d M; omega) r hn
    (G := G) (S := S) (fun u v => hsub u v) hdeg he
  exact ⟨fun i => (f i).1, fun i => (f i).2, hf, dis⟩

open Classical in
theorem exists_disjoint_cycles_subcubic :
    ∃ c_star : ℕ, 1 ≤ c_star ∧
      ∀ r : ℕ, 2 ≤ r →
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
        (∀ v, G.degree v ≤ 3) →
        (m : ℝ) + 2 * (c_star : ℝ) * (r : ℝ) * Real.log (r : ℝ) ≤ (G.edgeFinset.card : ℝ) →
        ∃ (v : Fin r → Fin m) (c : ∀ i, G.Walk (v i) (v i)),
          (∀ i, (c i).IsCycle) ∧
          (∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support) := by
  refine ⟨32, by norm_num, fun r hr m G hd he => ?_⟩
  exact exists_disjoint_cycles_subcubic_on G univ r hr (by simp) (fun v _ => hd v)
    (by simpa using he)

end Arxiv240217255.SubcubicEP


-- ==================== CycleHitting.lean ====================
/-!
# Cycles and bramble hitting sets

Birmelé–Bondy–Reed (2007), Theorem 2.4, and the prefix argument for arXiv:2402.17255.
-/

namespace Arxiv240217255.CycleHitting

open Classical
open Arxiv240217255.BrambleDuality
open SimpleGraph SimpleGraph.Walk

private theorem intermediate (f : ℕ → ℕ) (zero : f 0 = 0) (k n : ℕ)
    (step : ∀ t < n, f (t + 1) ≤ f t + 1) (hk : k ≤ f n) :
    ∃ t ≤ n, f t = k := by
  induction n with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    by_cases h : k ≤ f n
    · obtain ⟨t, ht, e⟩ := ih (fun i hi => step i (by omega)) h
      exact ⟨t, by omega, e⟩
    have := step n (by omega)
    exact ⟨_, le_rfl, by omega⟩

/-- Some prefix hits a subbramble of any prescribed order up to the full order. -/
theorem exists_prefix_bramble_order_eq {V : Type} [Fintype V] {G : SimpleGraph V}
    (B : Bramble G) (L : List V) (hL : IsHittingSet B L.toFinset)
    (k : ℕ) (hk : k ≤ B.order) :
    ∃ t : ℕ, t ≤ L.length ∧
      (B.filter (fun X => (X ∩ (L.take t).toFinset).Nonempty)).order = k := by
  apply intermediate (fun t => (B.filter (fun X => (X ∩ (L.take t).toFinset).Nonempty)).order)
  · apply Nat.eq_zero_of_le_zero
    apply (Bramble.le_order_iff _ _).mp le_rfl ∅
    intro S h
    simp [Bramble.filter] at h
  · intro t ht
    have e : (L.take (t + 1)).toFinset = insert L[t] (L.take t).toFinset := by
      rw [List.take_succ_eq_append_getElem ht]
      ext x
      simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert, or_comm]
    rw [e]
    exact B.order_hitting_insert_le _ _
  · apply hk.trans
    apply Bramble.order_mono
    intro S hs
    obtain ⟨v, hv, hm⟩ := hL S hs
    simp only [Bramble.filter, Finset.mem_filter, List.take_length]
    exact ⟨hs, v, Finset.mem_inter.mpr ⟨hv, hm⟩⟩

variable {V : Type} {G : SimpleGraph V} {K : Finset V}

private def Boundary (G : SimpleGraph V) (K : Finset V) (a : V) :=
  a ∉ K ∧ ∃ x ∈ K, G.Adj a x

private def Covers (G : SimpleGraph V) (K : Finset V) (L : List V) :=
  ∀ a, Boundary G K a → a ∈ L

private def Frame (G : SimpleGraph V) (K : Finset V) :=
  ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ (∀ x ∈ p.support, x ∉ K) ∧ Covers G K p.support

private theorem along {a b : V} (p : G.Walk a b) {P : V → Prop}
    (s : ∀ x y, G.Adj x y → P x → P y) (h : P a) : P b := by
  induction p with
  | nil => exact h
  | cons e _ ih => exact ih (s _ _ e h)

private theorem inside {B : Bramble G} {S T : Finset V} (hs : S ∈ B.sets)
    (ht : T ∈ B.sets) (sub : S ⊆ K) (avoid : ∀ x ∈ T, ¬ Boundary G K x) :
    T ⊆ K := by
  have step (x y) (e : G.Adj x y) (hy : y ∈ T) (hx : x ∈ K) : y ∈ K :=
    by_contra fun n => avoid y hy ⟨n, x, hx, e.symm⟩
  have start : ∃ y ∈ T, y ∈ K := by
    rcases B.touch S hs T ht with ⟨y, m, n⟩ | ⟨x, m, y, n, e⟩
    · exact ⟨y, n, sub m⟩
    exact ⟨y, n, step x y e n (sub m)⟩
  obtain ⟨y, n, h⟩ := start
  intro z hz
  obtain ⟨p⟩ := (B.connected T ht).preconnected ⟨y,n⟩ ⟨z,hz⟩
  exact along p (P := fun i => i.val ∈ K) (fun _ j e => step _ _ e j.property) h


private theorem trim {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (out : ∀ x ∈ p.support, x ∉ K) (cov : Covers G K p.support)
    (ne : ∃ x, Boundary G K x) :
    ∃ c, ∃ q : G.Walk c b, Boundary G K c ∧ q.IsPath ∧
      (∀ x ∈ q.support, x ∉ K) ∧ Covers G K q.support := by
  induction p with
  | nil =>
    obtain ⟨x, hx⟩ := ne
    have := cov x hx
    simp at this
    subst x
    exact ⟨_, nil, hx, hp, out, cov⟩
  | @cons a u v e p ih =>
    by_cases h : Boundary G K a
    · exact ⟨_, cons e p, h, hp, out, cov⟩
    refine ih ((cons_isPath_iff _ _).mp hp).1
      (fun x hx => out x (by simp [hx])) ?_
    intro x hx
    have m := cov x hx
    rw [support_cons, List.mem_cons] at m
    exact m.resolve_left (fun eq => h (eq ▸ hx))

private theorem closePath {a b x y : V} (p : G.Walk a b) (hp : p.IsPath)
    (out : ∀ z ∈ p.support, z ∉ K) (hne : a ≠ b)
    (ex : G.Adj b x) (ey : G.Adj y a)
    (q : G.Walk x y) (hq : ∀ z ∈ q.support, z ∈ K) :
    ∃ c : G.Walk a a, c.IsCycle ∧ p.support ⊆ c.support ∧ x ∈ c.support := by
  let r := q.bypass
  have sub : ∀ z ∈ r.support, z ∈ K := fun z hz => hq z (q.support_bypass_subset_support hz)
  have ha := out a p.start_mem_support
  have hb := out b p.end_mem_support
  let d := cons ex (r.concat ey)
  have hd : d.IsPath := by
    refine (cons_isPath_iff ..).mpr ⟨(concat_isPath_iff _).mpr
      ⟨q.bypass_isPath, fun m => ha (sub a m)⟩, ?_⟩
    simp [support_concat, show b ∉ r.support from fun m => hb (sub b m), Ne.symm hne]
  refine ⟨p.append d, hp.isCycle_append hd ?_ (.inr ?_),
    fun _ m => (mem_support_append_iff ..).mpr (.inl m),
    (mem_support_append_iff ..).mpr (.inr (by simp [d, support_concat]))⟩
  · intro z hz hm
    simp only [d, support_cons, List.tail_cons, support_concat, List.mem_append,
      List.mem_singleton] at hm
    rcases hm with m | rfl
    · exact out z (List.mem_of_mem_tail hz) (sub z m)
    have nd := hp.support_nodup
    rw [← p.cons_tail_support, List.nodup_cons] at nd
    exact nd.1 hz
  · simp [d, length_concat]


private def Good (B : Bramble G) (K : Finset V) :=
  Frame G K ∧ ∃ S ∈ B.sets, S ⊆ K

private theorem joinInside {B : Bramble G} (good : Good B K)
    (least : ∀ C, Good B C → K.card ≤ C.card)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∈ K := by
  obtain ⟨⟨a,b,p,hp,out,cov⟩, S, hs, sub⟩ := good
  obtain ⟨s, ms⟩ := B.nonempty S hs
  let R := fun t => ∃ q : G.Walk s t, ∀ z ∈ q.support, z ∈ K
  have step (u v) (e : G.Adj u v) (m : v ∈ K) (r : R u) : R v := by
    obtain ⟨q,hq⟩ := r
    refine ⟨q.concat e, ?_⟩
    intro z hz
    rw [support_concat, List.mem_append, List.mem_singleton] at hz
    exact hz.elim (hq z) (fun h => h.symm ▸ m)
  let C := K.filter R
  have sc : S ⊆ C := by
    intro t mt
    obtain ⟨w⟩ := (B.connected S hs).preconnected ⟨s,ms⟩ ⟨t,mt⟩
    exact Finset.mem_filter.mpr ⟨sub mt, along w (P := fun i => R i.val)
      (fun _ j e => step _ _ e (sub j.property)) ⟨nil, by simpa using sub ms⟩⟩
  have ck : C ⊆ K := Finset.filter_subset _ _
  have gc : Good B C := by
    refine ⟨⟨a,b,p,hp,fun z hz h => out z hz (ck h), ?_⟩, S, hs, sc⟩
    rintro z ⟨n,u,m,e⟩
    exact cov z ⟨fun h => n (Finset.mem_filter.mpr
      ⟨h, step u z e.symm h (Finset.mem_filter.mp m).2⟩), u, ck m, e⟩
  have eq := Finset.eq_of_subset_of_card_le ck (least C gc)
  have allR (z) (m : z ∈ K) : R z := (Finset.mem_filter.mp (show z ∈ C from eq.symm ▸ m)).2
  obtain ⟨r,hr⟩ := allR x hx
  obtain ⟨q,hq⟩ := allR y hy
  refine ⟨r.reverse.append q, ?_⟩
  intro z hz
  rcases (mem_support_append_iff ..).mp hz with m | m
  · exact hr z (by simpa using m)
  exact hq z m

private theorem mustHit {B : Bramble G} (good : Good B K)
    (least : ∀ C, Good B C → K.card ≤ C.card)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (cov : Covers G K p.support)
    {x : V} (hx : x ∈ K) (m : x ∈ p.support) :
    IsHittingSet B p.support.toFinset := by
  intro T ht
  by_contra! miss
  obtain ⟨S,hs,sub⟩ := good.2
  let C := K \ p.support.toFinset
  have tc : T ⊆ C := by
    have tk := inside hs ht sub (fun z hz h => miss z hz (List.mem_toFinset.mpr (cov z h)))
    exact fun z hz => Finset.mem_sdiff.mpr ⟨tk hz, miss z hz⟩
  have gc : Good B C := by
    refine ⟨⟨a,b,p,hp,fun z hz h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hz),
      ?_⟩, T, ht, tc⟩
    rintro z ⟨n,u,h,e⟩
    by_cases zk : z ∈ K
    · by_contra nm
      exact n (Finset.mem_sdiff.mpr ⟨zk, fun t => nm (List.mem_toFinset.mp t)⟩)
    exact cov z ⟨zk, u, (Finset.mem_sdiff.mp h).1, e⟩
  have eq := Finset.eq_of_subset_of_card_le (show C ⊆ K from Finset.sdiff_subset) (least C gc)
  have xc : x ∈ C := eq.symm ▸ hx
  exact (Finset.mem_sdiff.mp xc).2 (List.mem_toFinset.mpr m)


/-- A bramble of order at least three has a cycle meeting every member. -/
theorem exists_cycle_hitting_bramble {V : Type} [Fintype V] (G : SimpleGraph V)
    (B : Bramble G) (hord : 3 ≤ B.order) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ IsHittingSet B c.support.toFinset := by
  have large := (B.le_order_iff _).mp hord
  have miss (H : Finset V) (h : H.card < 3) : ∃ T ∈ B.sets, ∀ z ∈ T, z ∉ H := by
    have n : ¬ IsHittingSet B H := fun hit => h.not_ge (large H hit)
    unfold IsHittingSet at n
    push Not at n
    exact n
  obtain ⟨T,ht,_⟩ := miss ∅ (by simp)
  obtain ⟨v,_⟩ := B.nonempty T ht
  obtain ⟨U,hu,avoid⟩ := miss {v} (by simp)
  let F := Finset.univ.filter (Good B)
  have init : (Finset.univ.erase v) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨v,v,nil,by simp,by simp,?_⟩, U, hu, ?_⟩
    · intro z hz
      simpa using hz.1
    · intro z hz
      simpa using avoid z hz
  obtain ⟨K,hK,minK⟩ := F.exists_min_image Finset.card ⟨_,init⟩
  have good : Good B K := (Finset.mem_filter.mp hK).2
  have least (C) (h : Good B C) := minK C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨⟨a,b,p,hp,out,cov⟩, S, hs, sub⟩ := id good
  have ne : ∃ z, Boundary G K z := by
    by_contra n
    obtain ⟨z,hz⟩ := B.nonempty S hs
    have hit := mustHit good least (nil : G.Walk z z) (by simp)
      (fun u h => (n ⟨u,h⟩).elim) (sub hz) (by simp)
    have := large _ hit
    simp at this
  obtain ⟨u,r,bu,hr,ro,rc⟩ := trim p hp out cov ne
  obtain ⟨w,t,bw,ht',to',tc⟩ := trim r.reverse hr.reverse
    (fun z hz => ro z (by simpa using hz)) (fun z h => by simpa using rc z h) ne
  obtain ⟨x,hx,ex⟩ := bu.2
  by_cases eq : w = u
  · subst w
    have e := (isPath_iff_nil.mp ht').eq_nil
    subst t
    have hit := mustHit good least (cons ex nil) (by simp [cons_isPath_iff, ex.ne])
      (fun z h => by simp [show z = u by simpa using tc z h]) hx (by simp)
    have h := large _ hit
    simp [ex.ne] at h
  obtain ⟨y,hy,ey⟩ := bw.2
  obtain ⟨q,hq⟩ := joinInside good least hx hy
  obtain ⟨c,hc,inc,m⟩ := closePath t ht' to' eq ex ey.symm q hq
  refine ⟨w,c,hc,?_⟩
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons e l =>
    have same (z) : z ∈ (cons e l).support ↔ z ∈ l.support := by
      rw [support_cons, List.mem_cons]
      exact or_iff_right_of_imp (fun h => h.symm ▸ l.end_mem_support)
    have hit := mustHit good least l ((cons_isCycle_iff ..).mp hc).1
      (fun z h => (same z).mp (inc (tc z h))) hx ((same x).mp m)
    intro A hA
    obtain ⟨z,hz,hm⟩ := hit A hA
    exact ⟨z,hz,List.mem_toFinset.mpr ((same z).mpr (List.mem_toFinset.mp hm))⟩

end Arxiv240217255.CycleHitting


-- ==================== CycleUnionMinor.lean ====================
/-! # Cycle union minors, after Proposition 5.3 of arXiv:2402.17255 -/

open SimpleGraph SimpleGraph.Walk OMA.S_arxiv_2402_17255
open scoped Classical
namespace Arxiv240217255.Main
open BrambleDuality CycleHitting
variable {V : Type} {G : SimpleGraph V}
private lemma model {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    {n : ℕ} (hn : 3 ≤ n) (hl : n ≤ p.length) :
    ∃ f : Fin n → Set V, (∀ i, (f i).Nonempty) ∧
      (∀ i, (G.induce (f i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
      (∀ i j : Fin n, (i.val + 1) % n = j.val → ∃ x ∈ f i, ∃ y ∈ f j, G.Adj x y) ∧
      ∀ i, ∀ x ∈ f i, x ∈ p.support := by
  let L := p.support.dropLast
  have len : L.length = p.length := by simp [L]
  have atIdx (k : ℕ) (hk : k < L.length) : L[k] = p.getVert k := by
    rw [getVert_eq_support_getElem p (by omega)]
    exact List.getElem_dropLast hk
  let f (i : Fin n) : Set V := {x | ∃ k, ∃ h : k < L.length,
    L[k] = x ∧ min k (n-1) = i.val}
  have mem (i : Fin n) : p.getVert i.val ∈ f i :=
    ⟨_, by omega, atIdx i.val _, min_eq_left (by omega)⟩
  refine ⟨f, fun i => ⟨_, mem i⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i.val = n-1
    · have eq : f i = {x | x ∈ L.drop (n-1)} := by
        ext x
        simp only [Set.mem_ofPred, List.mem_drop_iff_getElem]
        constructor
        · rintro ⟨k, hk, rfl, he⟩
          refine ⟨k-(n-1), by omega, ?_⟩
          exact (hp.nodup_dropLast_support.getElem_inj_iff).mpr (by omega)
        · rintro ⟨j, hj, rfl⟩
          exact ⟨n-1+j, by omega, rfl, by omega⟩
      have ne : L.drop (n-1) ≠ [] := by simp; omega
      have hc := (ofSupport _ ne (p.isChain_adj_support.dropLast.drop _)).connected_induce_support
      rw [support_ofSupport] at hc
      rw [eq]
      exact hc
    · have eq : f i = {p.getVert i.val} := by
        apply Set.eq_singleton_iff_unique_mem.mpr
        refine ⟨mem i, ?_⟩
        rintro _ ⟨k,hk,rfl,he⟩
        rw [atIdx, show k = i.val by omega]
      rw [eq]
      exact Connected.of_subsingleton
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨k,hk,rfl,e⟩ ⟨l,hl',he,e'⟩
    have := hp.nodup_dropLast_support.getElem_inj_iff.mp he
    exact hij (Fin.ext (by omega))
  · intro i j h
    by_cases a : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt a] at h
      exact ⟨_, mem i, _, mem j, h ▸ p.adj_getVert_succ (i := i.val) (by omega)⟩
    · rw [show i.val + 1 = n by omega, Nat.mod_self] at h
      refine ⟨_, ⟨p.length-1, by omega, atIdx _ _, by omega⟩, _, mem j, ?_⟩
      have e := p.adj_getVert_succ (i := p.length-1) (by omega)
      rw [show p.length-1+1 = p.length by omega, getVert_length] at e
      simpa [← h] using e
  · rintro i x ⟨k,hk,rfl,_⟩
    rw [atIdx]
    exact p.getVert_mem_support _

lemma isMinor_cycUnion_of_disjoint_cycles {W : Type} {G : SimpleGraph W}
    (r : ℕ) (ℓ : Fin r → ℕ) (hℓ : ∀ i, 3 ≤ ℓ i)
    (v : Fin r → W) (c : ∀ i, G.Walk (v i) (v i))
    (hcyc : ∀ i, (c i).IsCycle)
    (hlen : ∀ i, ℓ i ≤ (c i).length)
    (hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ (c i).support → x ∉ (c j).support) :
    IsMinor (cycUnion r ℓ) G := by
  choose f ne co di ad sub using fun i => model (hcyc i) (hℓ i) (hlen i)
  refine ⟨fun x => f x.1 x.2, fun x => ne _ _, fun x => co _ _, ?_, ?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    by_cases e : i = j
    · subst j
      exact di i a b (fun eq => h (by rw [eq]))
    exact Set.disjoint_left.mpr fun x hx hy => hdisj i j e x (sub i a x hx) (sub j b x hy)
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    rcases h.2 with ⟨(e : i = j), h⟩ | ⟨(e : j = i), h⟩
    · subst j
      exact ad i a b h
    · subst j
      obtain ⟨x,hx,y,hy,e⟩ := ad i b a h
      exact ⟨y,hy,x,hx,e.symm⟩

noncomputable def sBound (k : ℕ) : ℕ := ⌈2 * (32 : ℝ) * k * Real.log k⌉₊ + 2
noncomputable def gBound (r : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 r, 2 * (sBound k : ℝ)

private lemma gpos (r : ℕ) : 0 ≤ gBound r := by unfold gBound; positivity

private lemma gstep {r : ℕ} (hr : 1 ≤ r) :
    gBound (r+1) = gBound r + 2 * (sBound (r+1) : ℝ) := by
  have eq : Finset.Icc 2 (r+1) = insert (r+1) (Finset.Icc 2 r) := by
    ext; simp; omega
  unfold gBound
  rw [eq, Finset.sum_insert (by simp), add_comm]

private lemma budget {r : ℕ} (hr : 2 ≤ r) :
    gBound r + 1 ≤ 141 * (r : ℝ)^2 * Real.log r := by
  have h : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : 1/2 ≤ Real.log r :=
    le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) h)
  have hu : 1 ≤ (r : ℝ) * Real.log r := by nlinarith
  have hu' : 1 ≤ (r : ℝ)^2 * Real.log r := by nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (r : ℝ) * Real.log r by linarith)]
  have b : gBound r ≤ ∑ _k ∈ Finset.Icc 2 r, 134 * ((r : ℝ) * Real.log r) := by
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hk
    have ha : (2:ℝ) ≤ k := by exact_mod_cast a
    have hb : (k:ℝ) ≤ r := by exact_mod_cast b
    have hn := Real.log_nonneg (show (1:ℝ) ≤ k by linarith)
    have hm := mul_le_mul hb (Real.log_le_log (by linarith) hb) hn (by positivity)
    unfold sBound
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * (32:ℝ) * k * Real.log k by positivity)]
  rw [Finset.sum_const, nsmul_eq_mul] at b
  have hc : ((Finset.Icc 2 r).card : ℝ) ≤ r := by
    exact_mod_cast (show (Finset.Icc 2 r).card ≤ r by rw [Nat.card_Icc]; omega)
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 134 * ((r:ℝ) * Real.log r) by linarith)]

private def cut (G : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ D ∧ y ∉ D
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def restrictB (B : Bramble G) (D : Finset V)
    (h : ∀ X ∈ B.sets, Disjoint X D) : Bramble (cut G D) where
  sets := B.sets
  nonempty := B.nonempty
  connected X hx := by
    have eq : (cut G D).induce (X : Set V) = G.induce (X : Set V) := by
      ext x y
      exact ⟨fun e => e.1, fun e => ⟨e, Finset.disjoint_left.mp (h X hx) x.property,
        Finset.disjoint_left.mp (h X hx) y.property⟩⟩
    rw [eq]
    exact B.connected X hx
  touch X hx Y hy := by
    rcases B.touch X hx Y hy with a | ⟨x,a,y,b,e⟩
    · exact .inl a
    exact .inr ⟨x,a,y,b,e,Finset.disjoint_left.mp (h X hx) a,Finset.disjoint_left.mp (h Y hy) b⟩

private lemma restrictOrder [Fintype V] (B : Bramble G) (D : Finset V)
    (h : ∀ X ∈ B.sets, Disjoint X D) : B.order ≤ (restrictB B D h).order :=
  ((restrictB B D h).le_order_iff _).mpr ((B.le_order_iff _).mp le_rfl)

private lemma filt {B : Bramble G} {P : Finset V → Prop} {X : Finset V} :
    X ∈ (B.filter P).sets ↔ X ∈ B.sets ∧ P X :=
  @Finset.mem_filter _ P (fun _ => Classical.propDecidable _) _ _

private lemma split [Fintype V] (B : Bramble G) (L : List V) (hit : IsHittingSet B L.toFinset)
    (k : ℕ) (hk : k ≤ B.order) :
    ∃ (P R : List V) (A T : Bramble G), L = P ++ R ∧ k ≤ P.length ∧
      A.sets ⊆ B.sets ∧ T.sets ⊆ B.sets ∧ IsHittingSet A P.toFinset ∧
      IsHittingSet T R.toFinset ∧ A.order = k ∧ B.order ≤ k + T.order ∧
      ∀ X ∈ T.sets, Disjoint X P.toFinset := by
  obtain ⟨t,_,e⟩ := exists_prefix_bramble_order_eq B L hit k hk
  let P := (L.take t).toFinset
  let A := B.filter fun X => (X ∩ P).Nonempty
  let T := B.filter fun X => Disjoint X P
  have ha : IsHittingSet A P := by
    intro X hx
    obtain ⟨v,hv⟩ := (filt.mp hx).2
    exact ⟨v,Finset.mem_inter.mp hv⟩
  have bound := (A.le_order_iff k).mp (le_of_eq e.symm) P ha
  refine ⟨L.take t,L.drop t,A,T,(List.take_append_drop t L).symm,
    bound.trans (List.toFinset_card_le _), fun _ hx => (filt.mp hx).1, fun _ hx => (filt.mp hx).1,
    ha, ?_, e, ?_, fun _ hx => (filt.mp hx).2⟩
  · intro X hx
    obtain ⟨m,d⟩ := filt.mp hx
    obtain ⟨v,hv,hL⟩ := hit X m
    refine ⟨v,hv,?_⟩
    rw [← List.take_append_drop t L, List.toFinset_append] at hL
    exact (Finset.mem_union.mp hL).resolve_left (Finset.disjoint_left.mp d hv)
  · rw [← e]
    apply B.order_le_add_of_subset_union
    intro X hx
    by_cases h : Disjoint X P
    · exact Finset.mem_union_right _ (filt.mpr ⟨hx,h⟩)
    exact Finset.mem_union_left _ (filt.mpr ⟨hx, Finset.not_disjoint_iff_nonempty_inter.mp h⟩)


private lemma two {x : V} {c : G.Walk x x} (hc : c.IsCycle) {z : V} (hz : z ∈ c.support) :
    ∃ a b, a ≠ b ∧ G.Adj z a ∧ G.Adj z b ∧ a ∈ c.support ∧ b ∈ c.support := by
  obtain ⟨a,b,ne,e⟩ := Set.ncard_eq_two.mp (hc.ncard_neighborSet_toSubgraph_eq_two hz)
  have ha : c.toSubgraph.Adj z a := show a ∈ c.toSubgraph.neighborSet z by rw [e]; simp
  have hb : c.toSubgraph.Adj z b := show b ∈ c.toSubgraph.neighborSet z by rw [e]; simp
  exact ⟨a,b,ne,c.toSubgraph.adj_sub ha,c.toSubgraph.adj_sub hb,
    c.mem_verts_toSubgraph.mp ha.snd_mem,c.mem_verts_toSubgraph.mp hb.snd_mem⟩

private lemma sides {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i : ℕ} (hi : i ≤ p.length) {a : V} (h : p.toSubgraph.Adj (p.getVert i) a) :
    (0 < i ∧ a = p.getVert (i-1)) ∨ (i < p.length ∧ a = p.getVert (i+1)) := by
  obtain ⟨j,eq,hj⟩ := (p.toSubgraph_adj_iff).mp h
  rcases Sym2.eq_iff.mp eq with ⟨e,rfl⟩ | ⟨rfl,e⟩
  · have := hp.getVert_injOn (show j ≤ p.length by omega) hi e
    subst j
    exact .inr ⟨hj,rfl⟩
  · have := hp.getVert_injOn (show j+1 ≤ p.length by omega) hi e
    subst i
    exact .inl ⟨by omega,rfl⟩

private def Double (R : V → V → Prop) (T : Set V) (x : V) :=
  ∃ a b, a ≠ b ∧ R x a ∧ R x b ∧ a ∈ T ∧ b ∈ T

private lemma spread {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {T : Set V} {i : ℕ} (hi : i ≤ p.length) (h : Double p.toSubgraph.Adj T (p.getVert i)) :
    0 < i ∧ i < p.length ∧ p.getVert (i-1) ∈ T ∧ p.getVert (i+1) ∈ T := by
  obtain ⟨a,b,ne,ha,hb,ma,mb⟩ := h
  rcases sides hp hi ha with ⟨h₁,rfl⟩ | ⟨h₁,rfl⟩ <;>
    rcases sides hp hi hb with ⟨h₂,rfl⟩ | ⟨h₂,rfl⟩ <;> first
    | exact (ne rfl).elim
    | exact ⟨h₁,h₂,ma,mb⟩
    | exact ⟨h₂,h₁,mb,ma⟩

private lemma forced {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {T : Set V} (h : ∀ x ∈ p.support, x ∈ T → x ≠ u → x ≠ v → Double p.toSubgraph.Adj T x)
    {x y : V} (e : p.toSubgraph.Adj x y) (hx : x ∈ T) (hy : y ∈ T) :
    ∀ z ∈ p.support, z ∈ T := by
  obtain ⟨j,eq,hj⟩ := p.toSubgraph_adj_iff.mp e
  have pair : p.getVert j ∈ T ∧ p.getVert (j+1) ∈ T := by
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩
    exact ⟨hy,hx⟩
  have step (i : ℕ) (a : 0 < i) (b : i < p.length) (m : p.getVert i ∈ T) :=
    spread hp b.le (h _ (p.getVert_mem_support i) m
      (fun he => a.ne' (hp.getVert_injOn b.le (Nat.zero_le _) (by simpa using he)))
      (fun he => b.ne (hp.getVert_injOn b.le (le_refl p.length) (by simpa using he))))
  intro z hz
  obtain ⟨i,rfl,hi⟩ := mem_support_iff_exists_getVert.mp hz
  clear hz
  by_cases a : i ≤ j
  · induction a using Nat.decreasingInduction with
    | self => exact pair.1
    | of_succ k hk ih => exact (step (k+1) (by omega) (by omega) (ih (by omega))).2.2.1
  · have b : j+1 ≤ i := by omega
    clear a
    induction i, b using Nat.le_induction with
    | base => exact pair.2
    | succ k hk ih => exact (step k (by omega) (by omega) (ih (by omega))).2.2.2

private lemma extremes {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {T : Set V} (ne : ∃ x ∈ p.support, x ∈ T)
    {R : V → V → Prop} (d : ∀ x ∈ T, Double R T x)
    (one : ∀ x ∈ p.support, ∀ a b, R x a → R x b →
      ¬p.toSubgraph.Adj x a → ¬p.toSubgraph.Adj x b → a = b) :
    ∃ x y, x ≠ y ∧ (x ∈ p.support ∧ x ∈ T ∧ ∃ a ∈ T, R x a ∧ ¬p.toSubgraph.Adj x a) ∧
      (y ∈ p.support ∧ y ∈ T ∧ ∃ a ∈ T, R y a ∧ ¬p.toSubgraph.Adj y a) := by
  let S := (Finset.range (p.length+1)).filter fun i => p.getVert i ∈ T
  have spec (i) : i ∈ S ↔ i ≤ p.length ∧ p.getVert i ∈ T := by simp [S]
  obtain ⟨x,hx,m⟩ := ne
  obtain ⟨j,rfl,hj⟩ := mem_support_iff_exists_getVert.mp hx
  have sn : S.Nonempty := ⟨j,(spec j).mpr ⟨hj,m⟩⟩
  let l := S.min' sn
  let r := S.max' sn
  have hl := (spec l).mp (S.min'_mem sn)
  have hr := (spec r).mp (S.max'_mem sn)
  have bounds (i) (hi : i ≤ p.length) (mi : p.getVert i ∈ T) : l ≤ i ∧ i ≤ r :=
    ⟨S.min'_le _ ((spec i).mpr ⟨hi,mi⟩), S.le_max' _ ((spec i).mpr ⟨hi,mi⟩)⟩
  have out (i) (hi : i ≤ p.length) (mi : p.getVert i ∈ T) (he : i = l ∨ i = r) :
      ∃ a ∈ T, R (p.getVert i) a ∧ ¬p.toSubgraph.Adj (p.getVert i) a := by
    obtain ⟨a,b,n,ea,eb,ma,mb⟩ := d _ mi
    by_contra! h
    obtain ⟨a',b',ma',mb'⟩ := spread hp hi (T := T)
      ⟨a,b,n,h a ma ea,h b mb eb,ma,mb⟩
    have := bounds _ (by omega) ma'
    have := bounds _ b' mb'
    omega
  refine ⟨_,_,?_,⟨p.getVert_mem_support l,hl.2,out l hl.1 hl.2 (.inl rfl)⟩,
    p.getVert_mem_support r,hr.2,out r hr.1 hr.2 (.inr rfl)⟩
  intro eq
  have lr := hp.getVert_injOn hl.1 hr.1 eq
  have no (a) (ha : a ∈ T) : ¬ p.toSubgraph.Adj (p.getVert l) a := by
    intro e
    rcases sides hp hl.1 e with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · have := bounds _ (by omega) ha
      omega
    have := bounds _ h ha
    omega
  obtain ⟨a,b,n,ea,eb,ma,mb⟩ := d _ hl.2
  exact n (one _ (p.getVert_mem_support l) a b ea eb (no a ma) (no b mb))


variable {a b d e : V} {s : ℕ}

private structure Ladder (P : G.Walk a b) (R : G.Walk d e)
    (u v : Fin s → V) (Q : ∀ i, G.Walk (u i) (v i)) : Prop where
  left : P.IsPath
  right : R.IsPath
  sep : ∀ x ∈ P.support, x ∉ R.support
  start : ∀ i, u i ∈ P.support
  stop : ∀ i, v i ∈ R.support
  path : ∀ i, (Q i).IsPath
  dis : ∀ i j, i ≠ j → ∀ x ∈ (Q i).support, x ∉ (Q j).support
  first : ∀ i, ∀ x ∈ (Q i).support, x ∈ P.support → x = u i
  last : ∀ i, ∀ x ∈ (Q i).support, x ∈ R.support → x = v i

variable {P : G.Walk a b} {R : G.Walk d e} {u v : Fin s → V} {Q : ∀ i, G.Walk (u i) (v i)}

private def ladderGraph (P : G.Walk a b) (R : G.Walk d e)
    (Q : ∀ i, G.Walk (u i) (v i)) : SimpleGraph V where
  Adj x y := P.toSubgraph.Adj x y ∨ R.toSubgraph.Adj x y ∨ ∃ i, (Q i).toSubgraph.Adj x y
  symm := ⟨by
    rintro x y (h|h|⟨i,h⟩)
    · exact .inl h.symm
    · exact .inr (.inl h.symm)
    exact .inr (.inr ⟨i,h.symm⟩)⟩
  loopless := ⟨by
    rintro x (h|h|⟨i,h⟩)
    · exact h.ne rfl
    · exact h.ne rfl
    exact h.ne rfl⟩

private lemma src {p : G.Walk a b} {x y : V} (h : p.toSubgraph.Adj x y) :
    x ∈ p.support := p.mem_verts_toSubgraph.mp h.fst_mem

private lemma Ladder.ne (L : Ladder P R u v Q) (i) : u i ≠ v i :=
  fun h => L.sep _ (L.start i) (h.symm ▸ L.stop i)

private lemma Ladder.unique (L : Ladder P R u v Q) {x y z : V}
    (m : x ∈ P.support ∨ x ∈ R.support)
    (h : ∃ i, (Q i).toSubgraph.Adj x y) (k : ∃ i, (Q i).toSubgraph.Adj x z) : y = z := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,k⟩ := k
  have eq : i = j := by_contra fun n => L.dis i j n x (src h) (src k)
  subst j
  have hy : y ∈ (Q i).toSubgraph.neighborSet x := h
  have hz : z ∈ (Q i).toSubgraph.neighborSet x := k
  rcases m with m|m
  · rw [L.first i x (src h) m, (L.path i).neighborSet_toSubgraph_startpoint
      (not_nil_of_ne (L.ne i))] at hy hz
    exact (Set.mem_singleton_iff.mp hy).trans (Set.mem_singleton_iff.mp hz).symm
  rw [L.last i x (src h) m, (L.path i).neighborSet_toSubgraph_endpoint
    (not_nil_of_ne (L.ne i))] at hy hz
  exact (Set.mem_singleton_iff.mp hy).trans (Set.mem_singleton_iff.mp hz).symm

private lemma cover {p : G.Walk a b} (hp : p.IsPath) {x : V} (hx : x ∈ p.support) :
    ∃ y z, ∀ w, p.toSubgraph.Adj x w → w = y ∨ w = z := by
  obtain ⟨i,rfl,hi⟩ := mem_support_iff_exists_getVert.mp hx
  exact ⟨_,_,fun _ h => (sides hp hi h).imp And.right And.right⟩

private lemma Ladder.degree [Fintype V] (L : Ladder P R u v Q) (x : V) :
    (ladderGraph P R Q).degree x ≤ 3 := by
  let H := ladderGraph P R Q
  suffices ∃ y z t, ∀ w, H.Adj x w → w = y ∨ w = z ∨ w = t by
    obtain ⟨y,z,t,h⟩ := this
    rw [← card_neighborFinset_eq_degree]
    have sub : H.neighborFinset x ⊆ {y,z,t} := by
      intro w hw
      simpa only [Finset.mem_insert, Finset.mem_singleton] using h w ((H.mem_neighborFinset _ _).mp hw)
    exact (Finset.card_le_card sub).trans (by
      have := Finset.card_insert_le y ({z,t} : Finset V)
      have := Finset.card_insert_le z ({t} : Finset V)
      simp only [Finset.card_singleton] at *
      omega)
  by_cases m : x ∈ P.support ∨ x ∈ R.support
  · have aux : ∃ t, ∀ w, (∃ i, (Q i).toSubgraph.Adj x w) → w = t := by
      by_cases h : ∃ w i, (Q i).toSubgraph.Adj x w
      · obtain ⟨w,hw⟩ := h
        exact ⟨w,fun _ k => L.unique m k hw⟩
      exact ⟨x,fun w hw => (h ⟨w,hw⟩).elim⟩
    obtain ⟨t,ht⟩ := aux
    rcases m with m|m
    · obtain ⟨y,z,h⟩ := cover L.left m
      refine ⟨y,z,t,?_⟩
      rintro w (k|k|k)
      · exact (h w k).imp_right Or.inl
      · exact (L.sep x m (src k)).elim
      exact .inr (.inr (ht w k))
    obtain ⟨y,z,h⟩ := cover L.right m
    refine ⟨y,z,t,?_⟩
    rintro w (k|k|k)
    · exact (L.sep x (src k) m).elim
    · exact (h w k).imp_right Or.inl
    exact .inr (.inr (ht w k))
  by_cases k : ∃ i, x ∈ (Q i).support
  · obtain ⟨i,hi⟩ := k
    obtain ⟨y,z,h⟩ := cover (L.path i) hi
    refine ⟨y,z,x,?_⟩
    rintro w (l|l|⟨j,l⟩)
    · exact (m (.inl (src l))).elim
    · exact (m (.inr (src l))).elim
    have eq : i = j := by_contra fun n => L.dis i j n x hi (src l)
    subst j
    exact (h w l).imp_right Or.inl
  refine ⟨x,x,x,?_⟩
  rintro w (l|l|⟨j,l⟩)
  · exact (m (.inl (src l))).elim
  · exact (m (.inr (src l))).elim
  exact (k ⟨j,src l⟩).elim


private lemma tailEnd {w : V} {c : G.Walk w w} (hc : c.IsCycle) : w ∈ c.support.tail := by
  cases c with
  | nil => simpa using hc.three_le_length
  | cons _ q => exact q.end_mem_support

private lemma Ladder.long (L : Ladder P R u v Q) {n : ℕ}
    (big : ∀ i, n < 2 * ((Q i).length - 1) + 4)
    {w : V} {c : (ladderGraph P R Q).Walk w w} (hc : c.IsCycle) : n ≤ c.length := by
  let T : Set V := {z | z ∈ c.support}
  let H := ladderGraph P R Q
  have dbl : ∀ z ∈ T, Double H.Adj T z := fun _ h => two hc h
  have force (i) {x y} (e : (Q i).toSubgraph.Adj x y) (hx : x ∈ T) (hy : y ∈ T) :
      ∀ z ∈ (Q i).support, z ∈ T := by
    refine forced (L.path i) ?_ e hx hy
    intro z hz mz a b
    have onlyQ (t) (h : H.Adj z t) : (Q i).toSubgraph.Adj z t := by
      rcases h with h|h|⟨j,h⟩
      · exact (a (L.first i z hz (src h))).elim
      · exact (b (L.last i z hz (src h))).elim
      have eq : i = j := by_contra fun ne => L.dis i j ne z hz (src h)
      subst j
      exact h
    obtain ⟨l,r,ne,hl,hr,ml,mr⟩ := dbl z mz
    exact ⟨l,r,ne,onlyQ l hl,onlyQ r hr,ml,mr⟩
  have hit : ∃ x ∈ P.support, x ∈ T := by
    by_contra miss
    have no (x) (hx : x ∈ T) (y) (hy : y ∈ T) (h : H.Adj x y) : R.toSubgraph.Adj x y := by
      rcases h with h|h|⟨i,h⟩
      · exact (miss ⟨x,src h,hx⟩).elim
      · exact h
      exact (miss ⟨_,L.start i,force i h hx hy _ (Q i).start_mem_support⟩).elim
    have dd (z) (hz : z ∈ T) : Double R.toSubgraph.Adj T z := by
      obtain ⟨l,r,ne,hl,hr,ml,mr⟩ := dbl z hz
      exact ⟨l,r,ne,no z hz l ml hl,no z hz r mr hr,ml,mr⟩
    obtain ⟨_,_,_,h,_⟩ := dd w c.start_mem_support
    obtain ⟨_,_,_,⟨_,_,_,_,he,hn⟩,_⟩ := extremes L.right ⟨w,src h,c.start_mem_support⟩ dd
      (fun _ _ _ _ h _ k _ => (k h).elim)
    exact hn he
  have extQ {x y} (m : x ∈ P.support) (h : H.Adj x y) (nh : ¬P.toSubgraph.Adj x y) :
      ∃ i, (Q i).toSubgraph.Adj x y := by
    rcases h with h|h|h
    · exact (nh h).elim
    · exact (L.sep x m (src h)).elim
    exact h
  obtain ⟨x,y,nxy,⟨mx,tx,l,tl,hl,nl⟩,my,ty,r,tr,hr,nr⟩ :=
    extremes L.left hit dbl (fun _ m _ _ h k a b =>
      L.unique (.inl m) (extQ m h a) (extQ m k b))
  obtain ⟨i,ei⟩ := extQ mx hl nl
  obtain ⟨j,ej⟩ := extQ my hr nr
  have ne : i ≠ j := by
    rintro rfl
    exact nxy ((L.first _ _ (src ei) mx).trans (L.first _ _ (src ej) my).symm)
  have sub : (Q i).support.toFinset ∪ (Q j).support.toFinset ⊆ c.support.tail.toFinset := by
    intro z hz
    have m : z ∈ c.support := by
      simp only [Finset.mem_union,List.mem_toFinset] at hz
      exact hz.elim (force i ei tx tl z) (force j ej ty tr z)
    apply List.mem_toFinset.mpr
    have endm := tailEnd hc
    rw [← List.cons_head_tail c.support_ne_nil, head_support, List.mem_cons] at m
    exact m.elim (fun h => h.symm ▸ endm) id
  have dis : Disjoint (Q i).support.toFinset (Q j).support.toFinset :=
    Finset.disjoint_left.mpr fun z a b => L.dis i j ne z (List.mem_toFinset.mp a) (List.mem_toFinset.mp b)
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup (L.path i).support_nodup,
    List.toFinset_card_of_nodup (L.path j).support_nodup,
    List.toFinset_card_of_nodup hc.support_nodup, List.length_tail] at bound
  simp only [length_support] at bound
  have := big i
  have := big j
  have := not_nil_iff_lt_length.mp (not_nil_of_ne (p := Q i) (L.ne i))
  have := not_nil_iff_lt_length.mp (not_nil_of_ne (p := Q j) (L.ne j))
  omega


private noncomputable def inner (p : G.Walk a b) := (p.support.toFinset.erase a).erase b

private lemma innerMem {p : G.Walk a b} {x : V} :
    x ∈ inner p ↔ x ≠ b ∧ x ≠ a ∧ x ∈ p.support := by simp [inner]

private lemma innerCard {p : G.Walk a b} (hp : p.IsPath) (hne : a ≠ b) :
    (inner p).card = p.length - 1 := by
  unfold inner
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,List.mem_toFinset.mpr p.end_mem_support⟩),
    Finset.card_erase_of_mem (List.mem_toFinset.mpr p.start_mem_support),
    List.toFinset_card_of_nodup hp.support_nodup,length_support]
  omega

private lemma Ladder.count [Fintype V] (L : Ladder P R u v Q) :
    ∃ S : Finset V, (∀ x y, (ladderGraph P R Q).Adj x y → x ∈ S ∧ y ∈ S) ∧
      S.card + s ≤ (ladderGraph P R Q).edgeFinset.card + 2 := by
  let H := ladderGraph P R Q
  let S := P.support.toFinset ∪ R.support.toFinset ∪ Finset.univ.biUnion (fun i => inner (Q i))
  have mem (x y) (h : H.Adj x y) : x ∈ S := by
    simp only [S,Finset.mem_union,List.mem_toFinset,Finset.mem_biUnion,Finset.mem_univ,true_and]
    rcases h with h|h|⟨i,h⟩
    · exact .inl (.inl (src h))
    · exact .inl (.inr (src h))
    by_cases a : x = u i
    · exact .inl (.inl (a.symm ▸ L.start i))
    by_cases b : x = v i
    · exact .inl (.inr (b.symm ▸ L.stop i))
    exact .inr ⟨i,innerMem.mpr ⟨b,a,src h⟩⟩
  refine ⟨S,fun x y h => ⟨mem x y h,mem y x h.symm⟩,?_⟩
  let E := P.edges.toFinset ∪ R.edges.toFinset ∪ Finset.univ.biUnion (fun i => (Q i).edges.toFinset)
  have sub : E ⊆ H.edgeFinset := by
    rintro ⟨x,y⟩ h
    rw [mem_edgeFinset]
    change H.Adj x y
    simpa only [E,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,
      List.mem_toFinset,← adj_toSubgraph_iff_mem_edges,or_assoc, H, ladderGraph] using h
  have d₁ : Disjoint P.edges.toFinset R.edges.toFinset := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ h k
    exact L.sep x (P.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h))
      (R.fst_mem_support_of_mem_edges (List.mem_toFinset.mp k))
  have d₂ : Disjoint (P.edges.toFinset ∪ R.edges.toFinset)
      (Finset.univ.biUnion fun i => (Q i).edges.toFinset) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ h k
    obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp k
    have e := adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp m)
    apply e.ne
    rcases Finset.mem_union.mp h with h|h
    · have f := adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp h)
      exact (L.first i x (src e) (src f)).trans (L.first i y (src e.symm) (src f.symm)).symm
    have f := adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp h)
    exact (L.last i x (src e) (src f)).trans (L.last i y (src e.symm) (src f.symm)).symm
  have d₃ : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
      (fun i => (Q i).edges.toFinset) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ h k
    exact L.dis i j ne x ((Q i).fst_mem_support_of_mem_edges (List.mem_toFinset.mp h))
      ((Q j).fst_mem_support_of_mem_edges (List.mem_toFinset.mp k))
  have edges := Finset.card_le_card sub
  unfold E at edges
  rw [Finset.card_union_of_disjoint d₂,Finset.card_union_of_disjoint d₁,Finset.card_biUnion d₃,
    List.toFinset_card_of_nodup L.left.edges_nodup,List.toFinset_card_of_nodup L.right.edges_nodup,
    length_edges,length_edges] at edges
  have size : S.card ≤ P.support.toFinset.card + R.support.toFinset.card +
      ∑ i, (inner (Q i)).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_union_le ..) Finset.card_biUnion_le)
  rw [List.toFinset_card_of_nodup L.left.support_nodup,List.toFinset_card_of_nodup L.right.support_nodup,
    length_support,length_support] at size
  have eq : ∑ i, (Q i).edges.toFinset.card = (∑ i, (inner (Q i)).card) + s := by
    have aux (i) : (Q i).edges.toFinset.card = (inner (Q i)).card + 1 := by
      rw [innerCard (L.path i) (L.ne i), List.toFinset_card_of_nodup (L.path i).edges_nodup,length_edges]
      have := not_nil_iff_lt_length.mp (not_nil_of_ne (p := Q i) (L.ne i))
      omega
    simp_rw [aux, Finset.sum_add_distrib]
    simp
  rw [eq] at edges
  change S.card + s ≤ H.edgeFinset.card + 2
  omega


private lemma close {w x y : V} {p A M B : List V}
    (chain : (((w::p) ++ A ++ M ++ B) ++ [w]).IsChain G.Adj)
    (nd : ((w::p) ++ A ++ M ++ B).Nodup)
    (hx : x ∈ A) (hy : y ∈ B) {q : G.Walk x y} (hq : q.IsPath)
    (avoid : ∀ z ∈ inner q, z ∉ (w::p) ++ A ++ B) :
    ∃ c : G.Walk x x, c.IsCycle ∧ (w::p).length + 2 ≤ c.length ∧
      ∀ z ∈ c.support, z ∈ (w::p) ++ A ++ B ∨ z ∈ inner q := by
  have xy : x ≠ y := (List.nodup_append.mp nd).2.2 x (by simp [hx]) y hy
  obtain ⟨al,ar,rfl⟩ := List.append_of_mem hx
  obtain ⟨bl,br,rfl⟩ := List.append_of_mem hy
  let D := (y::br) ++ (w::p) ++ al ++ [x]
  have hc : D.IsChain G.Adj := by
    have left : ((w::p) ++ al ++ x :: (ar ++ M ++ bl ++ y :: br ++ [w])).IsChain G.Adj := by
      simpa only [List.append_assoc,List.cons_append] using chain
    have right : (((w::p) ++ (al ++ x::ar) ++ M ++ bl) ++ y :: (br ++ [w])).IsChain G.Adj := by
      simpa only [List.append_assoc,List.cons_append] using chain
    have h₁ := (List.isChain_split.mp left).1
    have h₂ := right.right_of_append
    have join : ((y::br) ++ w :: (p ++ al ++ [x])).IsChain G.Adj := by
      apply List.isChain_split.mpr
      exact ⟨h₂,by simpa only [List.append_assoc,List.cons_append] using h₁⟩
    simpa only [D,List.append_assoc,List.cons_append] using join
  have hn : D.Nodup := by
    have eq : (w::p) ++ (al ++ x :: ar) ++ M ++ (bl ++ y :: br) =
        (((w::p) ++ al ++ [x]) ++ (ar ++ M ++ bl)) ++ (y::br) := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [eq] at nd
    have t := List.nodup_append_comm.mp nd
    rw [← List.append_assoc] at t
    simpa only [D,List.append_assoc] using (List.nodup_append.mp t).1
  have ne : D ≠ [] := by simp [D]
  let r : G.Walk y x := (ofSupport D ne hc).copy (by simp [D]) (by simp [D])
  have rs : r.support = D := by simp [r]
  have rp : r.IsPath := by rwa [isPath_def,rs]
  have rl : r.length + 1 = D.length := by rw [← rs,length_support]
  simp only [D,List.length_append,List.length_cons,List.length_nil] at rl
  have sub (z) (m : z ∈ r.support) :
      z ∈ (w::p) ++ (al ++ x :: ar) ++ (bl ++ y :: br) := by
    rw [rs] at m
    simp only [D,List.mem_append,List.mem_cons] at m ⊢
    tauto
  have start {a b : V} {t : G.Walk a b} (ht : t.IsPath) : a ∉ t.support.tail := by
    have h := ht.support_nodup
    rw [← cons_tail_support, List.nodup_cons] at h
    exact h.1
  refine ⟨q.append r,hq.isCycle_append rp ?_ (.inr (by omega)),?_,?_⟩
  · intro z hz mz
    exact avoid z (innerMem.mpr ⟨fun e => start rp (e ▸ mz),fun e => start hq (e ▸ hz),
      List.mem_of_mem_tail hz⟩) (sub z (List.mem_of_mem_tail mz))
  · rw [length_append]
    have := not_nil_iff_lt_length.mp (not_nil_of_ne (p := q) xy)
    simp only [List.length_cons]
    omega
  · intro z hz
    rcases (mem_support_append_iff ..).mp hz with m|m
    · by_cases a : z = y
      · exact .inl (sub z (a.symm ▸ r.start_mem_support))
      by_cases b : z = x
      · exact .inl (sub z (b.symm ▸ r.end_mem_support))
      exact .inr (innerMem.mpr ⟨a,b,m⟩)
    exact .inl (sub z m)


private abbrev Loop (G : SimpleGraph V) := Σ x, G.Walk x x

private def Pack (G : SimpleGraph V) {r : ℕ} (c : Fin r → ℕ) :=
  ∃ f : Fin r → Loop G, (∀ i, (f i).2.IsCycle ∧ c i ≤ (f i).2.length) ∧
    ∀ i j, i ≠ j → ∀ x ∈ (f i).2.support, x ∉ (f j).2.support

private lemma Ladder.pack [Fintype V] {r : ℕ} (hr : 2 ≤ r) (hs : s = sBound r)
    (L : Ladder P R u v Q) {c : Fin r → ℕ} {n : ℕ} (mx : ∀ i, c i ≤ n)
    (big : ∀ i, n < 2 * ((Q i).length - 1) + 4) : Pack G c := by
  let H := ladderGraph P R Q
  have le : H ≤ G := by
    rintro x y (h|h|⟨i,h⟩)
    · exact P.toSubgraph.adj_sub h
    · exact R.toSubgraph.adj_sub h
    exact (Q i).toSubgraph.adj_sub h
  obtain ⟨S,sub,card⟩ := L.count
  let f := (Fintype.equivFin V).symm
  let J := H.comap f
  let iso : J ≃g H := SimpleGraph.Iso.comap f H
  let U := S.map f.symm.toEmbedding
  have mem (x) (hx : f x ∈ S) : x ∈ U := Finset.mem_map.mpr ⟨_,hx,f.symm_apply_apply x⟩
  have sub' (x y) (h : J.Adj x y) : x ∈ U ∧ y ∈ U :=
    ⟨mem x (sub _ _ h).1,mem y (sub _ _ h).2⟩
  have deg (x) (_ : x ∈ U) : J.degree x ≤ 3 := by
    rw [← iso.degree_eq]
    exact L.degree _
  have bound : (U.card : ℝ) + 2 * (32:ℝ) * r * Real.log r ≤ J.edgeFinset.card := by
    rw [iso.card_edgeFinset_eq, Finset.card_map]
    unfold sBound at hs
    have h : S.card + ⌈2 * (32:ℝ) * r * Real.log r⌉₊ ≤ H.edgeFinset.card := by
      change S.card + _ ≤ H.edgeFinset.card + 2 at card
      omega
    exact (add_le_add_right (Nat.le_ceil _) _).trans (by exact_mod_cast h)
  obtain ⟨w,t,cy,dis⟩ := SubcubicEP.exists_disjoint_cycles_subcubic_on J U r hr sub' deg bound
  let k (i) := (t i).map iso.toHom
  have kc (i) : (k i).IsCycle := (cy i).map (f := iso.toHom) iso.injective
  refine ⟨fun i => ⟨_,(k i).mapLe le⟩,fun i => ⟨(kc i).mapLe le,?_⟩,?_⟩
  · rw [length_mapLe]
    exact (mx i).trans (L.long big (kc i))
  · intro i j ne x
    rw [support_mapLe_eq_support, support_mapLe_eq_support]
    simp only [k,Walk.support_map,List.mem_map]
    rintro ⟨a,ma,rfl⟩ ⟨b,mb,eq⟩
    exact dis i j ne a ma (iso.injective eq ▸ mb)

private lemma outside {D : Finset V} {x y : V} {p : (cut G D).Walk x y}
    (hx : x ∉ D) (z) (hz : z ∈ p.support) : z ∉ D := by
  induction p with
  | nil => simpa using (List.mem_singleton.mp hz).symm ▸ hx
  | cons h _ ih =>
    rcases List.mem_cons.mp hz with rfl|m
    · exact hx
    exact ih h.2.2 m

private lemma prepend {r : ℕ} {c : Fin (r+1) → ℕ}
    {x : V} {p : G.Walk x x} (hp : p.IsCycle) (hl : c 0 ≤ p.length)
    (rest : Pack (cut G p.support.toFinset) (fun i : Fin r => c i.succ)) : Pack G c := by
  obtain ⟨f,hf,dis⟩ := rest
  have le : cut G p.support.toFinset ≤ G := fun _ _ h => h.1
  let g : Fin r → Loop G := fun i => ⟨_,(f i).2.mapLe le⟩
  let z : Loop G := ⟨x,p⟩
  have sep (i) (a) (ha : a ∈ z.2.support) (hb : a ∈ (g i).2.support) : False := by
    rw [show (g i).2 = (f i).2.mapLe le from rfl, support_mapLe_eq_support] at hb
    exact outside (p := (f i).2) ((f i).2.adj_snd (hf i).1.not_nil).2.1 a hb
      (List.mem_toFinset.mpr ha)
  refine ⟨Fin.cons (α := fun _ => Loop G) z g,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hp,hl⟩
    | succ i => exact ⟨(hf i).1.mapLe le,by
        change c i.succ ≤ ((f i).2.mapLe le).length
        rw [length_mapLe]
        exact (hf i).2⟩
  · intro i j hij a
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact sep j a
    | succ i =>
      cases j using Fin.cases with
      | zero => exact fun m n => sep i a n m
      | succ j =>
        change a ∈ (g i).2.support → a ∉ (g j).2.support
        simp only [g,support_mapLe_eq_support]
        exact dis i j (fun h => hij (congrArg Fin.succ h)) a


private lemma cycleList {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    p.support.dropLast.toFinset = p.support.toFinset ∧
    ∃ t, p.support.dropLast = x :: t := by
  have len := hp.three_le_length
  obtain ⟨y,t,eq⟩ : ∃ y t, p.support.dropLast = y :: t := by
    cases e : p.support.dropLast with
    | nil =>
      have h := congrArg List.length e
      simp only [List.length_dropLast,length_support,List.length_nil] at h
      omega
    | cons y t => exact ⟨y,t,rfl⟩
  have h := p.dropLast_support_concat
  rw [eq] at h
  have yx : y = x := by
    have := congrArg List.head? h
    simpa [List.head?_eq_some_head p.support_ne_nil] using this
  subst y
  refine ⟨?_,t,eq⟩
  rw [eq,← h]
  ext
  simp

private lemma linkage [Fintype V] {D A B : List V} {T U W : Bramble G}
    (hu : U.sets ⊆ T.sets) (hw : W.sets ⊆ T.sets)
    (avoid : ∀ X ∈ T.sets, Disjoint X D.toFinset)
    (ha : IsHittingSet U A.toFinset) (hb : IsHittingSet W B.toFinset)
    (sa : U.order = s) (sb : W.order = s)
    (da : ∀ x ∈ A, x ∉ D) :
    ∃ (u v : Fin s → V) (Q : ∀ i, G.Walk (u i) (v i)),
      (∀ i, u i ∈ A) ∧ (∀ i, v i ∈ B) ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ x ∈ (Q i).support, x ∉ (Q j).support) ∧
      (∀ i, ∀ x ∈ (Q i).support, x ∈ A → x = u i) ∧
      (∀ i, ∀ x ∈ (Q i).support, x ∈ B → x = v i) ∧
      ∀ i, ∀ x ∈ (Q i).support, x ∉ D := by
  have au := fun X h => avoid X (hu h)
  have aw := fun X h => avoid X (hw h)
  obtain ⟨u,v,q,h,k,path,dis,first,last⟩ := exists_disjoint_paths_of_subbrambles
    (cut G D.toFinset) (restrictB T _ avoid) (restrictB U _ au) (restrictB W _ aw)
    hu hw _ _ ha hb s (sa ▸ restrictOrder U _ au) (sb ▸ restrictOrder W _ aw)
  have le : cut G D.toFinset ≤ G := fun _ _ e => e.1
  simp only [List.mem_toFinset] at h k first last
  refine ⟨u,v,fun i => (q i).mapLe le,h,k,fun i => (path i).mapLe le,?_⟩
  simp only [support_mapLe_eq_support]
  exact ⟨dis,first,last,fun i x hx m => outside (p := q i)
    (fun t => da _ (h i) (List.mem_toFinset.mp t)) x hx (List.mem_toFinset.mpr m)⟩


set_option maxHeartbeats 1200000 in
private lemma step [Fintype V] {r n : ℕ} (hr : 2 ≤ r) {c : Fin r → ℕ}
    (hn : 3 ≤ n) (mx : ∀ i, c i ≤ n) (B : Bramble G)
    (bound : n - 2 + 2 * sBound r ≤ B.order) :
    Pack G c ∨ ∃ (x : V) (p : G.Walk x x) (T : Bramble G), p.IsCycle ∧ n ≤ p.length ∧
      (∀ X ∈ T.sets, Disjoint X p.support.toFinset) ∧
      2 * B.order ≤ 3 * n + 4 * sBound r + 2 * T.order := by
  let s := sBound r
  have hs : 2 ≤ s := Nat.le_add_left _ _
  change n - 2 + 2 * s ≤ B.order at bound
  obtain ⟨w,C,cy,hit⟩ := exists_cycle_hitting_bramble G B (by omega)
  obtain ⟨eq,t,et⟩ := cycleList cy
  rw [← eq] at hit
  obtain ⟨D,F,_,T,e₁,ld,_,_,_,hf,_,b₁,d₁⟩ := split B _ hit (n-2) (by omega)
  obtain ⟨A,J,U,Z,e₂,la,su,sz,ha,hj,sa,b₂,d₂⟩ := split T _ hf s (by omega)
  rw [← List.toFinset_reverse] at hj
  obtain ⟨K,N,W,Y,e₃,lk,sw,sy,hk,_,sb,b₃,d₃⟩ := split Z _ hj s (by omega)
  let E := K.reverse
  let M := N.reverse
  have e₄ : J = M ++ E := by simpa [M,E] using congrArg List.reverse e₃
  have e₅ : C.support.dropLast = D ++ A ++ M ++ E := by
    rw [e₁,e₂,e₄]; simp only [List.append_assoc]
  have nd := cy.nodup_dropLast_support
  rw [e₅] at nd
  have ch : (D ++ A ++ M ++ E ++ [w]).IsChain G.Adj := by
    rw [← e₅,dropLast_support_concat]
    exact C.isChain_adj_support
  have da (x) (h : x ∈ A) (m : x ∈ D) : False :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).2.2 x m x h rfl
  have ae (x) (h : x ∈ A) (m : x ∈ E) : False :=
    (List.nodup_append.mp nd).2.2 x (by simp [h]) x m rfl
  have he : IsHittingSet W E.toFinset := by simpa [E] using hk
  obtain ⟨u,v,Q,hu,hv,hp,dis,first,last,out⟩ :=
    linkage su (sw.trans sz) d₁ ha he sa sb da
  by_cases small : ∃ i, 2 * ((Q i).length - 1) + 4 ≤ n
  · obtain ⟨i,hi⟩ := small
    have dhead : ∃ l, D = w :: l := by
      rw [e₅] at et
      cases D with
      | nil => simp at ld; omega
      | cons x l =>
        have : x = w := by simpa using congrArg List.head? et
        exact ⟨l,by rw [this]⟩
    obtain ⟨l,rfl⟩ := dhead
    have av (z) (hz : z ∈ inner (Q i)) : z ∉ (w::l) ++ A ++ E := by
      obtain ⟨a,b,m⟩ := innerMem.mp hz
      intro h
      rcases List.mem_append.mp h with k|k
      · exact (List.mem_append.mp k).elim (out i z m) (fun f => b (first i z m f))
      exact a (last i z m k)
    obtain ⟨p,hc,hl,sub⟩ := close ch nd (hu i) (hv i) (hp i) av
    let T' := Y.filter fun X => Disjoint X (inner (Q i))
    refine .inr ⟨_,p,T',hc,by omega,?_,?_⟩
    · intro X hX
      obtain ⟨my,dy⟩ := filt.mp hX
      apply Finset.disjoint_left.mpr
      intro z mz hz
      rcases sub z (List.mem_toFinset.mp hz) with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · exact Finset.disjoint_left.mp (d₁ X (sz (sy my))) mz (List.mem_toFinset.mpr h)
          exact Finset.disjoint_left.mp (d₂ X (sy my)) mz (List.mem_toFinset.mpr h)
        exact Finset.disjoint_left.mp (d₃ X my) mz (List.mem_toFinset.mpr (List.mem_reverse.mp h))
      exact Finset.disjoint_left.mp dy mz h
    · have h := Y.order_le_order_avoiding_add_card (inner (Q i))
      change Y.order ≤ T'.order + _ at h
      have ne : u i ≠ v i := fun e => ae _ (hu i) (e.symm ▸ hv i)
      rw [innerCard (hp i) ne] at h
      change 2 * B.order ≤ 3 * n + 4 * s + 2 * T'.order
      omega
  · push Not at small
    have an : A ≠ [] := by intro h; rw [h,List.length_nil] at la; omega
    have en : E ≠ [] := by simp [E]; intro h; rw [h,List.length_nil] at lk; omega
    let P := ofSupport A an ch.left_of_append.left_of_append.left_of_append.right_of_append
    let R := ofSupport E en ch.left_of_append.right_of_append
    have L : Ladder P R u v Q := by
      constructor
      · rw [isPath_def,show P.support = A from support_ofSupport ..]
        exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).2.1
      · rw [isPath_def,show R.support = E from support_ofSupport ..]
        exact (List.nodup_append.mp nd).2.1
      · simpa only [P,R,support_ofSupport] using ae
      · simpa only [P,support_ofSupport] using hu
      · simpa only [R,support_ofSupport] using hv
      · exact hp
      · exact dis
      · simpa only [P,support_ofSupport] using first
      · simpa only [R,support_ofSupport] using last
    exact .inl (L.pack hr rfl mx small)


private theorem packing [Fintype V] (r : ℕ) (hr : 1 ≤ r) (G : SimpleGraph V)
    (c : Fin r → ℕ) (hc : ∀ i, 3 ≤ c i) (mono : ∀ i j, i ≤ j → c j ≤ c i)
    (B : Bramble G) (bound : 3 * ((∑ i, c i : ℕ) : ℝ) / 2 + gBound r + 1 ≤ B.order) :
    Pack G c := by
  induction r,hr using Nat.le_induction generalizing G with
  | base =>
    rw [Fin.sum_univ_one] at bound
    have le : c 0 ≤ B.order := by
      exact_mod_cast (show (c 0 : ℝ) ≤ B.order by linarith [gpos 1,Nat.cast_nonneg (α := ℝ) (c 0)])
    obtain ⟨x,p,cy,hit⟩ := exists_cycle_hitting_bramble G B ((hc 0).trans le)
    have h := (B.le_order_iff _).mp le _ hit
    rw [← (cycleList cy).1,List.toFinset_card_of_nodup cy.nodup_dropLast_support,
      List.length_dropLast,length_support] at h
    refine ⟨fun _ => ⟨x,p⟩,fun i => ⟨cy,?_⟩,fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
    rw [Subsingleton.elim i 0]
    exact h
  | succ r hr ih =>
    rw [Fin.sum_univ_succ,Nat.cast_add,gstep hr] at bound
    have le : c 0 + 2 * sBound (r+1) ≤ B.order := by
      have h : (c 0 : ℝ) + 2 * sBound (r+1) ≤ B.order := by
        linarith [gpos r,Nat.cast_nonneg (α := ℝ) (c 0),
          Nat.cast_nonneg (α := ℝ) (∑ i : Fin r, c i.succ)]
      exact_mod_cast h
    rcases step (r := r+1) (by omega) (hc 0) (fun i => mono 0 i (Fin.zero_le i)) B
      (by omega) with done | ⟨x,p,T,cy,len,avoid,cost⟩
    · exact done
    apply prepend cy len
    apply ih _ _ (fun i => hc i.succ) (fun i j h => mono _ _ (Fin.succ_le_succ_iff.mpr h))
      (restrictB T _ avoid)
    have hcost : 2 * (B.order : ℝ) ≤ 3 * c 0 + 4 * (sBound (r+1) : ℝ) + 2 * T.order := by
      exact_mod_cast cost
    exact le_trans (by linarith : _ ≤ (T.order : ℝ)) (by exact_mod_cast restrictOrder T _ avoid)

theorem exists_cycUnion_minor_of_bramble_order (r : ℕ) (hr : 1 ≤ r)
    {V : Type} [Fintype V] (G : SimpleGraph V) (c : Fin r → ℕ)
    (hc : ∀ i, 3 ≤ c i) (mono : ∀ i j, i ≤ j → c j ≤ c i)
    (B : Bramble G) (bound : 3 * ((∑ i, c i : ℕ) : ℝ) / 2 + gBound r + 1 ≤ B.order) :
    IsMinor (cycUnion r c) G := by
  obtain ⟨f,h,d⟩ := packing r hr G c hc mono B bound
  exact isMinor_cycUnion_of_disjoint_cycles r c hc (fun i => (f i).1) (fun i => (f i).2)
    (fun i => (h i).1) (fun i => (h i).2) d

lemma isMinor_cycUnion_of_perm {r : ℕ} (c : Fin r → ℕ) (e : Equiv.Perm (Fin r))
    (h : IsMinor (cycUnion r (c ∘ e)) G) : IsMinor (cycUnion r c) G := by
  let f := Equiv.sigmaCongrLeft (β := fun i => Fin (c i)) e
  have back (x y) (a : (cycUnion r c).Adj (f x) (f y)) :
      (cycUnion r (c ∘ e)).Adj x y := by
    refine ⟨fun eq => a.1 (congrArg f eq), ?_⟩
    rcases a.2 with h|h
    · exact .inl ⟨e.injective h.1,h.2⟩
    exact .inr ⟨e.injective h.1,h.2⟩
  obtain ⟨φ,ne,co,di,ad⟩ := h
  refine ⟨φ ∘ f.symm,fun _ => ne _,fun _ => co _,
    fun _ _ n => di _ _ (f.symm.injective.ne n),fun x y a => ad _ _ (back _ _ ?_)⟩
  rw [f.apply_symm_apply,f.apply_symm_apply]
  exact a

end Arxiv240217255.Main

open Arxiv240217255.Main Arxiv240217255.BrambleDuality

theorem OMA.solution : OMA.R_arxiv_2402_17255_R1.H2 := by
  refine ⟨141,?_⟩
  intro r hr ℓ hℓ _ m G no
  let e := Tuple.sort (fun i => OrderDual.toDual (ℓ i))
  have mono : ∀ i j, i ≤ j → (ℓ ∘ e) j ≤ (ℓ ∘ e) i :=
    fun _ _ h => Tuple.monotone_sort (fun i => OrderDual.toDual (ℓ i)) h
  let M := 3 * ((∑ i, ℓ i : ℕ) : ℝ) / 2 + gBound r + 1
  refine ⟨⌊M⌋₊,hasTreewidthLE_of_bramble_order_le G _ ?_,?_⟩
  · intro B
    have lt : (B.order : ℝ) < M := by
      by_contra! h
      have sum : ∑ i, (ℓ ∘ e) i = ∑ i, ℓ i := Equiv.sum_comp e ℓ
      apply no
      apply isMinor_cycUnion_of_perm ℓ e
      exact exists_cycUnion_minor_of_bramble_order r (by omega) G _ (fun i => hℓ (e i))
        mono B (by rw [sum]; exact h)
    exact (Nat.le_floor lt.le).trans (Nat.le_succ _)
  · have pos : 0 ≤ M := by unfold M; have := gpos r; positivity
    apply (Nat.floor_le pos).trans
    unfold M
    linarith [budget hr]
