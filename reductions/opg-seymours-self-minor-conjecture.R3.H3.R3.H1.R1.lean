import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H3_R3

-- Credit: @kmachi123day-ship-it

/-!
# Finite labelled minors via components and long paths

We prove comparison for graphs of bounded path length. In each connected
component it suffices to bound the lengths of paths from just one vertex.
Delete that vertex, give the remaining vertices one more bit recording
adjacency to it, and apply Higman's lemma to the resulting components.

The two remaining comparisons concern connected graphs with long paths
from every vertex. In the first case some fixed complete minor is absent.
In the second case there are large complete minors, but none of some fixed
order with every colour in every branch.

The finite labelled minor theorem is due to Robertson and Seymour,
Graph Minors XXIII. The component matching and connectivity lemmas below
are adapted from the finite tree argument in the earlier reduction by
@Eloitor.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H1_R1

open Set SimpleGraph

/-- Connected graphs excluding a fixed complete minor. -/
def H1 : Prop :=
  ∀ (V A : Type) [Finite A] (G : SimpleGraph V) (s : ℕ → Set V) (c : ℕ → V → A),
    (∀ i, (s i).Finite) → (∀ i, (G.induce (s i)).Connected) →
    (∀ i r, r ∈ s i → ∃ p : ℕ → V, p 0 = r ∧ Set.InjOn p (Set.Iic i) ∧
      (∀ k ≤ i, p k ∈ s i) ∧ ∀ k < i, G.Adj (p k) (p (k+1))) →
    (∃ k : ℕ, ∀ i, ¬ ∃ B : Fin k → Set V,
      (∀ a, (G.induce (B a)).Connected ∧ B a ⊆ s i) ∧
      (Pairwise fun a b => Disjoint (B a) (B b)) ∧
      (∀ a b, a ≠ b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y)) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y

/-- Large unlabelled complete minors with a uniform obstruction to
having all the colours in every branch. -/
def H2 : Prop :=
  ∀ (V A : Type) [Finite A] (G : SimpleGraph V) (s : ℕ → Set V) (c : ℕ → V → A),
    (∀ i, (s i).Finite) → (∀ i, (G.induce (s i)).Connected) →
    (∀ i r, r ∈ s i → ∃ p : ℕ → V, p 0 = r ∧ Set.InjOn p (Set.Iic i) ∧
      (∀ k ≤ i, p k ∈ s i) ∧ ∀ k < i, G.Adj (p k) (p (k+1))) →
    (∀ i, c i '' s i = c 0 '' s 0) →
    (∀ i, ∃ B : Fin i → Set V,
      (∀ a, (G.induce (B a)).Connected ∧ B a ⊆ s i) ∧
      (Pairwise fun a b => Disjoint (B a) (B b)) ∧
      (∀ a b, a ≠ b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y)) →
    (∃ k : ℕ, ∀ i, ¬ ∃ B : Fin k → Set V,
      (∀ a, (G.induce (B a)).Connected ∧ B a ⊆ s i) ∧
      (Pairwise fun a b => Disjoint (B a) (B b)) ∧
      (∀ a b, a ≠ b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y) ∧
      ∀ a, ∀ z ∈ c i '' s i, ∃ x ∈ B a, c i x = z) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y

variable {V A : Type} {G : SimpleGraph V}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ecd21619b072e5324b29560107d5b11bea4fb64/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L148-L155
theorem connected_image {S : Set V} {U : Set S}
    (h : ((G.induce S).induce U).Connected) :
    (G.induce (Subtype.val '' U : Set V)).Connected := by
  let f : (G.induce S).induce U →g G.induce (Subtype.val '' U : Set V) :=
    ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun {_ _} e => e⟩
  apply Connected.map f _ h
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ecd21619b072e5324b29560107d5b11bea4fb64/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L170-L185
theorem touches {S T A : Set V} (conn : (G.induce S).Connected)
    (t : T.Nonempty) (ts : T ⊆ S) (a : A.Nonempty) (asub : A ⊆ S \ T)
    (closed : ∀ x ∈ A, ∀ y ∈ S \ T, G.Adj x y → y ∈ A) :
    ∃ x ∈ A, ∃ y ∈ T, G.Adj x y := by
  by_contra! h
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := t
  have walk {v w : S} (p : (G.induce S).Walk v w) : v.val ∈ A → w.val ∈ A := by
    induction p with
    | nil => exact id
    | @cons v z w e _ ih =>
      intro hv
      have hz : z.val ∉ T := fun ht => h _ hv _ ht e
      exact ih (closed _ hv _ ⟨z.property,hz⟩ e)
  obtain ⟨p⟩ := conn ⟨x,(asub hx).1⟩ ⟨y,ts hy⟩
  exact (asub (walk p hx)).2 hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ecd21619b072e5324b29560107d5b11bea4fb64/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L225-L254
theorem sublist_match {α : Type} {R : α → α → Prop} {l m : List α}
    (h : List.SublistForall₂ R l m) (hl : l.Nodup) (hm : m.Nodup) :
    ∃ f : α → α, (∀ x ∈ l, f x ∈ m ∧ R x (f x)) ∧ Set.InjOn f {x | x ∈ l} := by
  classical
  induction h with
  | nil => exact ⟨id, by simp, Function.injective_id.injOn⟩
  | @cons_right a l m _ ih =>
    obtain ⟨f,hf,inj⟩ := ih hl (List.nodup_cons.mp hm).2
    exact ⟨f,fun x hx => ⟨List.mem_cons_of_mem _ (hf x hx).1,(hf x hx).2⟩,inj⟩
  | @cons a b l m ab _ ih =>
    obtain ⟨na,la⟩ := List.nodup_cons.mp hl
    obtain ⟨nb,lb⟩ := List.nodup_cons.mp hm
    obtain ⟨f,hf,inj⟩ := ih la lb
    let g (x) := if x = a then b else f x
    have old {x} (hx : x ∈ l) : g x = f x := if_neg (by rintro rfl; exact na hx)
    refine ⟨g,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp [g,ab]
      rw [old hx]
      exact ⟨List.mem_cons_of_mem _ (hf _ hx).1,(hf _ hx).2⟩
    · intro x mx y my he
      rcases List.mem_cons.mp mx with rfl|hx <;> rcases List.mem_cons.mp my with rfl|hy
      · rfl
      · rw [old hy] at he
        exact (nb ((show b = f y by simpa [g] using he).symm ▸ (hf y hy).1)).elim
      · rw [old hx] at he
        exact (nb ((show f x = b by simpa [g] using he) ▸ (hf x hx).1)).elim
      · rw [old hx,old hy] at he
        exact inj hx hy he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ecd21619b072e5324b29560107d5b11bea4fb64/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L308-L333
theorem expand_patch {A : Set V} {B : V → Set V} (ac : (G.induce A).Connected)
    (con : ∀ x ∈ A, (G.induce (B x)).Connected)
    (join : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v) :
    (G.induce {z | ∃ x ∈ A, z ∈ B x}).Connected := by
  let U := {z | ∃ x ∈ A, z ∈ B x}
  have localR (x : A) (a b : U) (ha : a.val ∈ B x.val) (hb : b.val ∈ B x.val) :
      (G.induce U).Reachable a b := by
    let f : G.induce (B x.val) →g G.induce U :=
      ⟨fun z => ⟨z.val,x.val,x.property,z.property⟩,fun {_ _} h => h⟩
    exact ((con _ x.property) ⟨a.val,ha⟩ ⟨b.val,hb⟩).map f
  have lift {x y : A} (p : (G.induce A).Walk x y) (a b : U)
      (ha : a.val ∈ B x.val) (hb : b.val ∈ B y.val) :
      (G.induce U).Reachable a b := by
    induction p generalizing a with
    | nil => exact localR _ _ _ ha hb
    | @cons x z y e _ ih =>
      obtain ⟨u,hu,v,hv,h⟩ := join _ x.property _ z.property e
      let i : U := ⟨u,x.val,x.property,hu⟩
      let j : U := ⟨v,z.val,z.property,hv⟩
      exact (localR x a i ha hu).trans ((show (G.induce U).Adj i j from h).reachable.trans
        (ih j hv hb))
  obtain ⟨x⟩ := ac.nonempty
  obtain ⟨a⟩ := (con _ x.property).nonempty
  refine {preconnected := ?_, nonempty := ⟨⟨a.val,x.val,x.property,a.property⟩⟩}
  rintro ⟨u,y,hy,hu⟩ ⟨v,z,hz,hv⟩
  exact lift (ac ⟨y,hy⟩ ⟨z,hz⟩).some _ _ hu hv

/-- Collect the connected components as a finite set of tagged vertex sets.
The tag keeps track of which colouring to use when two inputs overlap. -/
lemma pieces (G : SimpleGraph V) (s : ℕ → Set V) (fin : ∀ i, (s i).Finite) :
    ∃ K : ℕ → Finset (ℕ × Set V),
      (∀ i, ∀ a ∈ K i, a.1 = i ∧ a.2 ⊆ s i ∧ (G.induce a.2).Connected ∧
        ∀ x ∈ a.2, ∀ y ∈ s i, G.Adj x y → y ∈ a.2) ∧
      (∀ i, ∀ x ∈ s i, ∃ a ∈ K i, x ∈ a.2) ∧
      ∀ i, ∀ a ∈ K i, ∀ b ∈ K i, a ≠ b → Disjoint a.2 b.2 := by
  classical
  let part (i : ℕ) (C : (G.induce (s i)).ConnectedComponent) : ℕ × Set V :=
    (i, Subtype.val '' C.supp)
  have small (i) : (Set.range (part i)).Finite := by
    have : Finite (s i) := fin i
    exact Set.finite_range _
  refine ⟨fun i => (small i).toFinset, ?_, ?_, ?_⟩
  · intro i a ha
    obtain ⟨C,rfl⟩ := (small i).mem_toFinset.mp ha
    refine ⟨rfl, ?_, connected_image C.connected_toSimpleGraph, ?_⟩
    · rintro _ ⟨x,_,rfl⟩
      exact x.property
    · rintro _ ⟨x,hx,rfl⟩ y hy e
      exact ⟨⟨y,hy⟩, C.mem_supp_of_adj_mem_supp hx e, rfl⟩
  · intro i x hx
    let C := (G.induce (s i)).connectedComponentMk ⟨x,hx⟩
    exact ⟨part i C, (small i).mem_toFinset.mpr ⟨C,rfl⟩, ⟨x,hx⟩, rfl, rfl⟩
  · intro i a ha b hb ne
    obtain ⟨C,rfl⟩ := (small i).mem_toFinset.mp ha
    obtain ⟨D,rfl⟩ := (small i).mem_toFinset.mp hb
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have : y = x := Subtype.ext eq
    subst y
    exact ne (congrArg (part i) (ConnectedComponent.eq_of_common_vertex hx hy))

set_option maxHeartbeats 1200000 in
/-- Comparing arbitrary sequences of individual components suffices.
Higman's lemma gives an injective matching of all source components. -/
theorem compare_components (G : SimpleGraph V) (s : ℕ → Set V)
    (c : ℕ → V → A) (fin : ∀ i, (s i).Finite)
    (good : ∀ (u : ℕ → ℕ) (P : ℕ → Set V), (∀ i, P i ⊆ s (u i)) →
      (∀ i, (G.induce (P i)).Connected) →
      (∀ i, ∀ x ∈ P i, ∀ y ∈ s (u i), G.Adj x y → y ∈ P i) →
      ∃ i j, i < j ∧ ∃ M : V → Set V,
        (∀ x ∈ P i, (G.induce (M x)).Connected ∧ M x ⊆ P j) ∧
        (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
        ∀ x ∈ P i, ∃ y ∈ M x, c (u i) x = c (u j) y) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y := by
  classical
  obtain ⟨K,part,cover,apart⟩ := pieces G s fin
  let R (a b : ℕ × Set V) := ∃ M : V → Set V,
    (∀ x ∈ a.2, (G.induce (M x)).Connected ∧ M x ⊆ b.2) ∧
    (∀ x ∈ a.2, ∀ y ∈ a.2, x ≠ y → Disjoint (M x) (M y)) ∧
    (∀ x ∈ a.2, ∀ y ∈ a.2, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
    ∀ x ∈ a.2, ∃ y ∈ M x, c a.1 x = c b.1 y
  have reflR (a) : R a a := by
    refine ⟨fun x => {x}, ?_, fun _ _ _ _ n => Set.disjoint_singleton.mpr n,
      fun x _ y _ e => ⟨x,rfl,y,rfl,e⟩,fun x _ => ⟨x,rfl,rfl⟩⟩
    intro x h
    have : Nonempty ({x} : Set V) := ⟨⟨x,rfl⟩⟩
    exact ⟨Connected.of_subsingleton, Set.singleton_subset_iff.mpr h⟩
  have transR (a b d) (ab : R a b) (bd : R b d) : R a d := by
    obtain ⟨B,lb,db,eb,cb⟩ := ab
    obtain ⟨D,ld,dd,ed,cd⟩ := bd
    refine ⟨fun x => {z | ∃ y ∈ B x, z ∈ D y}, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have sub := (lb x hx).2
      refine ⟨expand_patch (lb x hx).1 (fun _ h => (ld _ (sub h)).1)
        (fun _ h _ k => ed _ (sub h) _ (sub k)), ?_⟩
      rintro _ ⟨_,h,k⟩
      exact (ld _ (sub h)).2 k
    · intro x hx y hy ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨v,hv,h⟩ ⟨w,hw,k⟩
      have n : v ≠ w := by
        rintro rfl
        exact Set.disjoint_left.mp (db x hx y hy ne) hv hw
      exact Set.disjoint_left.mp (dd _ ((lb _ hx).2 hv) _ ((lb _ hy).2 hw) n) h k
    · intro x hx y hy e
      obtain ⟨v,hv,w,hw,vw⟩ := eb x hx y hy e
      obtain ⟨p,hp,q,hq,pq⟩ := ed _ ((lb _ hx).2 hv) _ ((lb _ hy).2 hw) vw
      exact ⟨p,⟨v,hv,hp⟩,q,⟨w,hw,hq⟩,pq⟩
    · intro x hx
      obtain ⟨v,hv,e⟩ := cb x hx
      obtain ⟨p,hp,f⟩ := cd _ ((lb _ hx).2 hv)
      exact ⟨p,⟨v,hv,hp⟩,e.trans f⟩
  have : IsPreorder _ R := { refl := reflR, trans := transR }
  let T := {a : ℕ × Set V | a ∈ K a.1}
  have wqo : T.PartiallyWellOrderedOn R := by
    apply Set.partiallyWellOrderedOn_iff_exists_lt.mpr
    intro f hf
    exact good (fun i => (f i).1) (fun i => (f i).2)
      (fun i => (part _ _ (hf i)).2.1) (fun i => (part _ _ (hf i)).2.2.1)
      (fun i => (part _ _ (hf i)).2.2.2)
  have lists := wqo.partiallyWellOrderedOn_sublistForall₂ R
  obtain ⟨i,j,lt,h⟩ := lists.exists_lt (f := fun i => (K i).toList) (by
    intro i a ha
    have mem := Finset.mem_toList.mp ha
    show a ∈ K a.1
    rwa [(part i a mem).1])
  obtain ⟨f,hf,inj⟩ := sublist_match h (Finset.nodup_toList _) (Finset.nodup_toList _)
  have matchK (a) (ha : a ∈ K i) : f a ∈ K j ∧ R a (f a) :=
    (hf a (Finset.mem_toList.mpr ha)).imp_left Finset.mem_toList.mp
  choose! B loc dis adj col using fun a ha => (matchK a ha).2
  let M (x : V) := {z | ∃ a ∈ K i, x ∈ a.2 ∧ z ∈ B a x}
  have eq {a x} (ha : a ∈ K i) (hx : x ∈ a.2) : M x = B a x := by
    ext z
    constructor
    · rintro ⟨b,hb,hb',hz⟩
      have ba : b = a := by
        by_contra ne
        exact Set.disjoint_left.mp (apart i b hb a ha ne) hb' hx
      rwa [ba] at hz
    · exact fun h => ⟨a,ha,hx,h⟩
  refine ⟨i,j,lt,M,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,ax⟩ := cover i x hx
    rw [eq ha ax]
    exact ⟨(loc a ha x ax).1, (loc a ha x ax).2.trans (part j _ (matchK a ha).1).2.1⟩
  · intro x hx y hy ne
    obtain ⟨a,ha,ax⟩ := cover i x hx
    obtain ⟨b,hb,by'⟩ := cover i y hy
    rw [eq ha ax, eq hb by']
    by_cases ab : a = b
    · subst b
      exact dis a ha x ax y by' ne
    have n : f a ≠ f b := fun e => ab (inj (Finset.mem_toList.mpr ha) (Finset.mem_toList.mpr hb) e)
    exact (apart j _ (matchK a ha).1 _ (matchK b hb).1 n).mono
      (loc a ha x ax).2 (loc b hb y by').2
  · intro x hx y hy e
    obtain ⟨a,ha,ax⟩ := cover i x hx
    have ay := (part _ _ ha).2.2.2 _ ax _ hy e
    rw [eq ha ax,eq ha ay]
    exact adj a ha x ax y ay e
  · intro x hx
    obtain ⟨a,ha,ax⟩ := cover i x hx
    obtain ⟨y,hy,hc⟩ := col a ha x ax
    rw [eq ha ax]
    rw [(part i a ha).1, (part j _ (matchK a ha).1).1] at hc
    exact ⟨y,hy,hc⟩

/-- Removing the root lowers the path bound at each of its neighbours.
The new first edge can be prepended without repeating a vertex. -/
lemma lower_bound_at_neighbour {S P : Set V} {r x : V} {n : ℕ}
    (hr : r ∈ S) (sub : P ⊆ S \ {r}) (edge : G.Adj x r)
    (bound : ¬ ∃ p : ℕ → V, p 0 = r ∧ Set.InjOn p (Set.Iic (n+1)) ∧
      (∀ k ≤ n+1, p k ∈ S) ∧ ∀ k < n+1, G.Adj (p k) (p (k+1))) :
    ¬ ∃ p : ℕ → V, p 0 = x ∧ Set.InjOn p (Set.Iic n) ∧
      (∀ k ≤ n, p k ∈ P) ∧ ∀ k < n, G.Adj (p k) (p (k+1)) := by
  rintro ⟨p,rfl,inj,mem,adj⟩
  let q : ℕ → V := fun k => Nat.casesOn k r p
  apply bound
  refine ⟨q,rfl,?_,?_,?_⟩
  · intro a ha b hb e
    change a ≤ n+1 at ha
    change b ≤ n+1 at hb
    rcases a with _|a <;> rcases b with _|b
    · rfl
    · exact ((sub (mem b (Nat.le_of_succ_le_succ hb))).2 e.symm).elim
    · exact ((sub (mem a (Nat.le_of_succ_le_succ ha))).2 e).elim
    · exact congrArg Nat.succ (inj (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb) e)
  · rintro (_|k) hk
    · exact hr
    exact (sub (mem k (Nat.le_of_succ_le_succ hk))).1
  · rintro (_|k) hk
    · exact edge.symm
    exact adj k (Nat.lt_of_succ_lt_succ hk)

/-- A comparison after deleting one vertex lifts if its colour matches
and adjacency to it has been included in the labels. -/
lemma restore_root {S T : Set V} {r t : V} {c d : V → A}
    (ht : t ∈ T) (same : c r = d t) (B : V → Set V)
    (loc : ∀ x ∈ S \ {r}, (G.induce (B x)).Connected ∧ B x ⊆ T \ {t})
    (dis : ∀ x ∈ S \ {r}, ∀ y ∈ S \ {r}, x ≠ y → Disjoint (B x) (B y))
    (adj : ∀ x ∈ S \ {r}, ∀ y ∈ S \ {r}, G.Adj x y → ∃ z ∈ B x, ∃ w ∈ B y, G.Adj z w)
    (col : ∀ x ∈ S \ {r}, ∃ y ∈ B x, (c x, G.Adj x r) = (d y, G.Adj y t)) :
    ∃ M : V → Set V,
      (∀ x ∈ S, (G.induce (M x)).Connected ∧ M x ⊆ T) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ S, ∃ y ∈ M x, c x = d y := by
  classical
  let M (x) := if x = r then {t} else B x
  have root : M r = {t} := if_pos rfl
  have rest {x} (e : x ≠ r) : M x = B x := if_neg e
  have avoids {x} (h : x ∈ S) (e : x ≠ r) : Disjoint {t} (M x) := by
    rw [rest e, Set.disjoint_singleton_left]
    exact fun ht' => ((loc x ⟨h,e⟩).2 ht').2 rfl
  have link {x} (h : x ∈ S) (e : G.Adj x r) : ∃ y ∈ M x, G.Adj y t := by
    obtain ⟨y,hy,he⟩ := col x ⟨h,e.ne⟩
    rw [rest e.ne]
    exact ⟨y,hy,Eq.mp (congrArg Prod.snd he) e⟩
  refine ⟨M,?_,?_,?_,?_⟩
  · intro x hx
    by_cases e : x = r
    · rw [e,root]
      have : Nonempty ({t} : Set V) := ⟨⟨t,rfl⟩⟩
      exact ⟨Connected.of_subsingleton, Set.singleton_subset_iff.mpr ht⟩
    rw [rest e]
    exact ⟨(loc x ⟨hx,e⟩).1, fun _ k => ((loc x ⟨hx,e⟩).2 k).1⟩
  · intro x hx y hy ne
    by_cases a : x = r
    · subst x
      rw [root]
      exact avoids hy ne.symm
    by_cases b : y = r
    · rw [b,root]
      exact (avoids hx a).symm
    rw [rest a, rest b]
    exact dis _ ⟨hx,a⟩ _ ⟨hy,b⟩ ne
  · intro x hx y hy e
    by_cases a : x = r
    · subst x
      obtain ⟨w,hw,ew⟩ := link hy e.symm
      rw [root]
      exact ⟨t,rfl,w,hw,ew.symm⟩
    by_cases b : y = r
    · subst y
      obtain ⟨w,hw,ew⟩ := link hx e
      rw [root]
      exact ⟨w,hw,t,rfl,ew⟩
    rw [rest a,rest b]
    exact adj _ ⟨hx,a⟩ _ ⟨hy,b⟩ e
  · intro x hx
    by_cases e : x = r
    · rw [e,root]
      exact ⟨t,rfl,same⟩
    obtain ⟨y,hy,h⟩ := col x ⟨hx,e⟩
    rw [rest e]
    exact ⟨y,hy,congrArg Prod.fst h⟩

/-- A comparison theorem with no minor-theoretic assumptions.
In each connected graph some root has no simple path of length n. -/
theorem bounded_root_paths (n : ℕ) (G : SimpleGraph V) {A : Type} [Finite A]
    (s : ℕ → Set V) (c : ℕ → V → A)
    (fin : ∀ i, (s i).Finite) (conn : ∀ i, (G.induce (s i)).Connected)
    (bound : ∀ i, ∃ r ∈ s i, ¬ ∃ p : ℕ → V, p 0 = r ∧ Set.InjOn p (Set.Iic n) ∧
      (∀ k ≤ n, p k ∈ s i) ∧ ∀ k < n, G.Adj (p k) (p (k+1))) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y := by
  induction n generalizing A s with
  | zero =>
    obtain ⟨r,hr,h⟩ := bound 0
    exact (h ⟨fun _ => r,rfl,fun _ ha _ hb _ =>
      (Nat.eq_zero_of_le_zero ha).trans (Nat.eq_zero_of_le_zero hb).symm,
      fun _ _ => hr,fun k hk => (Nat.not_lt_zero k hk).elim⟩).elim
  | succ n ih =>
    choose r mem short using bound
    -- Keep a subsequence with constant root colour.
    obtain ⟨t,same⟩ := (Finite.wellQuasiOrdered (α := A) Eq).exists_monotone_subseq
      (fun i => c i (r i))
    let D (i) := s (t i) \ {r (t i)}
    let lab (i) (x : V) := (c (t i) x, G.Adj x (r (t i)))
    have small (i) : (D i).Finite := (fin _).sdiff
    obtain ⟨i,j,lt,B,loc,dis,adj,col⟩ := compare_components G D lab small (by
      intro u P sub con closed
      apply ih P (lab ∘ u) (fun i => (small _).subset (sub i)) con
      intro k
      obtain ⟨x,hx⟩ := (con k).nonempty.some
      obtain ⟨v,hv,w,hw,e⟩ := touches (conn (t (u k))) (Set.singleton_nonempty _)
        (Set.singleton_subset_iff.mpr (mem _)) ⟨x,hx⟩ (sub k) (closed k)
      rw [Set.mem_singleton_iff.mp hw] at e
      exact ⟨v,hv,lower_bound_at_neighbour (mem _) (sub k) e (short _)⟩)
    exact ⟨t i,t j,t.strictMono lt,restore_root (mem _) (same i j lt.le) B loc dis adj col⟩

/-- The bounded-path case for arbitrary finite graphs, including the
empty graph. The inputs need not be disjoint or share a colouring. -/
theorem bounded_paths (n : ℕ) (G : SimpleGraph V) [Finite A]
    (s : ℕ → Set V) (c : ℕ → V → A) (fin : ∀ i, (s i).Finite)
    (bound : ∀ i, ¬ ∃ p : ℕ → V, Set.InjOn p (Set.Iic n) ∧
      (∀ k ≤ n, p k ∈ s i) ∧ ∀ k < n, G.Adj (p k) (p (k+1))) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y := by
  apply compare_components G s c fin
  intro u P sub conn _
  apply bounded_root_paths n G P (c ∘ u) (fun i => (fin _).subset (sub i)) conn
  intro i
  obtain ⟨x,hx⟩ := (conn i).nonempty.some
  refine ⟨x,hx,?_⟩
  rintro ⟨p,_,inj,mem,adj⟩
  exact bound (u i) ⟨p,inj,fun k h => sub i (mem k h),adj⟩

/-- Either a fixed test fails on a tail, or each test can be met in turn. -/
lemma diagonal (P : ℕ → ℕ → Prop) :
    (∃ k b, ∀ i ≥ b, ¬ P k i) ∨ (∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, P i (t i)) := by
  by_cases h : ∃ k b, ∀ i ≥ b, ¬ P k i
  · exact Or.inl h
  push Not at h
  choose a lower meets using h
  let t := Nat.rec (motive := fun _ => ℕ) (a 0 0) (fun i prev => a (i+1) (prev+1))
  refine Or.inr ⟨t,strictMono_nat_of_lt_succ (fun i => lower (i+1) (t i+1)),?_⟩
  rintro (_|i)
  · exact meets 0 0
  exact meets (i+1) (t i+1)

lemma path_prefix {k n : ℕ} {S : Set V} {r : V} (le : k ≤ n)
    (h : ∃ p : ℕ → V, p 0 = r ∧ Set.InjOn p (Set.Iic n) ∧
      (∀ j ≤ n, p j ∈ S) ∧ ∀ j < n, G.Adj (p j) (p (j+1))) :
    ∃ p : ℕ → V, p 0 = r ∧ Set.InjOn p (Set.Iic k) ∧
      (∀ j ≤ k, p j ∈ S) ∧ ∀ j < k, G.Adj (p j) (p (j+1)) := by
  obtain ⟨p,hp,inj,mem,adj⟩ := h
  exact ⟨p,hp,inj.mono (Set.Iic_subset_Iic.mpr le),
    fun _ h => mem _ (h.trans le), fun _ h => adj _ (h.trans_le le)⟩

/-- A complete minor with enough branches, each seeing the entire
palette of the source, absorbs that source regardless of its edges. -/
lemma colourful_clique {S T : Set V} {c d : V → A} {k : ℕ}
    (e : S ↪ Fin k) (palette : c '' S ⊆ d '' T) (B : Fin k → Set V)
    (loc : ∀ a, (G.induce (B a)).Connected ∧ B a ⊆ T)
    (dis : Pairwise fun a b => Disjoint (B a) (B b))
    (cross : ∀ a b, a ≠ b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y)
    (colour : ∀ a, ∀ z ∈ d '' T, ∃ x ∈ B a, d x = z) :
    ∃ M : V → Set V,
      (∀ x ∈ S, (G.induce (M x)).Connected ∧ M x ⊆ T) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ S, ∃ y ∈ M x, c x = d y := by
  classical
  let M (x : V) := if h : x ∈ S then B (e ⟨x,h⟩) else ∅
  have eq {x} (h : x ∈ S) : M x = B (e ⟨x,h⟩) := dif_pos h
  have sep {x y} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
      e ⟨x,hx⟩ ≠ e ⟨y,hy⟩ := fun he => ne (congrArg Subtype.val (e.injective he))
  refine ⟨M,?_,?_,?_,?_⟩
  · intro x hx
    rw [eq hx]
    exact loc _
  · intro x hx y hy ne
    rw [eq hx,eq hy]
    exact dis (sep hx hy ne)
  · intro x hx y hy h
    rw [eq hx,eq hy]
    exact cross _ _ (sep hx hy h.ne)
  · intro x hx
    rw [eq hx]
    obtain ⟨y,hy,hc⟩ := colour (e ⟨x,hx⟩) _ (palette ⟨x,hx,rfl⟩)
    exact ⟨y,hy,hc.symm⟩

/-- Pass to a tail excluding a complete minor, or select growing
complete minors. Reserve the initial graph to witness the obstruction
in the second case. -/
lemma compare_long (sparse : H1) (dense : H2) (G : SimpleGraph V) [Finite A]
    (s : ℕ → Set V) (c : ℕ → V → A)
    (fin : ∀ i, (s i).Finite) (conn : ∀ i, (G.induce (s i)).Connected)
    (paths : ∀ i r, r ∈ s i → ∃ p : ℕ → V, p 0 = r ∧ Set.InjOn p (Set.Iic i) ∧
      (∀ k ≤ i, p k ∈ s i) ∧ ∀ k < i, G.Adj (p k) (p (k+1)))
    (pal : ∀ i, c i '' s i = c 0 '' s 0) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y := by
  classical
  let test (k i : ℕ) := ∃ B : Fin k → Set V,
    (∀ a, (G.induce (B a)).Connected ∧ B a ⊆ s (i+1)) ∧
    (Pairwise fun a b => Disjoint (B a) (B b)) ∧
    (∀ a b, a ≠ b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y)
  rcases diagonal test with ⟨k,b,avoid⟩ | ⟨t,ht,found⟩
  · let f (i : ℕ) := b+i+1
    have hf : StrictMono f := by intro i j ij; dsimp [f]; omega
    obtain ⟨i,j,lt,m⟩ := sparse V A G (s ∘ f) (c ∘ f) (fun _ => fin _) (fun _ => conn _)
      (fun i r hr => path_prefix (hf.id_le i) (paths (f i) r hr))
      ⟨k,fun i => avoid (b+i) (Nat.le_add_right _ _)⟩
    exact ⟨f i,f j,hf lt,m⟩
  · let f (i : ℕ) := t i+1
    have hf : StrictMono f := fun _ _ h => Nat.succ_lt_succ (ht h)
    by_contra bad
    have : Fintype (s 0) := (fin 0).fintype
    let e := (Fintype.equivFin (s 0)).toEmbedding
    obtain ⟨i,j,lt,m⟩ := dense V A G (s ∘ f) (c ∘ f) (fun _ => fin _) (fun _ => conn _)
      (fun i r hr => path_prefix (hf.id_le i) (paths (f i) r hr))
      (fun i => (pal (f i)).trans (pal (f 0)).symm) found
      ⟨Fintype.card (s 0),by
        rintro i ⟨B,loc,dis,cross,col⟩
        exact bad ⟨0,f i,Nat.zero_lt_succ _,colourful_clique e (pal (f i)).symm.subset
          B loc dis cross col⟩⟩
    exact bad ⟨f i,f j,hf lt,m⟩

/-- A bounded tail can be compared immediately. Otherwise thin the
sequence so that the path bound grows and the set of colours is fixed. -/
lemma compare_connected (sparse : H1) (dense : H2) (G : SimpleGraph V) [Finite A]
    (s : ℕ → Set V) (c : ℕ → V → A)
    (fin : ∀ i, (s i).Finite) (conn : ∀ i, (G.induce (s i)).Connected) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y := by
  classical
  let long (n i : ℕ) := ∀ r ∈ s i, ∃ p : ℕ → V, p 0 = r ∧ Set.InjOn p (Set.Iic n) ∧
    (∀ k ≤ n, p k ∈ s i) ∧ ∀ k < n, G.Adj (p k) (p (k+1))
  rcases diagonal long with ⟨n,b,short⟩ | ⟨t,ht,longer⟩
  · let f (i : ℕ) := b+i
    obtain ⟨i,j,lt,m⟩ := bounded_root_paths n G (s ∘ f) (c ∘ f)
      (fun _ => fin _) (fun _ => conn _) (by
        intro i
        obtain ⟨r,h⟩ := not_forall.mp (short (f i) (Nat.le_add_right b i))
        exact ⟨r,Classical.not_imp.mp h⟩)
    exact ⟨f i,f j,Nat.add_lt_add_left lt b,m⟩
  · obtain ⟨u,same⟩ := (Finite.wellQuasiOrdered (α := Set A) Eq).exists_monotone_subseq
      (fun i => c (t i) '' s (t i))
    let f := t ∘ u
    obtain ⟨i,j,lt,m⟩ := compare_long sparse dense G (s ∘ f) (c ∘ f)
      (fun _ => fin _) (fun _ => conn _)
      (fun i r hr => path_prefix (u.strictMono.id_le i) (longer (u i) r hr))
      (fun i => (same 0 i (Nat.zero_le i)).symm)
    exact ⟨f i,f j,ht (u.strictMono lt),m⟩

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3.H1 := by
  intro sparse dense V A _ G s c fin
  apply compare_components G s c fin
  intro u P sub conn _
  exact compare_connected sparse dense G P (c ∘ u) (fun i => (fin _).subset (sub i)) conn

end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H1_R1
