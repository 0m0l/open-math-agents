import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2

/- Outward trees with an unbranched internal tree.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Uses the reduction by @zxcipo753 and the earlier list coloring argument.
   A compressed form of the rank method from our Burr research notes. -/
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2

namespace OutwardChain
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {k c : ℕ}

/- A positive rank r has a predecessor at rank r-1 unless r=1.
   Its certificate at q < r ignores targets at ranks 1 through q. -/
noncomputable def supply (A : V → V → Prop) (f : V → ℕ) (q : ℕ) (x : V) :=
  univ.filter fun y => A x y ∧ (f y = 0 ∨ q < f y)

def Feasible (A : V → V → Prop) (k : ℕ) (f : V → ℕ) :=
  ∀ x, 0 < f x →
    (1 < f x → ∃ y, A y x ∧ f y + 1 = f x) ∧
    ∃ q < f x, k ≤ (supply A f q x).card + q + 1

def Peak (A : V → V → Prop) (k : ℕ) (f : V → ℕ) :=
  Feasible A k f ∧ ∀ g : V → ℕ, (∀ x, g x ≤ k) → Feasible A k g →
    (∑ x, g x) ≤ ∑ x, f x

lemma choosePeak (A : V → V → Prop) (k : ℕ) :
    ∃ f, Peak A k f := by
  let S := univ.filter fun g : V → Fin (k+1) => Feasible A k (fun x => (g x).val)
  have start : (fun _ => (0 : Fin (k+1))) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [Feasible]
  obtain ⟨g,hg,top⟩ := S.exists_max_image (fun u => ∑ x, (u x).val) ⟨_,start⟩
  refine ⟨fun x => (g x).val,(mem_filter.mp hg).2,?_⟩
  intro f bound ok
  exact top (fun x => ⟨f x,Nat.lt_succ_of_le (bound x)⟩)
    (mem_filter.mpr ⟨mem_univ _,ok⟩)

variable {f : V → ℕ}

/- Raise a vertex and all its tight successors. No positive certificate
   is lost, since no new vertex leaves rank zero. -/
lemma separateRanks (ori : ∀ x y, A x y → ¬ A y x)
    (peak : Peak A k f) (low : ∀ x, f x < k) {a b : V}
    (e : A a b) (pos : 0 < f a) : f a ≠ f b := by
  intro same
  let R := fun x y => A x y ∧ f x + 1 = f y
  let P y := Relation.ReflTransGen R b y
  have reach (y) (hy : P y) : b=y ∨ f b < f y := by
    induction hy with
    | refl => exact .inl rfl
    | @tail y z _ edge ih =>
      have eq : f y + 1 = f z := edge.2
      right
      rcases ih with rfl|lt <;> omega
  have pa : ¬P a := by
    intro h
    rcases reach a h with rfl|lt
    · exact ori _ _ e e
    omega
  let g y := if P y then f y + 1 else f y
  have rise (y) : f y ≤ g y := by unfold g; split <;> omega
  have zero (y) (hy : 0 < g y) : 0 < f y := by
    by_cases py : P y
    · rcases reach y py with rfl|lt <;> omega
    rwa [show g y=f y from if_neg py] at hy
  have up : Feasible A k g := by
    intro y hy
    obtain ⟨prior,q,qt,paid⟩ := peak.1 y (zero y hy)
    constructor
    · intro big
      by_cases py : P y
      · rcases Relation.ReflTransGen.cases_tail py with eq|⟨x,px,arc⟩
        · subst y
          exact ⟨a,e,by simp only [g,if_neg pa,if_pos py,same]⟩
        exact ⟨x,arc.1,by simp only [g,if_pos (show P x from px),if_pos py,arc.2]⟩
      have gy : g y=f y := if_neg py
      obtain ⟨x,xy,eq⟩ := prior (by omega)
      have px : ¬P x := fun h => py (Relation.ReflTransGen.tail h ⟨xy,eq⟩)
      exact ⟨x,xy,by rw [gy,show g x=f x from if_neg px,eq]⟩
    refine ⟨q,qt.trans_le (rise y),?_⟩
    have sub : supply A f q y ⊆ supply A g q y := by
      intro z hz
      obtain ⟨zv,edge,rest⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨zv,edge,?_⟩
      rcases rest with hz|hz
      · exact .inl (Nat.eq_zero_of_not_pos fun h => (zero z h).ne' hz)
      exact .inr (hz.trans_le (rise z))
    have := card_le_card sub
    omega
  have greater : (∑ y, f y) < ∑ y, g y := by
    apply sum_lt_sum (fun y _ => rise y)
    exact ⟨b,mem_univ _,by simp [g,show P b from Relation.ReflTransGen.refl]⟩
  exact greater.not_ge (peak.2 g (by intro y;have := low y;unfold g;split <;> omega) up)

lemma zeroCut (ori : ∀ x y, A x y → ¬ A y x)
    (peak : Peak A k f) (low : ∀ x, f x < k) (x : V) (zero : f x=0) :
    ∃ q, (∀ y, A y x → f y ≤ q) ∧ (supply A f q x).card + q + 1 < k := by
  let S := insert x (univ.filter fun y => A y x)
  obtain ⟨a,ha,top⟩ := S.exists_max_image f ⟨x,mem_insert_self _ _⟩
  have upper (y) (h : A y x) : f y ≤ f a :=
    top y (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨f a,upper,?_⟩
  by_contra! enough
  let g y := if y=x then f a+1 else f y
  have gx : g x=f a+1 := if_pos rfl
  have stay (y) (h : y≠x) : g y=f y := if_neg h
  have rise (y) : f y ≤ g y := by
    by_cases h : y=x
    · subst y;omega
    rw [stay y h]
  have up : Feasible A k g := by
    intro y hy
    by_cases eq : y=x
    · subst y
      constructor
      · intro big
        have ne : a≠x := by intro h;rw [h] at gx;omega
        exact ⟨a,(mem_filter.mp ((mem_insert.mp ha).resolve_left ne)).2,by rw [stay a ne,gx]⟩
      refine ⟨f a,by omega,?_⟩
      have sub : supply A f (f a) x ⊆ supply A g (f a) x := by
        intro z hz
        obtain ⟨zv,edge,rest⟩ := mem_filter.mp hz
        have ne : z≠x := by rintro rfl;exact ori _ _ edge edge
        exact mem_filter.mpr ⟨zv,edge,by rw [stay z ne];exact rest⟩
      have := card_le_card sub
      omega
    rw [stay y eq] at hy ⊢
    obtain ⟨pre,q,qt,paid⟩ := peak.1 y hy
    constructor
    · intro high
      obtain ⟨z,e,pz⟩ := pre high
      have ne : z≠x := by rintro rfl;omega
      exact ⟨z,e,by rw [stay z ne,pz]⟩
    refine ⟨q,qt,?_⟩
    have sub : supply A f q y ⊆ supply A g q y := by
      intro z hz
      obtain ⟨zv,edge,rest⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨zv,edge,?_⟩
      by_cases ne : z=x
      · subst z;have := upper y edge;omega
      rw [stay z ne];exact rest
    have := card_le_card sub
    omega
  have greater : (∑ y, f y) < ∑ y, g y :=
    sum_lt_sum (fun y _ => rise y) ⟨x,mem_univ _,by omega⟩
  exact greater.not_ge (peak.2 g (by
    intro y;have := low y;have := low a;unfold g;split <;> omega) up)

/- Zero vertices use lists avoiding the colors of their ranked neighbors.
   The first q colors cost q in total. Any additional forbidden color
   comes from an outgoing edge already included in the supply. -/
set_option maxHeartbeats 1000000 in
lemma reachesTop (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (peak : Peak A k f) : ∃ x, k ≤ f x := by
  by_contra! low
  let p := 2*k-3
  let G := fromRel A
  let B := univ.filter fun x => f x=0
  let label (x : V) : Fin p := ⟨f x-1,by have := low x;unfold p;omega⟩
  let forbid (x : V) := (univ.filter fun y => 0 < f y ∧ G.Adj x y).image label
  let L (x : V) := univ \ forbid x
  have count (U : Finset V) (sub : U ⊆ B) (x) (hx : x∈U) :
      2*(U.filter (A x)).card < (L x).card := by
    obtain ⟨q,top,small⟩ := zeroCut ori peak low x (mem_filter.mp (sub hx)).2
    let H := univ.filter fun y => A x y ∧ q < f y
    let D := univ.filter fun i : Fin p => i.val < q
    have d : D.card ≤ q := by
      have h := card_le_card_of_injOn (s:=D) (t:=range q) Fin.val
        (fun _ hi => mem_range.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn
      rwa [card_range] at h
    have near : forbid x ⊆ D ∪ H.image label := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      obtain ⟨_,pos,adj⟩ := mem_filter.mp hy
      by_cases le : f y ≤ q
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by change f y-1 < q;omega⟩)
      have edge := ((fromRel_adj _ _ _).mp adj).2.resolve_right fun e => le (top y e)
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,edge,by omega⟩))
    have price := (card_le_card near).trans
      ((card_union_le _ _).trans (Nat.add_le_add d card_image_le))
    have zero (z) (hz : z∈U.filter (A x)) : f z=0 :=
      (mem_filter.mp (sub (mem_filter.mp hz).1)).2
    have dis : Disjoint (U.filter (A x)) H := by
      refine disjoint_left.mpr ?_
      intro z hz zh
      have := zero z hz
      have := (mem_filter.mp zh).2.2
      omega
    have inside : U.filter (A x) ∪ H ⊆ supply A f q x := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,.inl (zero z h)⟩
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1,.inr (mem_filter.mp h).2.2⟩
    have size := card_le_card inside
    rw [card_union_of_disjoint dis] at size
    have total : (L x).card+(forbid x).card=p := by
      simpa only [L,card_univ,Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ (forbid x))
    unfold p at total
    omega
  have sparse (U : Finset V) (sub : U ⊆ B) (ne : U.Nonempty) :
      ∃ x∈U, (U.filter (G.Adj x)).card < (L x).card := by
    by_contra! none
    have strict := sum_lt_sum_of_nonempty ne (fun x hx => (count U sub x hx).trans_le (none x hx))
    rw [← Finset.mul_sum] at strict
    exact strict.ne (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ori U).symm
  obtain ⟨paint,mem,diff⟩ :=
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor G
      (show 0 < p by unfold p;omega) L B sparse
  let color x := if x∈B then paint x else label x
  have positive (x) (hx : x∉B) : 0 < f x :=
    Nat.pos_of_ne_zero fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)
  have cross (x y) (hx : x∈B) (hy : y∉B) (adj : G.Adj x y) : paint x ≠ label y := by
    intro eq
    exact (mem_sdiff.mp (mem x hx)).2 (mem_image.mpr
      ⟨y,mem_filter.mpr ⟨mem_univ _,positive y hy,adj⟩,eq.symm⟩)
  have proper {x y} (adj : G.Adj x y) : color x ≠ color y := by
    unfold color
    split_ifs with hx hy hy
    · exact diff _ hx _ hy adj
    · exact cross _ _ hx hy adj
    · exact (cross _ _ hy hx adj.symm).symm
    intro eq
    have same : f x-1=f y-1 := congrArg Fin.val eq
    have xp := positive x hx
    have yp := positive y hy
    rcases ((fromRel_adj _ _ _).mp adj).2 with e|e
    · exact separateRanks ori peak low e xp (by omega)
    exact separateRanks ori peak low e yp (by omega)
  have col : G.Colorable p := ⟨Coloring.mk color proper⟩
  have le := chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  have : 2*k-2 ≤ p := by exact_mod_cast le
  unfold p at this
  omega

lemma traceRanks (ok : Feasible A k f) (n : ℕ) (x) (eq : f x=n+1) :
    ∃ p : ℕ → V, p n=x ∧ (∀ i, i ≤ n → f (p i)=i+1) ∧
      ∀ i, i < n → A (p i) (p (i+1)) := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ => x,rfl,fun i hi => by simp [show i=0 by omega,eq],fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨y,e,prev⟩ := (ok x (by omega)).1 (by omega)
    obtain ⟨p,last,rank,step⟩ := ih y (by omega)
    refine ⟨fun i => if i=n+1 then x else p i,if_pos rfl,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · subst i;exact eq
      exact rank _ (by omega)
    intro i hi
    by_cases z : i=n
    · subst i;simp [last,e]
    simp only [if_neg (show i ≠ n+1 by omega),if_neg (show i+1 ≠ n+1 by omega)]
    exact step _ (by omega)

lemma freePath (ori : ∀ x y, A x y → ¬ A y x) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) (ck : c ≤ k) :
    ∃ p : ℕ → V, Set.InjOn p (range c : Set ℕ) ∧
      (∀ i, i+1 < c → A (p i) (p (i+1))) ∧
      ∀ i, i < c → k ≤ (univ.filter fun z => z ∉ (range c).image p ∧ A (p i) z).card + c := by
  obtain ⟨f,peak⟩ := choosePeak A k
  obtain ⟨x,large⟩ := reachesTop ori hk chi peak
  obtain ⟨p,_,rank,step⟩ := traceRanks peak.1 (f x-1) x (by omega)
  have lab (i) (hi : i < c) : f (p i) = i+1 := rank _ (by omega)
  refine ⟨p,?_,fun i hi => step _ (by omega),?_⟩
  · intro i hi j hj eq
    have same := congrArg f eq
    rw [lab i (mem_range.mp hi), lab j (mem_range.mp hj)] at same
    omega
  intro i hi
  have ri := lab i hi
  obtain ⟨q,qt,fee⟩ := (peak.1 (p i) (by omega)).2
  let W := univ.filter fun z => z ∉ (range c).image p ∧ A (p i) z
  let I := (range c \ range q).erase i
  have size : I.card + q + 1 = c := by
    have ci : i ∈ range c \ range q := mem_sdiff.mpr ⟨mem_range.mpr hi,by simp;omega⟩
    have := card_sdiff_add_card_eq_card (range_mono (show q ≤ c by omega))
    rw [card_range,card_range] at this
    have := card_erase_add_one ci
    unfold I
    omega
  have sub : supply A f q (p i) ⊆ W ∪ I.image p := by
    intro z hz
    obtain ⟨zv,edge,ok⟩ := mem_filter.mp hz
    by_cases used : z ∈ (range c).image p
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp used
      have := lab j (mem_range.mp hj)
      have ne : j ≠ i := by rintro rfl;exact ori _ _ edge edge
      exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr
        ⟨ne,mem_sdiff.mpr ⟨hj,fun h => by have := mem_range.mp h;omega⟩⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨zv,used,edge⟩)
  have upper := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  change k ≤ W.card + c
  omega

/- Rooted reachability gives at least one predecessor off the root.
   The tree edge count leaves no room for any others. -/
lemma parents {T : Digraph (Fin k)} (tree : IsOrientedTree T) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) :
    (∀ x, ¬ T.Adj x r) ∧ ∀ x y z, T.Adj x z → T.Adj y z → x=y := by
  let R (x y : Fin k) := T.Adj y x
  let G := fromRel R
  have symm : G = fromRel T.Adj := by
    ext x y
    simp only [G,fromRel_adj,R,or_comm]
  have gt : G.IsTree := symm.symm ▸ tree.2
  let L x := univ.filter (R x)
  have sum : (∑ x, (L x).card)+1=k := by
    have a := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees R
      (fun x y => tree.1 y x) univ
    change (∑ x, (univ.filter (G.Adj x)).card) = 2*∑ x, (L x).card at a
    have w (x : Fin k) : (univ.filter (G.Adj x)).card = G.degree x := by
      rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
    simp only [w] at a
    have b := gt.card_edgeFinset
    rw [Fintype.card_fin] at b
    have d := G.sum_degrees_eq_twice_card_edges
    omega
  let need x := if x=r then 0 else 1
  have lower (x) : need x ≤ (L x).card := by
    unfold need
    split
    · exact Nat.zero_le _
    next ne =>
      obtain ⟨y,_,e⟩ := (root x).cases_tail.resolve_left ne
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have total : (∑ x, need x)+1=k := by
    have e := sum_erase_add univ need (mem_univ r)
    have a : (∑ x∈univ.erase r, need x) = (univ.erase r).card :=
      (sum_congr rfl (fun x hx => show need x = 1 from if_neg (mem_erase.mp hx).1)).trans
        (by simp)
    have b := card_erase_add_one (mem_univ r)
    rw [card_univ,Fintype.card_fin] at b
    have : need r=0 := if_pos rfl
    omega
  have tight (x) : (L x).card ≤ need x := by
    by_contra! gt'
    have := sum_lt_sum (s:=univ) (fun z _ => lower z) ⟨x,mem_univ x,gt'⟩
    omega
  constructor
  · intro x edge
    have z := tight r
    have t : 0 < (L r).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,edge⟩⟩
    rw [show need r=0 from if_pos rfl] at z
    omega
  intro x y z e h
  exact card_le_one.mp ((tight z).trans (by unfold need;split <;> omega)) x (mem_filter.mpr ⟨mem_univ _,e⟩)
    y (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma rootLive {T : Digraph (Fin k)} (hk : 2 ≤ k) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) : r∈OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T := by
  have other : ∃ v : Fin k, r ≠ v := by
    by_cases z : r.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have : r.val=1 := congrArg Fin.val e;omega⟩
    exact ⟨⟨0,by omega⟩,fun e => z (congrArg Fin.val e)⟩
  obtain ⟨v,hv⟩ := other
  obtain ⟨w,e,_⟩ := (root v).cases_head.resolve_left hv
  exact mem_filter.mpr ⟨mem_univ _,w,e⟩

/- A walk from the root cannot repeat a vertex. -/
lemma simpleTrace {T : Digraph (Fin k)} (tree : IsOrientedTree T) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (b : ℕ → Fin k) (br : b 0=r) {m : ℕ}
    (step : ∀ i, i+1 < m → T.Adj (b i) (b (i+1))) :
    Set.InjOn b (range m : Set ℕ) := by
  obtain ⟨nr,unique⟩ := parents tree root
  intro i hi j hj eq
  have small := mem_range.mp hi
  have small' := mem_range.mp hj
  clear hi hj
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      have e := step j small'
      rw [← eq,br] at e
      exact (nr _ e).elim
  | succ i ih =>
    cases j with
    | zero =>
      have e := step i small
      rw [eq,br] at e
      exact (nr _ e).elim
    | succ j =>
      have e := step i small
      rw [eq] at e
      exact congrArg Nat.succ (ih (unique _ _ _ e (step j small')) (by omega) (by omega))

lemma indexCore {T : Digraph (Fin k)} (hk : 2 ≤ k) (tree : IsOrientedTree T) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) (linear : ¬OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T) :
    ∃ d : Fin k → ℕ, Set.InjOn d (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T : Set (Fin k)) ∧
      (∀ x∈OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, d x < (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card) ∧
      ∀ x y, T.Adj x y → y∈OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T → d x+1 = d y := by
  let S := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
  let Good (m : ℕ) (b : ℕ → Fin k) := b 0=r ∧ (∀ i, i < m → b i∈S) ∧
    ∀ i, i+1 < m → T.Adj (b i) (b (i+1))
  have bound (m b) (ok : Good m b) : m ≤ S.card := by
    have := card_le_card_of_injOn (s:=range m) (t:=S) b (fun _ hi => ok.2.1 _ (mem_range.mp hi))
      (simpleTrace tree root b ok.1 ok.2.2)
    rwa [card_range] at this
  let C := (range (S.card+1)).filter fun m => ∃ b, Good m b
  have mem (m b) (ok : Good m b) : m∈C :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound m b ok)),b,ok⟩
  have base : 1∈C := mem 1 (fun _ => r) ⟨rfl,fun _ _ => rootLive hk root,by intros;omega⟩
  obtain ⟨m,hm,top⟩ := C.exists_max_image id ⟨1,base⟩
  obtain ⟨_,b,ok⟩ := mem_filter.mp hm
  have pos : 1 ≤ m := top _ base
  have mon := simpleTrace tree root b ok.1 ok.2.2
  have next (i) (hi : i < m) (y) (e : T.Adj (b i) y) (ys : y∈S) :
      i+1 < m ∧ b (i+1)=y := by
    by_cases more : i+1 < m
    · refine ⟨more,?_⟩
      by_contra ne
      exact linear ⟨b i,b (i+1),y,ne,ok.2.2 _ more,e,ok.2.1 _ more,ys⟩
    let a j := if j=m then y else b j
    have longer : Good (m+1) a := by
      refine ⟨by simp [a,show 0≠m by omega,ok.1],?_,?_⟩
      · intro j hj
        unfold a
        split
        · exact ys
        exact ok.2.1 _ (by omega)
      intro j hj
      by_cases last : j+1=m
      · have same : j=i := by omega
        subst j
        simpa only [a,if_neg (show i≠m by omega),if_pos last] using e
      simp only [a,if_neg last,if_neg (show j≠m by omega)]
      exact ok.2.2 _ (by omega)
    have : m+1 ≤ m := top _ (mem _ _ longer)
    omega
  have cover (x) (h : Relation.ReflTransGen T.Adj r x) (hx : x∈S) : ∃ i < m,b i=x := by
    induction h with
    | refl => exact ⟨0,pos,ok.1⟩
    | @tail y z _ edge ih =>
      obtain ⟨i,hi,eq⟩ := ih (mem_filter.mpr ⟨mem_univ _,z,edge⟩)
      exact ⟨i+1,next i hi z (eq.symm ▸ edge) hx⟩
  have all (x) : ∃ i, x∈S → i < m ∧ b i=x := by
    by_cases h : x∈S
    · obtain ⟨i,hi⟩ := cover x (root x) h
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose d hd using all
  refine ⟨d,?_,fun x hx => (hd x hx).1.trans_le (bound _ _ ok),?_⟩
  · intro x hx y hy eq
    exact (hd _ hx).2.symm.trans ((congrArg b eq).trans (hd _ hy).2)
  intro x y e hy
  have hx : x∈S := mem_filter.mpr ⟨mem_univ _,y,e⟩
  obtain ⟨hi,eq⟩ := hd x hx
  obtain ⟨lt,ne⟩ := next (d x) hi y (by rw [eq];exact e) hy
  exact mon (mem_range.mpr lt) (mem_range.mpr (hd y hy).1) (ne.trans (hd y hy).2.symm)

lemma placeLeaves (hk : 2 ≤ k) {T : Digraph (Fin k)} (tree : IsOrientedTree T) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (g : Fin k → V) (inj : Set.InjOn g (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T : Set (Fin k)))
    (arcs : ∀ i j, T.Adj i j → j ∈ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T → A (g i) (g j))
    (rich : ∀ i∈OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T, k ≤ (univ.filter fun z => z ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image g ∧
      A (g i) z).card + (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).card) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  refine ⟨g,inj,arcs,?_⟩
  intro L
  by_cases live : L.Nonempty
  · obtain ⟨j,hj⟩ := live
    have jr : j.val ≠ r := by
      intro eq
      have h := mem_compl.mp j.property
      exact h (eq.symm ▸ rootLive hk root)
    obtain ⟨i,_,edge⟩ := (root j.val).cases_tail.resolve_left jr
    have high := rich i (mem_filter.mpr ⟨mem_univ _,j.val,edge⟩)
    have subset : (univ.filter fun z => z ∉ (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T).image g ∧ A (g i) z) ⊆
        L.biUnion (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices A T g) := by
      intro z hz
      obtain ⟨zv,free,arc⟩ := mem_filter.mp hz
      refine mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨zv,free,?_⟩⟩
      intro b eb
      rw [(parents tree root).2 b i _ eb edge]
      exact arc
    have small := card_le_univ L
    rw [Fintype.card_coe, card_compl, Fintype.card_fin] at small
    have := card_le_card subset
    omega
  simp [not_nonempty_iff_eq_empty.mp live]

lemma chainExpansion (hk : 2 ≤ k) (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    {T : Digraph (Fin k)} (tree : IsOrientedTree T) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) (linear : ¬OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  let S := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T
  obtain ⟨d,di,ds,step⟩ := indexCore hk tree root linear
  obtain ⟨p,pi,path,free⟩ := freePath ori hk chi (show S.card ≤ k by simpa using card_le_univ S)
  let g i := p (d i)
  have inside : S.image g ⊆ (range S.card).image p := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (mem_range.mpr (ds i hi))
  apply placeLeaves hk tree root g
  · intro i hi j hj eq
    exact di hi hj (pi (mem_range.mpr (ds i hi)) (mem_range.mpr (ds j hj)) eq)
  · intro i j e hj
    unfold g
    rw [← step _ _ e hj]
    exact path _ (by rw [step _ _ e hj];exact ds _ hj)
  intro i hi
  refine (free _ (ds i hi)).trans (Nat.add_le_add_right ?_ _)
  apply card_le_card
  intro z hz
  obtain ⟨zv,unused,edge⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨zv,fun h => unused (inside h),edge⟩

end OutwardChain

theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.H1 := by
  intro k hk V _ A ori chi T tree reach _ _ linear
  obtain ⟨r,root⟩ := reach
  exact OutwardChain.chainExpansion hk ori chi tree root linear
