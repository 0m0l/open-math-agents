import OMAReductions.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2

-- Step opg-bounding-the-chromatic-number-of-triangle-free-graphs-with-fixed-maximum-degree.R2.H1: hypothesis H1 of reduction opg-bounding-the-chromatic-number-of-triangle-free-graphs-with-fixed-maximum-degree.R2
-- Credit: @dywsy21

-- Source: Gaël Meloux, Five-colouring triangle-free graphs of maximum degree six
-- https://github.com/gaelmeloux/five-colouring-triangle-free/blob/main/manuscript/paper.pdf
-- The independent transversal argument is due to Haxell and King.
-- We encode the cycle forest by its possible deletions and their costs.

namespace FiveColour

open Finset SimpleGraph Function

variable {V : Type}

section Transversal

variable {I : Type} [DecidableEq I] {K : I → Finset V} {N : V → Finset V}
  {P Y : Finset I} {D : Finset V} {f g : I → V} {u : I}

/-- A choice on P using no conflicting pair. -/
def Selects (K : I → Finset V) (N : V → Finset V) (P : Finset I) (f : I → V) :=
  (∀ i ∈ P, f i ∈ K i) ∧ ∀ i ∈ P, ∀ j ∈ P, f i ∉ N (f j)

/-- The choices on marked parts are fixed. All other choices avoid D. -/
structure Retains (K : I → Finset V) (N : V → Finset V) (P Y : Finset I)
    (D : Finset V) (f g : I → V) : Prop where
  sel : Selects K N P g
  same : ∀ i ∈ Y, g i = f i
  free : ∀ i ∈ P, i ∉ Y → g i ∉ D

/-- D is the union of the neighbourhoods of the vertices tried so far.
Every candidate in a marked part outside D is still blocked, even if
the choices in all unmarked parts change. -/
structure Marks (K : I → Finset V) (N : V → Finset V) (P Y : Finset I)
    (D : Finset V) (f : I → V) : Prop where
  sub : Y ⊆ P
  size : D.card ≤ 2 * Y.card
  now : Retains K N P Y D f f
  blocked : ∀ g, Retains K N P Y D f g →
    ∀ i ∈ Y, ∀ x ∈ K i, x ∉ D → ∃ j ∈ P, g j ∈ N x

lemma Selects.change (h : Selects K N P f) (hs : ∀ a b, a ∈ N b → b ∈ N a)
    (hl : ∀ a, a ∉ N a) {i : I} {x : V} (hx : x ∈ K i)
    (ha : ∀ j ∈ P, f j ∉ N x) : Selects K N (insert i P) (update f i x) := by
  constructor
  · intro a ha'
    by_cases e : a = i
    · simpa [e] using hx
    rw [update_of_ne e]
    exact h.1 a ((mem_insert.mp ha').resolve_left e)
  intro a ha' b hb
  by_cases ea : a = i
  · subst a
    rw [update_self]
    by_cases eb : b = i
    · subst b
      rw [update_self]
      exact hl _
    rw [update_of_ne eb]
    exact fun h => ha _ ((mem_insert.mp hb).resolve_left eb) (hs _ _ h)
  rw [update_of_ne ea]
  have hpa := (mem_insert.mp ha').resolve_left ea
  by_cases eb : b = i
  · subst b
    rw [update_self]
    exact ha a hpa
  rw [update_of_ne eb]
  exact h.2 _ hpa _ ((mem_insert.mp hb).resolve_left eb)

variable [DecidableEq V]

lemma Marks.fresh (h : Marks K N P Y D f) (hu : u ∉ P)
    (hdis : (↑(insert u P) : Set I).PairwiseDisjoint K)
    (hk : ∀ i ∈ insert u P, 4 ≤ (K i).card)
    (hd : ∀ i ∈ insert u P, ∀ x ∈ K i, (N x).card ≤ 2) :
    ∃ i ∈ insert u Y, ∃ x ∈ K i, x ∉ D ∧ ∀ j ∈ Y, x ∉ N (f j) := by
  have huY : u ∉ Y := fun e => hu (h.sub e)
  have sub : insert u Y ⊆ insert u P := insert_subset_insert u h.sub
  have large : 4 * (Y.card + 1) ≤ ((insert u Y).biUnion K).card := by
    rw [card_biUnion (hdis.subset (show (↑(insert u Y) : Set I) ⊆ ↑(insert u P) from sub))]
    calc
      _ = ∑ _i ∈ insert u Y, 4 := by simp [card_insert_of_notMem huY, Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => hk i (sub hi)
  have small : (Y.biUnion (fun j => N (f j))).card ≤ 2 * Y.card := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ Y, 2 := sum_le_sum fun i hi =>
        hd i (mem_insert_of_mem (h.sub hi)) _ (h.now.sel.1 i (h.sub hi))
      _ = _ := by simp [Nat.mul_comm]
  by_contra! he
  have hh : (insert u Y).biUnion K ⊆ D ∪ Y.biUnion (fun j => N (f j)) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    by_cases e : x ∈ D
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_biUnion.mpr (he i hi x hx e))
  have := (card_le_card hh).trans (card_union_le _ _)
  have := h.size
  omega

/-- Mark every part blocking x in a choice with as few such parts as
possible. Replacing one of these choices would break minimality. -/
lemma Marks.grow (h : Marks K N P Y D f) (hs : ∀ a b, a ∈ N b → b ∈ N a)
    (hl : ∀ a, a ∉ N a) {x : V} (hd : (N x).card ≤ 2)
    (hg : Retains K N P Y D f g) (hmiss : ∀ j ∈ Y, g j ∉ N x)
    (hmin : ∀ e, Retains K N P Y D f e →
      (P.filter fun j => g j ∈ N x).card ≤ (P.filter fun j => e j ∈ N x).card)
    (hhit : ∃ j ∈ P, g j ∈ N x) :
    ∃ Z, Y.card < Z.card ∧ Marks K N P Z (D ∪ N x) g := by
  let B := P.filter fun j => g j ∈ N x
  have inc : Y.card < (Y ∪ B).card := by
    obtain ⟨j,hj,he⟩ := hhit
    exact card_lt_card ((ssubset_iff_of_subset subset_union_left).mpr
      ⟨j,mem_union_right _ (mem_filter.mpr ⟨hj,he⟩),fun hy => hmiss j hy he⟩)
  refine ⟨_, inc, union_subset h.sub (filter_subset _ _), ?_, ⟨hg.sel,fun _ _ => rfl,?_⟩, ?_⟩
  · have := h.size
    have := card_union_le D (N x)
    omega
  · intro j hj hn he
    rcases mem_union.mp he with e|e
    · exact hg.free j hj (fun hy => hn (mem_union_left _ hy)) e
    · exact hn (mem_union_right _ (mem_filter.mpr ⟨hj,e⟩))
  intro k hk i hi v hv hn
  have old : Retains K N P Y D f k := by
    refine ⟨hk.sel, fun j hj => (hk.same j (mem_union_left _ hj)).trans (hg.same j hj), ?_⟩
    intro j hj hj'
    by_cases e : j ∈ Y ∪ B
    · rw [hk.same j e]
      exact hg.free j hj hj'
    exact fun he => hk.free j hj e (mem_union_left _ he)
  have vn : v ∉ D := fun e => hn (mem_union_left _ e)
  rcases mem_union.mp hi with hy|hb
  · exact h.blocked k old i hy v hv vn
  by_contra! ha
  obtain ⟨hip,hix⟩ := mem_filter.mp hb
  have hnew : Retains K N P Y D f (update k i v) := by
    refine ⟨?_,?_,?_⟩
    · simpa only [insert_eq_of_mem hip] using hk.sel.change hs hl hv ha
    · intro j hj
      rw [update_of_ne (show j ≠ i from fun e => hmiss _ (e ▸ hj) hix), old.same j hj]
    · intro j hj hy
      by_cases e : j = i
      · subst j
        rwa [update_self]
      rw [update_of_ne e]
      exact old.free _ hj hy
  apply (hmin _ hnew).not_gt
  have vi : v ∉ N x := fun e => hn (mem_union_right _ e)
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    by_cases e : j = i
    · subst j
      rw [update_self] at he
      exact (vi he).elim
    rw [update_of_ne e] at he
    by_cases hy : j ∈ Y ∪ B
    · rw [hk.same j hy] at he
      exact mem_filter.mpr ⟨hj,he⟩
    exact (hk.free _ hj hy (mem_union_right _ he)).elim
  · intro e
    have := (mem_filter.mp (e hb)).2
    rw [update_self] at this
    exact vi this

theorem transversal [Nonempty V] (K : I → Finset V) (N : V → Finset V)
    (hs : ∀ a b, a ∈ N b → b ∈ N a) (hl : ∀ a, a ∉ N a) (P : Finset I)
    (hdis : (↑P : Set I).PairwiseDisjoint K) (hk : ∀ i ∈ P, 4 ≤ (K i).card)
    (hd : ∀ i ∈ P, ∀ x ∈ K i, (N x).card ≤ 2) :
    ∃ f, Selects K N P f := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary V, by simp [Selects]⟩
  | @insert u P hu ih =>
    have sub : (↑P : Set I) ⊆ ↑(insert u P) := subset_insert u P
    obtain ⟨f,hf⟩ := ih (hdis.subset sub) (fun i hi => hk i (mem_insert_of_mem hi))
      (fun i hi => hd i (mem_insert_of_mem hi))
    let M := P.powerset.filter fun Y => ∃ D f, Marks K N P Y D f
    have start : ∅ ∈ M := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ∅, f,
        empty_subset _, by simp, ⟨hf,by simp,by simp⟩, by simp⟩
    obtain ⟨Y,hY,hmax⟩ := M.exists_max_image card ⟨_,start⟩
    obtain ⟨_,D,f,h⟩ := mem_filter.mp hY
    obtain ⟨i,hi,x,hx,hxD,hxY⟩ := h.fresh hu hdis hk hd
    let L := (P.powerset.filter fun B =>
      ∃ g, Retains K N P Y D f g ∧ (P.filter fun j => g j ∈ N x) = B)
    have memL (g) (hg : Retains K N P Y D f g) : (P.filter fun j => g j ∈ N x) ∈ L :=
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),g,hg,rfl⟩
    obtain ⟨B,hB,hmin⟩ := L.exists_min_image card ⟨_,memL _ h.now⟩
    obtain ⟨_,g,hg,rfl⟩ := mem_filter.mp hB
    by_cases hit : ∃ j ∈ P, g j ∈ N x
    · have miss (j) (hj : j ∈ Y) : g j ∉ N x := by
        rw [hg.same j hj]
        exact fun e => hxY _ hj (hs _ _ e)
      obtain ⟨Z,inc,hz⟩ := h.grow hs hl (hd i (insert_subset_insert u h.sub hi) _ hx)
        hg miss (fun e he => hmin _ (memL e he)) hit
      exact (inc.not_ge (hmax Z (mem_filter.mpr
        ⟨mem_powerset.mpr hz.sub,_,_,hz⟩))).elim
    rcases mem_insert.mp hi with rfl|hy
    · push Not at hit
      exact ⟨_,hg.sel.change hs hl hx hit⟩
    exact (hit (h.blocked g hg i hy x hx hxD)).elim

end Transversal

section Graph

variable (G : SimpleGraph V)

def Bi (A : Finset V) : Prop :=
  ∃ f : V → Bool, ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x ≠ f y

variable {G} {A B U W : Finset V} {x y z : V}

lemma no_triangle [DecidableEq V] (ht : G.CliqueFree 3)
    (e : G.Adj x y) (e' : G.Adj x z) : ¬ G.Adj y z :=
  fun h => ht {x,y,z} (is3Clique_iff.mpr ⟨x,y,z,e,e',h,rfl⟩)

lemma Bi.mono (h : Bi G A) (s : B ⊆ A) : Bi G B := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun x hx y hy => hf x (s hx) y (s hy)⟩

variable (G) [DecidableRel G.Adj]

/-- Neighbours in a specified set, and the corresponding local degree. -/
def near (A : Finset V) (v : V) := A.filter (G.Adj v)
def deg (A : Finset V) (v : V) := (near G A v).card
def cost (A : Finset V) := ∑ v ∈ A, deg G A v
def high (A : Finset V) := A.filter fun v => 3 ≤ deg G A v

variable {G}

@[simp] lemma mem_near : y ∈ near G A x ↔ y ∈ A ∧ G.Adj x y := mem_filter

lemma deg_mono (x : V) (h : A ⊆ B) : deg G A x ≤ deg G B x :=
  card_le_card (filter_subset_filter _ h)

lemma deg_lt (h : A ⊆ B) (hy : y ∈ B) (hn : y ∉ A) (e : G.Adj x y) :
    deg G A x < deg G B x := by
  refine card_lt_card ⟨filter_subset_filter _ h, fun he => hn ?_⟩
  exact (mem_near.mp (he (mem_near.mpr ⟨hy,e⟩))).1

lemma deg_two (h : deg G A x = 2) :
    ∃ y z, y ≠ z ∧ y ∈ A ∧ z ∈ A ∧ G.Adj x y ∧ G.Adj x z ∧
      ∀ w ∈ A, G.Adj x w → w = y ∨ w = z := by
  classical
  obtain ⟨y,z,hyz,e⟩ := card_eq_two.mp h
  have hy : y ∈ near G A x := by simp [e]
  have hz : z ∈ near G A x := by simp [e]
  obtain ⟨h1,h2⟩ := mem_near.mp hy
  obtain ⟨h3,h4⟩ := mem_near.mp hz
  refine ⟨y,z,hyz,h1,h3,h2,h4,fun w hw ew => ?_⟩
  have := mem_near.mpr ⟨hw,ew⟩
  simpa [e] using this

lemma deg_le_one : deg G A x ≤ 1 ↔
    ∀ y ∈ A, G.Adj x y → ∀ z ∈ A, G.Adj x z → y = z := by
  simp only [deg,card_le_one,mem_near,and_imp]

lemma deg_le_total [Fintype V] (x : V) (A : Finset V) : deg G A x ≤ G.degree x :=
  card_le_card (show near G A x ⊆ G.neighborFinset x from fun y hy =>
    (G.mem_neighborFinset x y).mpr (mem_near.mp hy).2)

variable [DecidableEq V]

lemma deg_union (x : V) (hd : Disjoint A B) : deg G (A ∪ B) x = deg G A x + deg G B x := by
  unfold deg near
  rw [filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

lemma deg_insert (x : V) (hy : y ∉ A) :
    deg G (insert y A) x = deg G A x + if G.Adj x y then 1 else 0 := by
  unfold deg near
  have hn : y ∉ A.filter (G.Adj x) := fun h => hy (mem_filter.mp h).1
  rw [filter_insert]
  split <;> simp [card_insert_of_notMem hn]

@[simp] lemma deg_insert_self : deg G (insert x A) x = deg G A x := by
  simp [deg,near,filter_insert]

@[simp] lemma deg_erase_self : deg G (A.erase x) x = deg G A x := by
  unfold deg
  congr 1
  ext y
  simp only [mem_near,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩

lemma cost_insert (hx : x ∉ A) : cost G (insert x A) = cost G A + 2 * deg G A x := by
  unfold cost
  rw [sum_insert hx,deg_insert_self]
  simp_rw [deg_insert _ hx]
  have e : (∑ y ∈ A, if G.Adj y x then 1 else 0 : ℕ) = deg G A x := by
    rw [sum_boole, Nat.cast_id]
    unfold deg near
    congr 1
    ext y
    simp [adj_comm]
  rw [sum_add_distrib,e]
  omega

lemma cost_erase (hx : x ∈ A) : cost G (A.erase x) + 2 * deg G A x = cost G A := by
  simpa [insert_erase hx] using (cost_insert (G := G) (notMem_erase x A)).symm

/-- Two colourings can be oriented independently if there is at most
one edge across the cut. -/
lemma Bi.join (hA : Bi G A) (hB : Bi G B) (h : Disjoint A B)
    (he : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b →
      ∀ c ∈ A, ∀ d ∈ B, G.Adj c d → a = c ∧ b = d) : Bi G (A ∪ B) := by
  obtain ⟨f,hf⟩ := hA
  obtain ⟨g,hg⟩ := hB
  have orient : ∃ t : V → Bool,
      (∀ b ∈ B, ∀ d ∈ B, G.Adj b d → t b ≠ t d) ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → f a ≠ t b := by
    by_cases eq : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b ∧ f a = g b
    · obtain ⟨a,ha,b,hb,e,ef⟩ := eq
      refine ⟨fun v => !(g v), fun c hc d hd ed => ?_, fun c hc d hd ed => ?_⟩
      · simpa using hg c hc d hd ed
      · obtain ⟨rfl,rfl⟩ := he a ha b hb e c hc d hd ed
        simp [ef]
    · exact ⟨g,hg,fun a ha b hb e ef => eq ⟨a,ha,b,hb,e,ef⟩⟩
  obtain ⟨t,ht,hc⟩ := orient
  refine ⟨fun v => if v ∈ A then f v else t v, fun x hx y hy e => ?_⟩
  have hn := disjoint_left.mp h.symm
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · simpa [hx,hy] using hf x hx y hy e
  · simpa [hx,hn hy] using hc x hx y hy e
  · simpa [hn hx,hy] using (hc y hy x hx e.symm).symm
  · simpa [hn hx,hn hy] using ht x hx y hy e

lemma Bi.add (h : Bi G A) (hx : x ∉ A) (hd : deg G A x ≤ 1) : Bi G (insert x A) := by
  have single : Bi G {x} := by
    refine ⟨fun _ => false, ?_⟩
    simp
  rw [← singleton_union]
  refine single.join h (disjoint_singleton_left.mpr hx) ?_
  simp only [mem_singleton,forall_eq,true_and]
  exact deg_le_one.mp hd

end Graph

section Extremal

variable (G : SimpleGraph V)

/-- The three objectives, in order, are total occupied order, twice
the edge count, and the number of vertices of internal degree ≥ 3. -/
structure Pair (A B : Finset V) : Prop where
  left : Bi G A
  right : Bi G B
  dis : Disjoint A B

structure Full (A B : Finset V) : Prop extends Pair G A B where
  most : ∀ U W, Pair G U W → U.card + W.card ≤ A.card + B.card

variable {G} {A B U W : Finset V} {x y : V}

lemma Pair.swap (h : Pair G A B) : Pair G B A := ⟨h.right,h.left,h.dis.symm⟩

lemma Full.swap (h : Full G A B) : Full G B A := by
  refine ⟨h.toPair.swap,fun U W hp => ?_⟩
  simpa only [add_comm] using h.most W U hp.swap

lemma Full.replace (h : Full G A B) (hp : Pair G U W)
    (he : U.card + W.card = A.card + B.card) : Full G U W :=
  ⟨hp,fun _ _ hh => (h.most _ _ hh).trans_eq he.symm⟩

lemma Full.no_add [DecidableEq V] (h : Full G A B) (hx : x ∉ A) (hb : x ∉ B) : ¬ Bi G (insert x A) := by
  intro hi
  have := h.most (insert x A) B ⟨hi,h.right,disjoint_insert_left.mpr ⟨hb,h.dis⟩⟩
  rw [card_insert_of_notMem hx] at this
  omega

variable (G) [DecidableRel G.Adj]

structure Opt (A B : Finset V) : Prop extends Full G A B where
  least : ∀ U W, Pair G U W → U.card + W.card = A.card + B.card →
    cost G A + cost G B ≤ cost G U + cost G W

structure Best (A B : Finset V) : Prop extends Opt G A B where
  top : ∀ U W, Pair G U W → U.card + W.card = A.card + B.card →
    cost G U + cost G W ≤ cost G A + cost G B →
    (high G U).card + (high G W).card ≤ (high G A).card + (high G B).card

theorem best_exists [Fintype V] : ∃ A B, Best G A B := by
  classical
  let M := (univ : Finset (Finset V × Finset V)).filter fun p => Pair G p.1 p.2
  let n (p : Finset V × Finset V) := p.1.card + p.2.card
  let c (p : Finset V × Finset V) := cost G p.1 + cost G p.2
  let b (p : Finset V × Finset V) := (high G p.1).card + (high G p.2).card
  have em : Bi G ∅ := ⟨fun _ => false,by simp⟩
  have mp (A B) : (A,B) ∈ M ↔ Pair G A B := by simp [M]
  obtain ⟨p,hp,hm⟩ := M.exists_max_image n ⟨(∅,∅),(mp _ _).mpr ⟨em,em,by simp⟩⟩
  let L := M.filter fun q => n q = n p
  obtain ⟨q,hq,hl⟩ := L.exists_min_image c ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨r,hr,ht⟩ := (L.filter fun r => c r = c q).exists_max_image b
    ⟨q,mem_filter.mpr ⟨hq,rfl⟩⟩
  obtain ⟨hr',cr⟩ := mem_filter.mp hr
  obtain ⟨hrm,nr⟩ := mem_filter.mp hr'
  refine ⟨r.1,r.2,⟨⟨(mp r.1 r.2).mp hrm,?_⟩,?_⟩,?_⟩
  · intro U W h
    exact (hm (U,W) ((mp _ _).mpr h)).trans_eq nr.symm
  · intro U W h e
    exact cr.trans_le (hl (U,W) (mem_filter.mpr ⟨(mp _ _).mpr h,Eq.trans e nr⟩))
  · intro U W h e hle
    have hL : (U,W) ∈ L := mem_filter.mpr ⟨(mp _ _).mpr h,Eq.trans e nr⟩
    exact ht (U,W) (mem_filter.mpr ⟨hL,le_antisymm (LE.le.trans hle cr.le) (hl _ hL)⟩)

variable {G}

lemma Opt.swap (h : Opt G A B) : Opt G B A := by
  refine ⟨h.toFull.swap,fun U W hp e => ?_⟩
  simpa only [add_comm] using h.least W U hp.swap (by simpa only [add_comm] using e)

lemma Best.swap (h : Best G A B) : Best G B A := by
  refine ⟨h.toOpt.swap, fun U W hp e hle => ?_⟩
  simpa only [add_comm] using h.top W U hp.swap (by simpa only [add_comm] using e)
    (by simpa only [add_comm] using hle)

lemma Opt.replace (h : Opt G A B) (hp : Pair G U W)
    (he : U.card + W.card = A.card + B.card)
    (hc : cost G U + cost G W ≤ cost G A + cost G B) : Opt G U W :=
  ⟨h.toFull.replace hp he,fun _ _ hh ee => hc.trans (h.least _ _ hh (ee.trans he))⟩

variable [DecidableEq V]

lemma Full.two (h : Full G A B) (hx : x ∉ A) (hb : x ∉ B) : 2 ≤ deg G A x := by
  by_contra! he
  exact h.no_add hx hb (h.left.add hx (by omega))

/-- A missing degree-two vertex can exchange places with any neighbour.
The two extremal inequalities force that neighbour to have degree two. -/
lemma Opt.move (h : Opt G (U.erase x) B) (hd : Disjoint U B)
    (hx : x ∈ U) (dx : deg G U x = 2) (hy : y ∈ U) (e : G.Adj x y) :
    Opt G (U.erase y) B ∧ deg G U y = 2 := by
  have small : deg G ((U.erase y).erase x) x ≤ 1 := by
    have lt := deg_lt (erase_subset y U) hy (notMem_erase y U) e
    rw [deg_erase_self]
    omega
  have bi : Bi G (U.erase y) := by
    have b := h.left.mono (show (U.erase y).erase x ⊆ U.erase x by
      rw [erase_right_comm]
      exact erase_subset _ _)
    have := b.add (notMem_erase _ _) small
    rwa [insert_erase (mem_erase.mpr ⟨e.ne,hx⟩)] at this
  have pp : Pair G (U.erase y) B := ⟨bi,h.right,hd.mono_left (erase_subset _ _)⟩
  have ce : (U.erase y).card + B.card = (U.erase x).card + B.card := by
    rw [card_erase_of_mem hy,card_erase_of_mem hx]
  have lo := (h.toFull.replace pp ce).two (notMem_erase y U) (disjoint_left.mp hd hy)
  rw [deg_erase_self] at lo
  have hi := h.least _ _ pp ce
  have := cost_erase (G := G) hx
  have := cost_erase (G := G) hy
  exact ⟨h.replace pp ce (by omega),by omega⟩

end Extremal

/-- Only two vertex sets are stored per cycle. Four of the vertices
in its original puncture will be offered to the transversal. -/
structure Block (V : Type) where
  body : Finset V
  cand : Finset V
  deriving DecidableEq

variable [DecidableEq V]

def sites (P : Finset (Block V)) := P.biUnion Block.body
def core (S : Finset V) (P : Finset (Block V)) := S \ sites P
def choices (P : Finset (Block V)) := P.biUnion Block.cand

section Positions

variable {S T A B U W : Finset V} {P Q : Finset (Block V)} {p q : Block V}
  {r x y z : V}

@[simp] lemma mem_sites : x ∈ sites P ↔ ∃ p ∈ P, x ∈ p.body := mem_biUnion
@[simp] lemma mem_core : x ∈ core S P ↔ x ∈ S ∧ x ∉ sites P := mem_sdiff
@[simp] lemma mem_choices : x ∈ choices P ↔ ∃ p ∈ P, x ∈ p.cand := mem_biUnion

lemma site (hp : p ∈ P) (hx : x ∈ p.body) : x ∈ sites P :=
  mem_sites.mpr ⟨p,hp,hx⟩

lemma sites_insert (p : Block V) (P : Finset (Block V)) :
    sites (insert p P) = p.body ∪ sites P := by simp [sites]

/-- U contains the untouched part of the span S and misses precisely
one vertex of each recorded block. -/
structure Place (S : Finset V) (P : Finset (Block V)) (U : Finset V) : Prop where
  sub : U ⊆ S
  keep : core S P ⊆ U
  gap : ∀ p ∈ P, ∃ z ∈ p.body, ∀ y ∈ p.body, y ∈ U ↔ y ≠ z

lemma Place.switch (h : Place S P U) (inc : sites P ⊆ S)
    (sep : (↑P : Set (Block V)).PairwiseDisjoint Block.body)
    (hp : p ∈ P) (hx : x ∈ p.body) (hz : z ∈ p.body)
    (gap : ∀ y ∈ p.body, y ∈ U ↔ y ≠ z) : Place S P ((insert z U).erase x) := by
  refine ⟨(erase_subset _ _).trans (insert_subset_iff.mpr ⟨inc (site hp hz),h.sub⟩),?_,?_⟩
  · intro y hy
    exact mem_erase.mpr ⟨fun e => (mem_core.mp hy).2 (e ▸ site hp hx),
      mem_insert_of_mem (h.keep hy)⟩
  intro q hq
  by_cases e : p = q
  · subst q
    refine ⟨x,hx,fun y hy => ?_⟩
    rw [mem_erase,mem_insert,gap y hy]
    tauto
  obtain ⟨w,hw,hw'⟩ := h.gap q hq
  refine ⟨w,hw,fun y hy => ?_⟩
  have hn := disjoint_left.mp (sep hq hp (Ne.symm e)) hy
  have ny : y ≠ x := fun e => hn (e ▸ hx)
  have nz : y ≠ z := fun e => hn (e ▸ hz)
  rw [mem_erase,and_iff_right ny,mem_insert,or_iff_right nz,hw' y hy]

/-- A new block consists of an entrant and vertices from the old core. -/
structure New (S : Finset V) (P : Finset (Block V)) (r : V) (p : Block V) : Prop where
  out : r ∉ S
  root : r ∈ p.body
  old : p.body.erase r ⊆ core S P

lemma New.body_sub (h : New S P r p) : p.body ⊆ insert r S := by
  intro x hx
  by_cases e : x = r
  · exact mem_insert.mpr (.inl e)
  exact mem_insert_of_mem (mem_core.mp (h.old (mem_erase.mpr ⟨e,hx⟩))).1

lemma New.dis (h : New S P r p) (hi : sites P ⊆ S) : Disjoint p.body (sites P) := by
  refine disjoint_left.mpr fun x hx hs => ?_
  have ne : x ≠ r := fun e => h.out (e ▸ hi hs)
  exact (mem_core.mp (h.old (mem_erase.mpr ⟨ne,hx⟩))).2 hs

lemma New.core_eq (h : New S P r p) :
    core (insert r S) (insert p P) = core S P \ p.body := by
  ext x
  rw [mem_core,sites_insert,mem_union,mem_insert,mem_sdiff,mem_core]
  have := h.root
  grind

lemma New.put (h : New S P r p) (hi : sites P ⊆ S) (hu : Place S P U)
    (hx : x ∈ p.body) : Place (insert r S) (insert p P) ((insert r U).erase x) := by
  refine ⟨(erase_subset _ _).trans (insert_subset_insert _ hu.sub),?_,?_⟩
  · rw [h.core_eq]
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun e => hn (e ▸ hx),mem_insert_of_mem (hu.keep hy)⟩
  intro q hq
  rcases mem_insert.mp hq with rfl|hq
  · refine ⟨x,hx,fun y hy => ?_⟩
    rw [mem_erase,and_iff_left_iff_imp]
    intro _
    by_cases e : y = r
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (hu.keep (h.old (mem_erase.mpr ⟨e,hy⟩)))
  obtain ⟨z,hz,gap⟩ := hu.gap q hq
  refine ⟨z,hz,fun y hy => ?_⟩
  have hn := disjoint_left.mp (h.dis hi).symm (site hq hy)
  have ny : y ≠ x := fun e => hn (e ▸ hx)
  have nr : y ≠ r := fun e => hn (e ▸ h.root)
  rw [mem_erase,and_iff_right ny,mem_insert,or_iff_right nr,gap y hy]

lemma New.lift (h : New S P r p) (hi : sites P ⊆ S) (hu : Place S P U) :
    Place (insert r S) (insert p P) U := by
  simpa only [erase_insert (show r ∉ U from fun e => h.out (hu.sub e))]
    using h.put hi hu h.root

lemma New.split (h : New S P r p) (hi : sites P ⊆ S)
    (hw : Place (insert r S) (insert p P) W) :
    ∃ U, Place S P U ∧ ∃ x ∈ p.body, W = (insert r U).erase x := by
  obtain ⟨x,hx,hgap⟩ := hw.gap p (mem_insert_self _ _)
  let U := (W ∪ p.body).erase r
  have us : U ⊆ S := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact (mem_insert.mp (union_subset hw.sub h.body_sub hy)).resolve_left hne
  refine ⟨U,⟨us,?_,?_⟩,x,hx,?_⟩
  · intro y hy
    refine mem_erase.mpr ⟨fun e => h.out (e ▸ (mem_core.mp hy).1),?_⟩
    by_cases e : y ∈ p.body
    · exact mem_union_right _ e
    exact mem_union_left _ (hw.keep (by rw [h.core_eq]; exact mem_sdiff.mpr ⟨hy,e⟩))
  · intro q hq
    obtain ⟨z,hz,gap⟩ := hw.gap q (mem_insert_of_mem hq)
    refine ⟨z,hz,fun y hy => ?_⟩
    have hn := disjoint_left.mp (h.dis hi).symm (site hq hy)
    have nr : y ≠ r := fun e => hn (e ▸ h.root)
    dsimp only [U]
    rw [mem_erase,and_iff_right nr,mem_union,or_iff_left hn,gap y hy]
  · have hr : r ∈ W ∪ p.body := mem_union_right _ h.root
    rw [show insert r U = W ∪ p.body from insert_erase hr]
    ext y
    rw [mem_erase,mem_union]
    by_cases e : y ∈ p.body
    · rw [hgap y e]
      tauto
    have ny : y ≠ x := fun he => e (he ▸ hx)
    tauto

end Positions

section Sides

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- No graph-theoretic description of a cycle is needed beyond degree
two, colourability of its punctures, and the four candidates. -/
structure Cycle (p : Block V) : Prop where
  two : ∀ x ∈ p.body, deg G p.body x = 2
  bi : ∀ x ∈ p.body, Bi G (p.body.erase x)
  sub : p.cand ⊆ p.body
  size : 4 ≤ p.cand.card
  thin : ∀ x, deg G p.cand x ≤ 2

/-- A is the original bipartite side. The span S also contains the
entrants assigned to this side. Each placement has the original order.
Fixing one gap costs nothing, and fixing two costs at most one edge. -/
structure Side (A S : Finset V) (P : Finset (Block V)) : Prop where
  inc : sites P ⊆ S
  sep : (↑P : Set (Block V)).PairwiseDisjoint Block.body
  cyc : ∀ p ∈ P, Cycle G p
  quiet : ∀ x ∈ core S P, ∀ y ∈ sites P, ¬ G.Adj x y
  safe : high G A ⊆ core S P
  apart : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ x ∈ p.cand, ∀ y ∈ q.cand, ¬ G.Adj x y
  base : Place S P A
  paint : ∀ U, Place S P U → Bi G U ∧ U.card = A.card
  one : ∀ x ∈ sites P, ∃ U, Place S P U ∧ x ∉ U ∧ cost G U ≤ cost G A
  both : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ x ∈ p.body, ∀ y ∈ q.body,
    ∃ U, Place S P U ∧ x ∉ U ∧ y ∉ U ∧ cost G U ≤ cost G A + 2

/-- Apart from its two cycle edges, the entrant r can see at most
one vertex of the old span. It must be on an earlier block. -/
structure Bud (S : Finset V) (P : Finset (Block V)) (r : V) (p : Block V) : Prop
    extends New S P r p where
  cyc : Cycle G p
  skip : r ∉ p.cand
  cap : deg G S r ≤ 3
  cut : ∀ x ∈ p.body, ∀ y ∈ S, y ∉ p.body → G.Adj x y → x = r ∧ y ∈ sites P

variable {G} {S T A B U W : Finset V} {P Q : Finset (Block V)} {p q : Block V}
  {r x y z : V}

lemma Side.start (ha : Bi G A) : Side G A A ∅ := by
  have e : sites (∅ : Finset (Block V)) = ∅ := by simp [sites]
  have c : core A ∅ = A := by simp [core,e]
  refine ⟨by simp [e], by simp, by simp, by simp [e], ?_, by simp,
    ⟨Subset.rfl,by rw [c],by simp⟩, ?_, by simp [e], by simp⟩
  · rw [c]
    exact filter_subset _ _
  intro U hu
  have h := hu.keep
  rw [c] at h
  rw [Subset.antisymm hu.sub h]
  exact ⟨ha,rfl⟩

lemma Side.high_mono (a : Side G A S P) (hw : core S P ⊆ W) : high G A ⊆ high G W := by
  intro x hx
  have cx := a.safe hx
  refine mem_filter.mpr ⟨hw cx,(mem_filter.mp hx).2.trans (card_le_card ?_)⟩
  intro y hy
  obtain ⟨hy,e⟩ := mem_near.mp hy
  exact mem_near.mpr ⟨hw (mem_core.mpr ⟨a.base.sub hy,fun he => a.quiet x cx y he e⟩),e⟩

lemma Side.conserve (a : Side G A S P) (b : Side G B T Q) (hd : Disjoint S T)
    (hf : Full G A B) (hu : Place S P U) (hw : Place T Q W) : Full G U W := by
  obtain ⟨bu,eu⟩ := a.paint _ hu
  obtain ⟨bw,ew⟩ := b.paint _ hw
  exact hf.replace ⟨bu,bw,hd.mono hu.sub hw.sub⟩ (congrArg₂ (· + ·) eu ew)

lemma Bud.degree (h : Bud G S P r p) :
    deg G (S \ p.body) r ≤ 1 := by
  have sub : p.body.erase r ⊆ S := h.old.trans sdiff_subset
  have e : S ∩ p.body = p.body.erase r := by
    ext y
    rw [mem_inter,mem_erase]
    exact ⟨fun t => ⟨fun he => h.out (he ▸ t.1),t.2⟩,
      fun t => ⟨sub (mem_erase.mpr t),t.2⟩⟩
  have eq := deg_union (G := G) r (disjoint_sdiff_inter S p.body)
  rw [sdiff_union_inter,e,deg_erase_self,h.cyc.two _ h.root] at eq
  have := h.cap
  omega

lemma Bud.contained (h : Bud G S P r p) (hu : Place S P U) :
    p.body ⊆ insert r U := by
  intro x hx
  by_cases e : x = r
  · exact mem_insert.mpr (.inl e)
  exact mem_insert_of_mem (hu.keep (h.old (mem_erase.mpr ⟨e,hx⟩)))

lemma Bud.paint (h : Bud G S P r p) (a : Side G A S P) (hu : Place S P U)
    (hx : x ∈ p.body) :
    Bi G ((insert r U).erase x) ∧ ((insert r U).erase x).card = A.card := by
  obtain ⟨b,e⟩ := a.paint _ hu
  have er : r ∉ U := fun hr => h.out (hu.sub hr)
  have eq : (insert r U).erase x = p.body.erase x ∪ (U \ p.body) := by
    ext y
    have hs : y ∈ p.body → y ∈ insert r U := fun hy => h.contained hu hy
    rw [mem_insert] at hs
    simp only [mem_erase,mem_insert,mem_union,mem_sdiff]
    have := h.root
    grind
  constructor
  · rw [eq]
    apply (h.cyc.bi x hx).join (b.mono sdiff_subset)
      (disjoint_sdiff.mono_left (erase_subset _ _))
    intro i hi j hj e k hk l hl f
    obtain ⟨hj,nj⟩ := mem_sdiff.mp hj
    obtain ⟨hl,nl⟩ := mem_sdiff.mp hl
    obtain ⟨rfl,_⟩ := h.cut i (mem_erase.mp hi).2 j (hu.sub hj) nj e
    obtain ⟨rfl,_⟩ := h.cut k (mem_erase.mp hk).2 l (hu.sub hl) nl f
    exact ⟨rfl,deg_le_one.mp h.degree _ (mem_sdiff.mpr ⟨hu.sub hj,nj⟩) e
      _ (mem_sdiff.mpr ⟨hu.sub hl,nl⟩) f⟩
  · rw [card_erase_of_mem (h.contained hu hx),card_insert_of_notMem er,e,Nat.add_sub_cancel]

lemma Bud.cost_le (h : Bud G S P r p) (hu : Place S P U) (hx : x ∈ p.body) :
    cost G ((insert r U).erase x) + 4 ≤ cost G U + 2 * deg G U r := by
  have er : r ∉ U := fun hr => h.out (hu.sub hr)
  have hl := deg_mono (G := G) x (h.contained hu)
  rw [h.cyc.two x hx] at hl
  have he := cost_erase (G := G) (h.contained hu hx)
  rw [cost_insert er] at he
  omega

lemma Bud.pin_both (h : Bud G S P r p) (a : Side G A S P)
    (hx : x ∈ p.body) (hy : y ∈ sites P) :
    ∃ W, Place (insert r S) (insert p P) W ∧ x ∉ W ∧ y ∉ W ∧ cost G W ≤ cost G A + 2 := by
  obtain ⟨U,hu,hyu,c⟩ := a.one y hy
  have yr : y ≠ r := fun e => h.out (e ▸ a.inc hy)
  refine ⟨_,h.put a.inc hu hx,notMem_erase _ _,?_,?_⟩
  · intro he
    exact hyu ((mem_insert.mp (mem_erase.mp he).2).resolve_left yr)
  · have := h.cost_le hu hx
    have := (deg_mono (G := G) r hu.sub).trans h.cap
    omega

lemma Bud.preserve (h : Bud G S P r p) (a : Side G A S P) :
    high G A ⊆ core (insert r S) (insert p P) := by
  rw [h.core_eq]
  intro x hx
  refine mem_sdiff.mpr ⟨a.safe hx,fun hxp => ?_⟩
  obtain ⟨ha,d⟩ := mem_filter.mp hx
  have ne : x ≠ r := fun e => h.out (e ▸ a.base.sub ha)
  have sub : near G A x ⊆ near G p.body x := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_near.mp hy
    refine mem_near.mpr ⟨?_,e⟩
    by_contra hn
    exact ne (h.cut x hxp y (a.base.sub hy) hn e).1
  have hi : deg G A x ≤ deg G p.body x := card_le_card sub
  rw [h.cyc.two x hxp] at hi
  omega

/-- Append a cycle. Its single prescribed gap can use the placement
witnessing degree two. With two prescriptions only the new bridge
might survive. -/
lemma Side.expand (a : Side G A S P) (h : Bud G S P r p)
    (hu : Place S P U) (hc : cost G U ≤ cost G A) (du : deg G U r = 2) :
    Side G A (insert r S) (insert p P) := by
  have cc (x) (hx : x ∈ p.cand) : x ∈ core S P :=
    h.old (mem_erase.mpr ⟨fun e => h.skip (e ▸ hx),h.cyc.sub hx⟩)
  refine ⟨?_,?_,?_,?_,h.preserve a,?_,h.lift a.inc a.base,?_,?_,?_⟩
  · rw [sites_insert]
    exact union_subset h.body_sub (a.inc.trans (subset_insert _ _))
  · rw [coe_insert,Set.pairwiseDisjoint_insert]
    exact ⟨a.sep,fun q hq _ => (h.dis a.inc).mono_right (fun _ hy => site hq hy)⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact h.cyc
    · exact a.cyc _ hq
  · rw [h.core_eq,sites_insert]
    intro x hx y hy e
    obtain ⟨cx,nx⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hy with hy|hy
    · exact (mem_core.mp cx).2 (h.cut y hy x (mem_core.mp cx).1 nx e.symm).2
    · exact a.quiet x cx y hy e
  · intro q hq' t ht' ne x hx y hy e
    rcases mem_insert.mp hq' with rfl|hq <;> rcases mem_insert.mp ht' with rfl|ht
    · exact ne rfl
    · exact a.quiet x (cc _ hx) y (site ht ((a.cyc _ ht).sub hy)) e
    · exact a.quiet y (cc _ hy) x (site hq ((a.cyc _ hq).sub hx)) e.symm
    · exact a.apart q hq t ht ne x hx y hy e
  · intro W hw
    obtain ⟨Z,hz,x,hx,rfl⟩ := h.split a.inc hw
    exact h.paint a hz hx
  · rw [sites_insert]
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · refine ⟨_,h.put a.inc hu hx,notMem_erase _ _,?_⟩
      have := h.cost_le hu hx
      omega
    obtain ⟨Z,hz,hxz,cz⟩ := a.one x hx
    exact ⟨Z,h.lift a.inc hz,hxz,cz⟩
  · intro q hq' t ht' ne x hx y hy
    rcases mem_insert.mp hq' with rfl|hq <;> rcases mem_insert.mp ht' with rfl|ht
    · exact (ne rfl).elim
    · exact h.pin_both a hx (site ht hy)
    · obtain ⟨W,hw,ey,ex,c⟩ := h.pin_both a hy (site hq hx)
      exact ⟨W,hw,ex,ey,c⟩
    obtain ⟨Z,hz,ex,ey,c⟩ := a.both q hq t ht ne x hx y hy
    exact ⟨Z,h.lift a.inc hz,ex,ey,c⟩

/-- If a hole sees only two occupied vertices on a side, any such
vertex on a block retains both cycle neighbours. Otherwise moving
the gap to it would let us add the hole. This only needs fullness. -/
lemma Side.support (a : Side G A S P) (ht : G.CliqueFree 3)
    (hu : Place S P U) (hf : Full G U B) (hd : Disjoint S B)
    (hr : r ∉ S) (hb : r ∉ B) (dr : deg G U r ≤ 2)
    (hx : x ∈ U) (e : G.Adj r x) (hs : x ∈ sites P) : 2 ≤ deg G U x := by
  obtain ⟨p,hp,hxp⟩ := mem_sites.mp hs
  obtain ⟨z,hz,gap⟩ := hu.gap p hp
  have nz : z ∉ U := fun h => (gap z hz).mp h rfl
  have rz : G.Adj r z := by
    by_contra hn
    have hv := hu.switch a.inc a.sep hp hxp hz gap
    obtain ⟨bv,ev⟩ := a.paint _ hv
    have eq := (a.paint _ hu).2
    have full := hf.replace ⟨bv,hf.right,hd.mono_left hv.sub⟩ (by rw [ev,eq])
    have low := full.two (fun he => hr (hv.sub he)) hb
    have lt := deg_lt (erase_subset x (insert z U)) (mem_insert_of_mem hx) (notMem_erase _ _) e
    rw [deg_insert _ nz,if_neg hn] at lt
    omega
  have hn := no_triangle ht e rz
  have sub : near G p.body x ⊆ near G U x := by
    intro y hy
    obtain ⟨hy,ex⟩ := mem_near.mp hy
    exact mem_near.mpr ⟨(gap _ hy).mpr (fun he => hn (he ▸ ex)),ex⟩
  exact ((a.cyc _ hp).two x hxp).symm.trans_le (card_le_card sub)

/-- At minimum cost a tight hole therefore misses all old sites. -/
lemma Side.tight (a : Side G A S P) (ht : G.CliqueFree 3)
    (hu : Place S P U) (ho : Opt G U B) (hd : Disjoint S B)
    (hr : r ∉ S) (hb : r ∉ B) (dr : deg G U r = 2)
    (hx : x ∈ U) (e : G.Adj r x) : x ∈ core S P := by
  have nr : r ∉ U := fun he => hr (hu.sub he)
  refine mem_core.mpr ⟨hu.sub hx,fun hs => ?_⟩
  have hop : Opt G ((insert r U).erase r) B := by rwa [erase_insert nr]
  have di : Disjoint (insert r U) B := disjoint_insert_left.mpr ⟨hb,ho.dis⟩
  have dx := (hop.move di (mem_insert_self _ _) (by simpa) (mem_insert_of_mem hx) e).2
  rw [deg_insert _ nr,if_pos e.symm] at dx
  have := a.support ht hu ho.toFull hd hr hb dr.le hx e hs
  omega

/-- A degree-two, non-bipartite block in a triangle-free graph has
two disjoint edges left after the entrant is removed. -/
lemma four_sites (ht : G.CliqueFree 3) (hr : r ∈ U)
    (two : ∀ x ∈ U, deg G U x = 2) (bi : Bi G (U.erase r)) (bad : ¬ Bi G U) :
    ∃ K : Finset V, K ⊆ U ∧ r ∉ K ∧ 4 ≤ K.card ∧ ∀ v, deg G K v ≤ 2 := by
  obtain ⟨x,y,xy,hx,hy,rx,ry,exh⟩ := deg_two (two r hr)
  have other (v) (hv : v ∈ U) : ∃ w ∈ U, w ≠ r ∧ G.Adj v w := by
    obtain ⟨a,b,ab,ha,hb,va,vb,-⟩ := deg_two (two v hv)
    by_cases e : a = r
    · exact ⟨b,hb,fun ee => ab (e.trans ee.symm),vb⟩
    exact ⟨a,ha,e,va⟩
  obtain ⟨a,ha,ar,xa⟩ := other x hx
  obtain ⟨b,hb,br,yb⟩ := other y hy
  have ab : a ≠ b := by
    rintro rfl
    obtain ⟨f,hf⟩ := bi
    have hxa := hf x (mem_erase.mpr ⟨rx.ne.symm,hx⟩) a (mem_erase.mpr ⟨ar,ha⟩) xa
    have hya := hf y (mem_erase.mpr ⟨ry.ne.symm,hy⟩) a (mem_erase.mpr ⟨ar,ha⟩) yb
    have eq : f x = f y := by
      revert hxa hya
      cases f x <;> cases f y <;> cases f a <;> simp
    let g := update f r (!(f x))
    have ok (v) (hv : v ∈ U) (e : G.Adj r v) : g r ≠ g v := by
      dsimp only [g]
      rw [update_self,update_of_ne e.ne.symm]
      rcases exh v hv e with rfl|rfl <;> simp [eq]
    apply bad
    refine ⟨g,fun v hv w hw e => ?_⟩
    by_cases ev : v = r
    · subst v
      exact ok _ hw e
    by_cases ew : w = r
    · subst w
      exact (ok _ hv e.symm).symm
    dsimp only [g]
    rw [update_of_ne ev,update_of_ne ew]
    exact hf _ (mem_erase.mpr ⟨ev,hv⟩) _ (mem_erase.mpr ⟨ew,hw⟩) e
  have edge (v i j : V) (e : G.Adj i j) : deg G {i,j} v ≤ 1 := by
    apply deg_le_one.mpr
    simp only [mem_insert,mem_singleton]
    rintro c (rfl|rfl) ec d (rfl|rfl) ed
    · rfl
    · exact (no_triangle ht ec ed e).elim
    · exact (no_triangle ht ed ec e).elim
    · rfl
  have ay : a ≠ y := fun e => no_triangle ht rx ry (e ▸ xa)
  have xb : x ≠ b := fun e => no_triangle ht ry rx (e.symm ▸ yb)
  have dis : Disjoint ({x,a} : Finset V) {y,b} := by
    simp [xy.symm,xb.symm,ay.symm,ab.symm]
  refine ⟨{x,a} ∪ {y,b},by simp [insert_subset_iff,hx,ha,hy,hb],
    by simp [rx.ne,ry.ne,ar.symm,br.symm],?_,?_⟩
  · rw [card_union_of_disjoint dis]
    simp [xa.ne,yb.ne]
  · intro v
    rw [deg_union v dis]
    exact add_le_add (edge v _ _ xa) (edge v _ _ yb)

/-- Collect all degree-two vacancies reachable by exchanges, without
having to enumerate a cycle. The exchange lemma makes this set closed
under adjacency in the augmented position. -/
lemma Side.sprout (a : Side G A S P) (ht : G.CliqueFree 3)
    (hu : Place S P U) (ho : Opt G U B) (hd : Disjoint S B)
    (hr : r ∉ S) (hb : r ∉ B) (dr : deg G U r = 2) (cap : deg G S r ≤ 3) :
    ∃ p, Bud G S P r p := by
  classical
  let L := insert r U
  have nr : r ∉ U := fun he => hr (hu.sub he)
  have dl : Disjoint L B := disjoint_insert_left.mpr ⟨hb,ho.dis⟩
  let C := (insert r (core S P)).filter fun x => Opt G (L.erase x) B ∧ deg G L x = 2
  have root : r ∈ C := mem_filter.mpr
    ⟨mem_insert_self _ _,by simpa only [L,erase_insert nr,deg_insert_self] using And.intro ho dr⟩
  have sub : C ⊆ L := (filter_subset _ _).trans (insert_subset_insert _ hu.keep)
  have old : C.erase r ⊆ core S P := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact (mem_insert.mp (mem_filter.mp hx).1).resolve_left ne
  have closed (x) (hx : x ∈ C) (y) (hy : y ∈ L) (e : G.Adj x y) : y ∈ C := by
    obtain ⟨_,ox,dx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨?_,ox.move dl (sub hx) dx hy e⟩
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    by_cases ex : x = r
    · subst x
      exact a.tight ht hu ho hd hr hb dr hy e
    exact mem_core.mpr ⟨hu.sub hy,fun he => a.quiet _ (old (mem_erase.mpr ⟨ex,hx⟩)) y he e⟩
  have two (x) (hx : x ∈ C) : deg G C x = 2 := by
    have eq : near G C x = near G L x := by
      apply Subset.antisymm (filter_subset_filter _ sub)
      intro y hy
      obtain ⟨hy,e⟩ := mem_near.mp hy
      exact mem_near.mpr ⟨closed _ hx _ hy e,e⟩
    exact (congrArg card eq).trans (mem_filter.mp hx).2.2
  have bi (x) (hx : x ∈ C) : Bi G (C.erase x) :=
    (mem_filter.mp hx).2.1.left.mono (erase_subset_erase _ sub)
  have bad : ¬ Bi G C := by
    intro h
    have sl : L \ C ⊆ U := by
      intro y hy
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      exact (mem_insert.mp hy).resolve_left (fun e => hn (e ▸ root))
    apply ho.no_add nr hb
    change Bi G L
    rw [← union_sdiff_of_subset sub]
    exact h.join (ho.left.mono sl) disjoint_sdiff fun x hx y hy e =>
      ((mem_sdiff.mp hy).2 (closed x hx y (mem_sdiff.mp hy).1 e)).elim
  obtain ⟨K,sk,nk,ck,bk⟩ := four_sites ht root two (bi _ root) bad
  refine ⟨⟨C,K⟩,⟨hr,root,old⟩,⟨two,bi,sk,ck,bk⟩,nk,cap,?_⟩
  intro x hx y hy hn e
  have hs : y ∈ sites P := by
    by_contra ns
    exact hn (closed _ hx _ (mem_insert_of_mem (hu.keep (mem_core.mpr ⟨hy,ns⟩))) e)
  refine ⟨?_,hs⟩
  by_contra ne
  exact a.quiet x (old (mem_erase.mpr ⟨ne,hx⟩)) y hs e

/-- Unless the span can grow, it receives at least three edges from
each unassigned hole. With exactly three edges no site is touched. -/
lemma Side.stuck (a : Side G A S P) (ht : G.CliqueFree 3) (ho : Opt G A B)
    (hd : Disjoint S B) (hr : r ∉ S) (hb : r ∉ B)
    (stop : ∀ P', ¬ Side G A (insert r S) P') :
    3 ≤ deg G S r ∧ (deg G S r ≤ 3 → ∀ x ∈ sites P, ¬ G.Adj r x) := by
  have aux (cap : deg G S r ≤ 3) (U : Finset V) (hu : Place S P U)
      (c : cost G U ≤ cost G A) : 3 ≤ deg G U r := by
    obtain ⟨bu,eu⟩ := a.paint _ hu
    have op := ho.replace ⟨bu,ho.right,hd.mono_left hu.sub⟩
      (congrArg (· + B.card) eu) (Nat.add_le_add_right c _)
    have low := op.two (fun he => hr (hu.sub he)) hb
    by_contra! small
    have dr : deg G U r = 2 := by omega
    obtain ⟨p,hp⟩ := a.sprout ht hu op hd hr hb dr cap
    exact stop _ (a.expand hp hu c dr)
  constructor
  · by_contra! lt
    exact lt.not_ge ((aux lt.le A a.base le_rfl).trans (deg_mono _ a.base.sub))
  · intro cap x hx e
    obtain ⟨U,hu,nx,c⟩ := a.one x hx
    exact (deg_lt hu.sub (a.inc hx) nx e).not_ge (cap.trans (aux cap _ hu c))

def Clear (G : SimpleGraph V) (S T : Finset V) (P Q : Finset (Block V)) : Prop :=
  ∀ r, r ∉ S → r ∉ T → ∀ x, (x ∈ sites P ∨ x ∈ sites Q ∨ (x ∉ S ∧ x ∉ T)) →
    ¬ G.Adj r x

lemma span_pair [Fintype V] (ht : G.CliqueFree 3) (hd : ∀ v, G.degree v ≤ 6)
    (ho : Opt G A B) :
    ∃ S T P Q, Side G A S P ∧ Side G B T Q ∧ Disjoint S T ∧ Clear G S T P Q := by
  classical
  let M := (univ : Finset (Finset V × Finset V)).filter fun w =>
    Disjoint w.1 w.2 ∧ ∃ P Q, Side G A w.1 P ∧ Side G B w.2 Q
  have start : (A,B) ∈ M := mem_filter.mpr
    ⟨mem_univ _,ho.dis,∅,∅,Side.start ho.left,Side.start ho.right⟩
  obtain ⟨⟨S,T⟩,hm,hmax⟩ := M.exists_max_image (fun w => w.1.card + w.2.card) ⟨_,start⟩
  obtain ⟨_,ds,P,Q,a,b⟩ := mem_filter.mp hm
  change Disjoint S T at ds
  change Side G A S P at a
  change Side G B T Q at b
  refine ⟨S,T,P,Q,a,b,ds,?_⟩
  intro r rs rt
  have sa : ∀ P', ¬ Side G A (insert r S) P' := by
    intro P' ha
    have he : (insert r S,T) ∈ M :=
      mem_filter.mpr ⟨mem_univ _,disjoint_insert_left.mpr ⟨rt,ds⟩,P',Q,ha,b⟩
    have := hmax _ he
    simp only [card_insert_of_notMem rs] at this
    omega
  have sb : ∀ Q', ¬ Side G B (insert r T) Q' := by
    intro Q' hb
    have he : (S,insert r T) ∈ M :=
      mem_filter.mpr ⟨mem_univ _,disjoint_insert_right.mpr ⟨rs,ds⟩,P,Q',a,hb⟩
    have := hmax _ he
    simp only [card_insert_of_notMem rt] at this
    omega
  obtain ⟨ls,fs⟩ := a.stuck ht ho (ds.mono_right b.base.sub) rs (fun e => rt (b.base.sub e)) sa
  obtain ⟨lt,ft⟩ := b.stuck ht ho.swap (ds.symm.mono_right a.base.sub) rt
    (fun e => rs (a.base.sub e)) sb
  have bound (X) : deg G X r ≤ 6 := (deg_le_total r X).trans (hd r)
  have sum := bound (S ∪ T)
  rw [deg_union r ds] at sum
  intro x hx e
  rcases hx with hs|ht|⟨xs,xt⟩
  · exact fs (by omega) _ hs e
  · exact ft (by omega) _ ht e
  have he := bound (insert x (S ∪ T))
  rw [deg_insert _ (show x ∉ S ∪ T by simp [xs,xt]),if_pos e,deg_union _ ds] at he
  omega

end Sides

section Contacts

variable {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T A B U W : Finset V} {P Q : Finset (Block V)} {r x y : V}

lemma Side.chosen (a : Side G A S P) : choices P ⊆ sites P := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_choices.mp hx
  exact site hp ((a.cyc p hp).sub hx)

/-- With at most one neighbour in the core, a hole needs at least
two occupied site neighbours. Otherwise we can orient the two
bipartitions independently to accommodate it. -/
lemma Side.needs_two (a : Side G A S P) (hu : Place S P U)
    (hf : Full G U B) (hr : r ∉ S) (hb : r ∉ B) (dc : deg G (core S P) r ≤ 1) :
    2 ≤ deg G (U ∩ sites P) r := by
  by_contra! small
  have nr : r ∉ U := fun e => hr (hu.sub e)
  have sub : U \ sites P ⊆ core S P :=
    fun _ hx => mem_core.mpr ⟨hu.sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have bl := (hf.left.mono (show U \ sites P ⊆ U from sdiff_subset)).add
    (show r ∉ U \ sites P from fun e => nr (mem_sdiff.mp e).1) ((deg_mono _ sub).trans dc)
  have br := hf.left.mono (show U ∩ sites P ⊆ U from inter_subset_left)
  have di : Disjoint (insert r (U \ sites P)) (U ∩ sites P) :=
    disjoint_insert_left.mpr ⟨fun e => nr (mem_inter.mp e).1,disjoint_sdiff_inter _ _⟩
  have from_r (c) (hc : c ∈ insert r (U \ sites P)) (d) (hd : d ∈ U ∩ sites P)
      (e : G.Adj c d) : c = r :=
    (mem_insert.mp hc).resolve_right fun he => a.quiet c (sub he) d (mem_inter.mp hd).2 e
  apply hf.no_add nr hb
  rw [← sdiff_union_inter U (sites P),← insert_union]
  apply bl.join br di
  intro x hx y hy e z hz w hw f
  have ex := from_r x hx y hy e
  have ez := from_r z hz w hw f
  subst x z
  exact ⟨rfl,deg_le_one.mp (show deg G (U ∩ sites P) r ≤ 1 by omega) _ hy e _ hw f⟩

/-- More than two contacts in the candidate set force two distinct
blocks. Prescribe one adjacent gap in each, leaving at most two
occupied contacts and at most one extra edge in this side. -/
lemma Side.puncture (a : Side G A S P) (cap : deg G S r ≤ 4)
    (many : 2 < deg G (choices P) r) :
    deg G (core S P) r ≤ 1 ∧
      ∃ U, Place S P U ∧ cost G U ≤ cost G A + 2 ∧ deg G U r ≤ 2 := by
  constructor
  · have ds : Disjoint (core S P) (choices P) := sdiff_disjoint.mono_right a.chosen
    have sub : core S P ∪ choices P ⊆ S := union_subset sdiff_subset (a.chosen.trans a.inc)
    have := (deg_mono (G := G) r sub).trans cap
    rw [deg_union _ ds] at this
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (near G (choices P) r).card from lt_trans (by decide) many)
  obtain ⟨hx,ex⟩ := mem_near.mp hx
  obtain ⟨p,hp,xp⟩ := mem_choices.mp hx
  have lt : (near G p.cand r).card < (near G (choices P) r).card :=
    ((a.cyc p hp).thin r).trans_lt many
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hy,ey⟩ := mem_near.mp hy
  obtain ⟨q,hq,yq⟩ := mem_choices.mp hy
  have pq : p ≠ q := fun e => hn (mem_near.mpr ⟨e.symm ▸ yq,ey⟩)
  have xy : x ≠ y := fun e => hn (mem_near.mpr ⟨e ▸ xp,ey⟩)
  obtain ⟨U,hu,nx,ny,hc⟩ := a.both p hp q hq pq x ((a.cyc _ hp).sub xp)
    y ((a.cyc _ hq).sub yq)
  refine ⟨U,hu,hc,?_⟩
  have sub : insert x (insert y U) ⊆ S :=
    insert_subset_iff.mpr ⟨a.inc (a.chosen hx),insert_subset_iff.mpr ⟨a.inc (a.chosen hy),hu.sub⟩⟩
  have := (deg_mono (G := G) r sub).trans cap
  rw [deg_insert _ (show x ∉ insert y U by simp [xy,nx]),if_pos ex,
    deg_insert _ ny,if_pos ey] at this
  omega

/-- The third extremal objective rules out two site neighbours after
the punctures. Delete one of them and put the hole in its place.
The other becomes high, and no old high vertex loses a neighbour. -/
lemma Side.promote (a : Side G A S P) (ht : G.CliqueFree 3)
    (hu : Place S P U) (hf : Full G U W) (hd : Disjoint S W)
    (hr : r ∉ S) (hw : r ∉ W) (dc : deg G (core S P) r ≤ 1)
    (du : deg G U r ≤ 2) (cu : cost G U ≤ cost G A + 2) :
    ∃ Z, Pair G Z W ∧ Z.card = A.card ∧ cost G Z ≤ cost G A ∧
      (high G A).card < (high G Z).card := by
  have two := le_antisymm ((deg_mono (G := G) r
    (show U ∩ sites P ⊆ U from inter_subset_left)).trans du) (a.needs_two hu hf hr hw dc)
  obtain ⟨x,y,xy,hx,hy,ex,ey,-⟩ := deg_two two
  obtain ⟨xu,xs⟩ := mem_inter.mp hx
  obtain ⟨yu,ys⟩ := mem_inter.mp hy
  have dx := a.support ht hu hf hd hr hw du xu ex xs
  have dy := a.support ht hu hf hd hr hw du yu ey ys
  have small : deg G (U.erase x) r ≤ 1 := by
    have := deg_lt (erase_subset x U) xu (notMem_erase x U) ex
    omega
  have nr : r ∉ U.erase x := fun e => hr (hu.sub (mem_erase.mp e).2)
  let Z := insert r (U.erase x)
  have pz : Pair G Z W :=
    ⟨(hf.left.mono (erase_subset x U)).add nr small,hf.right,
      disjoint_insert_left.mpr ⟨hw,hf.dis.mono_left (erase_subset _ _)⟩⟩
  refine ⟨Z,pz,?_,?_,?_⟩
  · have := card_erase_add_one xu
    rw [show Z = insert r (U.erase x) from rfl,card_insert_of_notMem nr,this,(a.paint _ hu).2]
  · dsimp only [Z]
    rw [cost_insert nr]
    have := cost_erase (G := G) xu
    omega
  · have sub : core S P ⊆ Z := by
      intro v hv
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => (mem_core.mp hv).2 (e ▸ xs),hu.keep hv⟩)
    refine card_lt_card ((ssubset_iff_of_subset (a.high_mono sub)).mpr ⟨y,?_,?_⟩)
    · refine mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨xy.symm,yu⟩),?_⟩
      have e := deg_insert (G := G) y (notMem_erase x U)
      rw [insert_erase xu,if_neg (no_triangle ht ey ex)] at e
      dsimp only [Z]
      rw [deg_insert _ nr,if_pos ey.symm]
      omega
    · exact fun h => (mem_core.mp (a.safe h)).2 ys

/-- A site has at most two candidate neighbours across the partition. -/
lemma Side.contacts [Fintype V] (a : Side G A S P) (b : Side G B T Q)
    (ht : G.CliqueFree 3) (hd : ∀ v, G.degree v ≤ 6) (ds : Disjoint S T)
    (best : Best G A B) (hr : r ∈ sites P) : deg G (choices Q) r ≤ 2 := by
  by_contra! many
  have cap : deg G T r ≤ 4 := by
    obtain ⟨p,hp,rp⟩ := mem_sites.mp hr
    have s : p.body ⊆ S := fun _ h => a.inc (site hp h)
    have d := deg_mono (G := G) r s
    rw [(a.cyc _ hp).two _ rp] at d
    have u := (deg_le_total (G := G) r (S ∪ T)).trans (hd r)
    rw [deg_union _ ds] at u
    omega
  obtain ⟨dc,W,hw,cw,dw⟩ := b.puncture cap many
  obtain ⟨U,hu,ru,cu⟩ := a.one r hr
  have hf := b.conserve a ds.symm best.toFull.swap hw hu
  obtain ⟨Z,hz,ez,cz,iz⟩ := b.promote ht hw hf (ds.symm.mono_right hu.sub)
    (disjoint_left.mp ds (a.inc hr)) ru dc dw cw
  have bound := best.top U Z hz.swap (by rw [(a.paint _ hu).2,ez]) (add_le_add cu cz)
  have := card_le_card (a.high_mono hu.keep)
  omega

end Contacts

section Finish

variable {G : SimpleGraph V} {S T A B U W : Finset V} {P Q : Finset (Block V)}

/-- The two Boolean palettes and one extra colour. -/
lemma five (hu : Bi G U) (hw : Bi G W)
    (left : ∀ x, x ∉ U → x ∉ W → ∀ y, y ∉ U → y ∉ W → ¬ G.Adj x y) :
    G.Colorable 5 := by
  obtain ⟨f,hf⟩ := hu
  obtain ⟨g,hg⟩ := hw
  let c (x : V) : Bool ⊕ Bool ⊕ Unit :=
    if x ∈ U then .inl (f x) else if x ∈ W then .inr (.inl (g x)) else .inr (.inr ())
  have ok : ∀ {x y}, G.Adj x y → c x ≠ c y := by
    intro x y e
    dsimp only [c]
    split_ifs <;> simp only [ne_eq,Sum.inl.injEq,Sum.inr.injEq,not_false_eq_true,
      reduceCtorEq]
    · exact hf _ ‹x ∈ U› _ ‹y ∈ U› e
    · exact hg _ ‹x ∈ W› _ ‹y ∈ W› e
    · exact (left _ ‹x ∉ U› ‹x ∉ W› _ ‹y ∉ U› ‹y ∉ W› e).elim
  simpa using (Coloring.mk c ok).colorable

variable [DecidableRel G.Adj]

lemma Side.choose (a : Side G A S P) (f : Block V → V) (hf : ∀ p ∈ P, f p ∈ p.cand) :
    Place S P (S \ P.image f) ∧ P.image f ⊆ sites P ∧
    ∀ x ∈ P.image f, ∀ y ∈ P.image f, ¬ G.Adj x y := by
  have sel (p) (hp : p ∈ P) := (a.cyc _ hp).sub (hf p hp)
  have sub : P.image f ⊆ sites P := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact site hp (sel _ hp)
  refine ⟨⟨sdiff_subset,?_,?_⟩,sub,?_⟩
  · intro x hx
    obtain ⟨hx,nx⟩ := mem_core.mp hx
    exact mem_sdiff.mpr ⟨hx,fun he => nx (sub he)⟩
  · intro p hp
    refine ⟨f p,sel _ hp,fun x hx => ?_⟩
    constructor
    · intro h e
      exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨p,hp,e.symm⟩)
    · intro e
      refine mem_sdiff.mpr ⟨a.inc (site hp hx),fun h => ?_⟩
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      by_cases ne : p = q
      · exact e (by rw [ne])
      exact disjoint_left.mp (a.sep hp hq ne) hx (sel _ hq)
  intro x hx y hy e
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  exact a.apart p hp q hq (fun h => e.ne (congrArg f h)) _ (hf _ hp) _ (hf _ hq) e

/-- Keep only edges of the candidate graph between the two sides.
On each side the different candidate sets are already anticomplete. -/
lemma cross_choice [Fintype V] [Nonempty V] (a : Side G A S P) (b : Side G B T Q)
    (ht : G.CliqueFree 3) (hd : ∀ v, G.degree v ≤ 6) (ds : Disjoint S T)
    (best : Best G A B) :
    ∃ f : Block V → V, (∀ p ∈ P, f p ∈ p.cand) ∧ (∀ q ∈ Q, f q ∈ q.cand) ∧
      ∀ x ∈ P.image f, ∀ y ∈ Q.image f, ¬ G.Adj x y := by
  have dis : Disjoint (choices P) (choices Q) :=
    ds.mono (a.chosen.trans a.inc) (b.chosen.trans b.inc)
  let N (x : V) := univ.filter fun y => G.Adj x y ∧
    ((x ∈ choices P ∧ y ∈ choices Q) ∨ (x ∈ choices Q ∧ y ∈ choices P))
  have mem (x y) : y ∈ N x ↔ G.Adj x y ∧
      ((x ∈ choices P ∧ y ∈ choices Q) ∨ (x ∈ choices Q ∧ y ∈ choices P)) := by
    simp only [N,mem_filter,mem_univ,true_and]
  have sym (x y) (h : x ∈ N y) : y ∈ N x := by
    obtain ⟨e,h⟩ := (mem _ _).mp h
    exact (mem _ _).mpr ⟨e.symm,h.elim (fun he => .inr he.symm) (fun he => .inl he.symm)⟩
  have loop (x) : x ∉ N x := fun h => ((mem _ _).mp h).1.ne rfl
  have sep : (↑(P ∪ Q) : Set (Block V)).PairwiseDisjoint Block.cand := by
    intro p hp q hq ne
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
    · exact (a.sep hp hq ne).mono (a.cyc _ hp).sub (a.cyc _ hq).sub
    · exact dis.mono (fun _ h => mem_choices.mpr ⟨p,hp,h⟩) (fun _ h => mem_choices.mpr ⟨q,hq,h⟩)
    · exact dis.symm.mono (fun _ h => mem_choices.mpr ⟨p,hp,h⟩) (fun _ h => mem_choices.mpr ⟨q,hq,h⟩)
    · exact (b.sep hp hq ne).mono (b.cyc _ hp).sub (b.cyc _ hq).sub
  have large (p) (hp : p ∈ P ∪ Q) : 4 ≤ p.cand.card :=
    (mem_union.mp hp).elim (fun h => (a.cyc _ h).size) (fun h => (b.cyc _ h).size)
  have small (p) (hp : p ∈ P ∪ Q) (x) (hx : x ∈ p.cand) : (N x).card ≤ 2 := by
    rcases mem_union.mp hp with hp|hp
    · have xp := mem_choices.mpr ⟨p,hp,hx⟩
      refine le_trans (card_le_card ?_) (a.contacts b ht hd ds best (a.chosen xp))
      intro y hy
      obtain ⟨e,h⟩ := (mem _ _).mp hy
      exact mem_near.mpr ⟨(h.resolve_right (fun h => disjoint_left.mp dis xp h.1)).2,e⟩
    · have xq := mem_choices.mpr ⟨p,hp,hx⟩
      refine le_trans (card_le_card ?_) (b.contacts a ht hd ds.symm best.swap (b.chosen xq))
      intro y hy
      obtain ⟨e,h⟩ := (mem _ _).mp hy
      exact mem_near.mpr ⟨(h.resolve_left (fun h => disjoint_left.mp dis h.1 xq)).2,e⟩
  obtain ⟨f,hf⟩ := transversal Block.cand N sym loop (P ∪ Q) sep large small
  have fp := fun p hp => hf.1 p (mem_union_left Q hp)
  have fq := fun q hq => hf.1 q (mem_union_right P hq)
  refine ⟨f,fp,fq,?_⟩
  intro x hx y hy e
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  exact hf.2 q (mem_union_right _ hq) p (mem_union_left _ hp) ((mem _ _).mpr
    ⟨e,.inl ⟨mem_choices.mpr ⟨p,hp,fp _ hp⟩,mem_choices.mpr ⟨q,hq,fq _ hq⟩⟩⟩)

theorem colour [Fintype V] (ht : G.CliqueFree 3) (hd : ∀ v, G.degree v ≤ 6) : G.Colorable 5 := by
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨Coloring.mk (fun _ => 0) (fun {v _} _ => (h.false v).elim)⟩
  | inr h =>
    obtain ⟨A,B,best⟩ := best_exists G
    obtain ⟨S,T,P,Q,a,b,ds,clear⟩ := span_pair ht hd best.toOpt
    obtain ⟨f,fp,fq,cross⟩ := cross_choice a b ht hd ds best
    obtain ⟨hu,sp,ip⟩ := a.choose f fp
    obtain ⟨hw,sq,iq⟩ := b.choose f fq
    apply five (a.paint _ hu).1 (b.paint _ hw).1
    have kind (x) (xs : x ∉ S \ P.image f) (xt : x ∉ T \ Q.image f) :
        x ∈ P.image f ∨ x ∈ Q.image f ∨ (x ∉ S ∧ x ∉ T) := by
      simp only [mem_sdiff] at xs xt
      tauto
    have free (x) (xs : x ∉ S) (xt : x ∉ T) (y) (ys : y ∉ S \ P.image f)
        (yt : y ∉ T \ Q.image f) : ¬ G.Adj x y := by
      apply clear x xs xt y
      exact (kind y ys yt).imp (fun hy => sp hy) (Or.imp_left fun hy => sq hy)
    intro x xs xt y ys yt e
    rcases kind x xs xt with xp|xq|⟨nx,mx⟩ <;> rcases kind y ys yt with yp|yq|⟨ny,my⟩
    · exact ip x xp y yp e
    · exact cross x xp y yq e
    · exact free y ny my x xs xt e.symm
    · exact cross y yp x xq e.symm
    · exact iq x xq y yq e
    · exact free y ny my x xs xt e.symm
    all_goals exact free x nx mx y ys yt e

end Finish

end FiveColour

theorem OMA.solution : OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2.H1 := by
  intro W _ H _ ht hd
  classical
  exact FiveColour.colour ht (fun v => (hd v).le)
