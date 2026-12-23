import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R3
import Mathlib

-- Credit: @edjez

/-! Lifting cycles through disjoint cells with consecutive transit lengths. -/
namespace Erdos64GluingWindows

open SimpleGraph Finset

theorem dyadic_in_window {lo hi : ℕ} (large : 3 ≤ lo) (dense : 2*lo-2 ≤ hi) :
    ∃ k ≥ 2, lo ≤ 2^k ∧ 2^k ≤ hi := by
  classical
  have existsPower : ∃ k : ℕ, lo ≤ 2^k := ⟨lo,(Nat.lt_two_pow_self).le⟩
  let k := Nat.find existsPower
  have above : lo ≤ 2^k := Nat.find_spec existsPower
  have kbig : 2 ≤ k := by
    by_contra! small
    interval_cases k <;> norm_num at above <;> omega
  have prior : 2^(k-1) < lo :=
    Nat.lt_of_not_ge (Nat.find_min existsPower (by omega : k-1 < k))
  have exponent : k-1+1=k := by omega
  have limit : 2^k ≤ 2*lo-2 := by
    rw [← exponent, pow_succ]
    omega
  exact ⟨k,kbig,above,limit.trans dense⟩

/-- Every integer between the sums of the lower and upper bounds is attained. -/
theorem choose_sum {I : Type*} (s : Finset I) (lo hi : I → ℕ)
    (ordered : ∀ i, lo i ≤ hi i) {n : ℕ}
    (lower : ∑ i ∈ s, lo i ≤ n) (upper : n ≤ ∑ i ∈ s, hi i) :
    ∃ f : I → ℕ, (∀ i, lo i ≤ f i ∧ f i ≤ hi i) ∧ ∑ i ∈ s, f i = n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => exact ⟨lo, fun i => ⟨le_rfl,ordered i⟩, by simpa [eq_comm] using upper⟩
  | @insert i s outside ih =>
    simp only [Finset.sum_insert outside] at lower upper
    let x := max (lo i) (n - ∑ j ∈ s, hi j)
    have hxlo : lo i ≤ x := le_max_left _ _
    have hxhi : x ≤ hi i := max_le (ordered i) (by omega)
    have leave : ∑ j ∈ s, lo j ≤ n-x := by
      have sums := Finset.sum_le_sum (s := s) (fun j _ => ordered j)
      dsimp [x]
      omega
    have enough : n-x ≤ ∑ j ∈ s, hi j := by
      have := le_max_right (lo i) (n - ∑ j ∈ s, hi j)
      change _ ≤ x at this
      omega
    obtain ⟨f,within,eqn⟩ := ih leave enough
    refine ⟨Function.update f i x, ?_, ?_⟩
    · intro j
      by_cases same : j=i
      · subst j
        simpa using And.intro hxlo hxhi
      · simpa [Function.update_of_ne same] using within j
    · rw [Finset.sum_insert outside,Function.update_self]
      have sum : ∑ j ∈ s, Function.update f i x j = ∑ j ∈ s, f j := by
        apply Finset.sum_congr rfl
        intro j mem
        have ne : j ≠ i := fun eq => outside (eq ▸ mem)
        exact Function.update_of_ne ne _ _
      rw [sum,eqn]
      have xle : x ≤ n := by dsimp [x]; omega
      omega

structure Window {V : Type*} (G : SimpleGraph V) where
  entry : V
  exit : V
  inside : Set V
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  walks : ∀ k, lo ≤ k → k ≤ hi → ∃ p : G.Walk entry exit,
    p.IsPath ∧ p.length+1=k ∧ ∀ v ∈ p.support, v ∈ inside

private theorem head_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : p.support.head? = some x := by cases p <;> rfl

private theorem last_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : p.support.getLast? = some y := by
  rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]

private theorem findSome_some {I V : Type*} (f : I → V) (l : List I) :
    l.findSome? (fun i => some (f i)) = l.head?.map f := by cases l <;> rfl

private theorem sum_to_list {I : Type*} [DecidableEq I] (i : List I) (nodup : i.Nodup)
    (f : I → ℕ) : ∑ x ∈ i.toFinset, f x = (i.map f).sum := by
  induction i with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, entries⟩ := List.nodup_cons.mp nodup
    have outside : x ∉ xs.toFinset := by simpa using fresh
    simp [Finset.sum_insert outside,ih entries]

/-- A circuit of disjoint cells realizes every length in its summed interval. -/
theorem lift {V I : Type*} [DecidableEq I] {G : SimpleGraph V} (w : I → Window G) (indices : List I)
    (distinct : indices.Nodup) (nonempty : indices ≠ [])
    (disjoint : ∀ {i j}, i ≠ j → Disjoint (w i).inside (w j).inside)
    (next : indices.IsChain (fun i j => G.Adj (w i).exit (w j).entry))
    (closing : G.Adj (w (indices.getLast nonempty)).exit (w (indices.head nonempty)).entry)
    {n : ℕ} (large : 3 ≤ n)
    (lower : ∑ i ∈ indices.toFinset, (w i).lo ≤ n)
    (upper : n ≤ ∑ i ∈ indices.toFinset, (w i).hi) :
    cycleGraph n ⊑ G := by
  classical
  obtain ⟨f,inRange,sum⟩ := choose_sum indices.toFinset
    (fun i => (w i).lo) (fun i => (w i).hi) (fun i => (w i).ordered) lower upper
  let spec i := (w i).walks (f i) (inRange i).1 (inRange i).2
  let p (i : I) : G.Walk (w i).entry (w i).exit := Classical.choose (spec i)
  have properties i : (p i).IsPath ∧ (p i).length+1=f i ∧
      ∀ v ∈ (p i).support, v ∈ (w i).inside := Classical.choose_spec (spec i)
  let nodes := indices.flatMap (fun i => (p i).support)
  have nodeCount : nodes.length = n := by
    unfold nodes
    rw [List.length_flatMap]
    have terms : indices.map (fun i => (p i).support.length) = indices.map f :=
      List.map_congr_left (fun i _ => (p i).length_support.trans (properties i).2.1)
    rw [terms, ← sum_to_list indices distinct f, sum]
  have separate : nodes.Nodup := by
    unfold nodes
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (properties i).1.support_nodup, distinct.imp ?_⟩
    intro i j ne a hi hj
    exact Set.disjoint_left.mp (disjoint ne) ((properties i).2.2 a hi) ((properties j).2.2 a hj)
  have hasNodes : nodes ≠ [] := by intro eq; rw [eq] at nodeCount; simp at nodeCount; omega
  have chain : nodes.IsChain G.Adj := by
    change (indices.map (fun i => (p i).support)).flatten.IsChain G.Adj
    rw [List.isChain_flatten (by
      intro h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      exact (p i).support_ne_nil eq)]
    refine ⟨?_,?_⟩
    · intro l hl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
      exact (p i).isChain_adj_support
    · apply (List.isChain_map _).mpr
      apply next.imp
      intro i j link a ha b hb
      simp [last_support] at ha
      simp [head_support] at hb
      simpa [ha,hb] using link
  have first : nodes.head hasNodes = (w (indices.head nonempty)).entry := by
    have atFirst : nodes.head? = some (w (indices.head nonempty)).entry := by
      unfold nodes
      simp [List.head?_flatMap,head_support,findSome_some,List.head?_eq_some_head nonempty]
    exact Option.some.inj ((List.head?_eq_some_head hasNodes).symm.trans atFirst)
  have last : nodes.getLast hasNodes = (w (indices.getLast nonempty)).exit := by
    have lastFound : nodes.getLast? = some (w (indices.getLast nonempty)).exit := by
      unfold nodes
      simp [List.getLast?_flatMap,last_support,findSome_some,List.getLast?_eq_some_getLast nonempty]
    exact Option.some.inj ((List.getLast?_eq_some_getLast hasNodes).symm.trans lastFound)
  let path := Walk.ofSupport nodes hasNodes chain
  have pathOK : path.IsPath := by
    apply Walk.IsPath.mk'
    simpa [path] using separate
  have edge : G.Adj (nodes.getLast hasNodes) (nodes.head hasNodes) := by
    rw [first,last]
    exact closing
  have count : (Walk.cons edge path).length = n := by
    simp [path,Walk.length_ofSupport,nodeCount]
    omega
  refine (cycleGraph_isContained_iff (by omega)).mpr
    ⟨_,Walk.cons edge path,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using pathOK,?_⟩,count⟩
  omega

/-- The local obstruction used in the weighted-cover argument. -/
theorem lift_dyadic {V I : Type*} [DecidableEq I] {G : SimpleGraph V} (w : I → Window G) (indices : List I)
    (distinct : indices.Nodup) (nonempty : indices ≠ [])
    (disjoint : ∀ {i j}, i ≠ j → Disjoint (w i).inside (w j).inside)
    (next : indices.IsChain (fun i j => G.Adj (w i).exit (w j).entry))
    (closing : G.Adj (w (indices.getLast nonempty)).exit (w (indices.head nonempty)).entry)
    (large : 3 ≤ ∑ i ∈ indices.toFinset, (w i).lo)
    (dense : 2*(∑ i ∈ indices.toFinset, (w i).lo)-2 ≤ ∑ i ∈ indices.toFinset, (w i).hi) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨k,hk,lower,upper⟩ := dyadic_in_window large dense
  exact ⟨k,hk,lift w indices distinct nonempty disjoint next closing (large.trans lower) lower upper⟩

end Erdos64GluingWindows

/- The allowable small-cell transit profiles, and their short-cycle restrictions. -/
namespace Erdos64SmallCells

open SimpleGraph Finset Erdos64GluingWindows

abbrev Profile := Fin 6

abbrev low : Profile → ℕ := ![1,2,3,4,4,6]
abbrev high : Profile → ℕ := ![1,3,7,7,15,15]

def squareException (profiles : List Profile) : Prop :=
  (profiles.count 0 = 3 ∧ profiles.count 1 = 1) ∨
    (profiles.count 0 = 1 ∧ profiles.count 1 = 2 ∧ profiles.count 3 = 1)

instance (l : List Profile) : Decidable (squareException l) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

theorem square_table :
    ∀ a b c d : Profile,
      (∃ k : Fin 4, low a+low b+low c+low d ≤ 2^(k.val+2) ∧
        2^(k.val+2) ≤ high a+high b+high c+high d) ∨ squareException [a,b,c,d] := by
  decide +kernel

theorem bigon_table :
    ∀ a b : Profile, a ≠ 0 ∨ b ≠ 0 →
      ∃ k : Fin 4, low a+low b ≤ 2^(k.val+2) ∧ 2^(k.val+2) ≤ high a+high b := by
  decide +kernel

private theorem window_from_square (ts : List Profile) (len : ts.length = 4)
    (ordinary : ¬ squareException ts) :
    ∃ k : Fin 4, (ts.map low).sum ≤ 2^(k.val+2) ∧ 2^(k.val+2) ≤ (ts.map high).sum := by
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, ts = [a,b,c,d] := by
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,es⟩⟩⟩⟩⟩ <;> simp_all
  simpa [Nat.add_assoc] using (square_table a b c d).resolve_right ordinary

private theorem cost_of_list {I : Type*} [DecidableEq I] (s : List I) (nd : s.Nodup)
    (f : I → ℕ) : ∑ i ∈ s.toFinset, f i = (s.map f).sum := by
  induction s with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨no,b⟩ := List.nodup_cons.mp nd
    have skip : v ∉ vs.toFinset := by simpa using no
    simp [Finset.sum_insert skip,ih b]

/-- A square in a small-cell contraction forces a dyadic cycle unless its transit
profiles have one of the two exceptional multisets. -/
theorem lift_square {V I : Type*} [DecidableEq I] {G : SimpleGraph V}
    (w : I → Window G) (profile : I → Profile)
    (correct : ∀ i, (w i).lo = low (profile i) ∧ (w i).hi = high (profile i))
    (indices : List I) (length : indices.length = 4) (distinct : indices.Nodup)
    (nonempty : indices ≠ [])
    (disjoint : ∀ {i j}, i ≠ j → Disjoint (w i).inside (w j).inside)
    (next : indices.IsChain (fun i j => G.Adj (w i).exit (w j).entry))
    (closing : G.Adj (w (indices.getLast nonempty)).exit (w (indices.head nonempty)).entry)
    (ordinary : ¬ squareException (indices.map profile)) :
    ∃ k : Fin 4, cycleGraph (2^(k.val+2)) ⊑ G := by
  obtain ⟨k,lo,hi⟩ := window_from_square (indices.map profile) (by simpa using length) ordinary
  refine ⟨k,lift w indices distinct nonempty disjoint next closing ?_ ?_ ?_⟩
  · have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ k.val+2 by omega)
    exact (by decide : 3 ≤ 2^2).trans this
  · rw [cost_of_list indices distinct]
    simpa only [List.map_map,Function.comp_def,← funext (fun i => (correct i).1)] using lo
  · rw [cost_of_list indices distinct]
    simpa only [List.map_map,Function.comp_def,← funext (fun i => (correct i).2)] using hi

/-- Two contracted parallel edges with a nonsingleton endpoint force a dyadic cycle. -/
theorem lift_bigon {V I : Type*} [DecidableEq I] {G : SimpleGraph V}
    (w : I → Window G) (a b : I)
    (disjoint : Disjoint (w a).inside (w b).inside)
    (forward : G.Adj (w a).exit (w b).entry) (back : G.Adj (w b).exit (w a).entry)
    (pa pb : Profile) (nontrivial : pa ≠ 0 ∨ pb ≠ 0)
    (alo : (w a).lo = low pa) (ahi : (w a).hi = high pa)
    (blo : (w b).lo = low pb) (bhi : (w b).hi = high pb) :
    ∃ k : Fin 4, cycleGraph (2^(k.val+2)) ⊑ G := by
  obtain ⟨k,lo,hi⟩ := bigon_table pa pb nontrivial
  let i : Bool → I := fun v => if v then a else b
  let ww : Bool → Window G := w ∘ i
  have hdis : ∀ {c d}, c ≠ d → Disjoint (ww c).inside (ww d).inside := by
    intro c d h
    cases c <;> cases d <;> simp_all [ww,i,disjoint_comm]
  have nd' : [true,false].Nodup := by simp
  refine ⟨k,lift ww [true,false] nd' (by simp) hdis
    (by simpa [ww,i] using forward) (by simpa [ww,i] using back) ?_ ?_ ?_⟩
  · have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ k.val+2 by omega)
    exact (by decide : 3 ≤ 2^2).trans this
  · simpa [cost_of_list _ nd',ww,i,alo,blo] using lo
  · simpa [cost_of_list _ nd',ww,i,ahi,bhi] using hi

/-- Profiles for the three unordered port pairs, in an arbitrary chosen
orientation. The asymmetric order-seven and order-fifteen cells may put
their special pair in any of the three positions. -/
def kindProfiles (kind : Fin 5) (special : Fin 3) (pair : Fin 3) : Profile :=
  match kind.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => if pair = special then 3 else 2
  | _ => if pair = special then 5 else 4

abbrev kindSlack : Fin 5 → ℤ := ![-3,-3,3,1,17]

def slack (profile : Profile) : ℤ := (high profile : ℤ) - 2 * (low profile : ℤ)

theorem sum_slack :
    ∀ kind : Fin 5, ∀ special : Fin 3,
      (∑ pair : Fin 3, slack (kindProfiles kind special pair)) = kindSlack kind := by
  decide +kernel

end Erdos64SmallCells

/- An edge weighting of a bridgeless subcubic graph with nonnegative total
weight has a nonnegative-weight simple cycle. -/
namespace Erdos64BridgelessWeights

open SimpleGraph Finset
open scoped Classical symmDiff
noncomputable section

variable {V : Type*} [Fintype V]

local instance (priority := high) graphAdjDecision (G : SimpleGraph V) :
    DecidableRel G.Adj := fun _ _ => Classical.propDecidable _

def edges (G : SimpleGraph V) : Finset (Sym2 V) := G.edgeFinset

def weight (w : Sym2 V → ℤ) (G : SimpleGraph V) : ℤ := ∑ e ∈ (edges G), w e

/-- Add the weights of the two incidences of an undirected edge. -/
def edgeWeight (half : V → V → ℤ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun u v => half u v + half v u, fun u v => add_comm (half u v) (half v u)⟩

/-- Summing the two incidence weights per edge is the same as summing over
all incidences grouped by their first endpoint. -/
theorem weight_eq_sum_neighbors (G : SimpleGraph V) (half : V → V → ℤ) :
    weight (edgeWeight half) G =
      ∑ v, ∑ u : G.neighborSet v, half v u.val := by
  classical
  have byEdge : (∑ d : G.Dart, half d.fst d.snd) = weight (edgeWeight half) G := by
    unfold weight
    calc
      (∑ d : G.Dart, half d.fst d.snd) =
          ∑ e ∈ edges G, ∑ d : G.Dart with d.edge = e, half d.fst d.snd :=
        (Finset.sum_fiberwise_of_maps_to (fun d _ => mem_edgeFinset.mpr d.edge_mem) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        induction e using Sym2.ind with
        | h a b =>
          let d : G.Dart := ⟨(a,b),mem_edgeFinset.mp he⟩
          change (∑ t : G.Dart with t.edge = d.edge, half t.fst t.snd) = _
          rw [d.edge_fiber,Finset.sum_pair d.symm_ne.symm]
          rfl
  rw [← byEdge]
  calc
    (∑ d : G.Dart, half d.fst d.snd) =
        ∑ v, ∑ d : G.Dart with d.fst = v, half d.fst d.snd :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [G.dart_fst_fiber,Finset.sum_image (G.dartOfNeighborSet_injective v).injOn]
      rfl

private def edgeCount (G : SimpleGraph V) : ℕ := (edges G).card

@[simp] private theorem mem_edges {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edges G ↔ e ∈ G.edgeSet := mem_edgeFinset

private theorem edges_subset {G H : SimpleGraph V} (h : G ≤ H) : edges G ⊆ edges H :=
  edgeFinset_subset_edgeFinset.mpr h

abbrev EvenGraphs (G : SimpleGraph V) :=
  {H : SimpleGraph V // H ≤ G ∧ ∀ v, Even (H.degree v)}

def evenCount (G : SimpleGraph V) : ℕ := Fintype.card (EvenGraphs G)

private theorem even_symmDiff {G H : SimpleGraph V}
    (evenG : ∀ v, Even (G.degree v)) (evenH : ∀ v, Even (H.degree v)) :
    ∀ v, Even ((G ∆ H).degree v) := by
  intro v
  let A := G.neighborFinset v
  let B := H.neighborFinset v
  have d : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun e eA eB =>
    (Finset.mem_sdiff.mp eA).2 (Finset.mem_sdiff.mp eB).1
  have h : (G ∆ H).degree v = (#A - #(A ∩ B)) + (#B - #(A ∩ B)) := by
    rw [← card_neighborFinset_eq_degree, symmDiff_def, neighborFinset_sup,
      neighborFinset_sdiff, neighborFinset_sdiff]
    change #((A \ B) ∪ (B \ A)) = _
    rw [Finset.card_union_of_disjoint d, Finset.card_sdiff, Finset.card_sdiff,
      Finset.inter_comm B A]
  have hA : #(A ∩ B) ≤ #A := card_le_card inter_subset_left
  have hB : #(A ∩ B) ≤ #B := card_le_card inter_subset_right
  obtain ⟨a,ha⟩ : Even #A := evenG v
  obtain ⟨b,hb⟩ : Even #B := evenH v
  exact ⟨a + b - #(A ∩ B), by omega⟩

private def toggle {G : SimpleGraph V} (C : EvenGraphs G) : EvenGraphs G ≃ EvenGraphs G where
  toFun H := ⟨H.val ∆ C.val,
    symmDiff_le_sup.trans (sup_le H.property.1 C.property.1),
    even_symmDiff H.property.2 C.property.2⟩
  invFun H := ⟨H.val ∆ C.val,
    symmDiff_le_sup.trans (sup_le H.property.1 C.property.1),
    even_symmDiff H.property.2 C.property.2⟩
  left_inv _ := Subtype.ext (symmDiff_symmDiff_cancel_right _ _)
  right_inv _ := Subtype.ext (symmDiff_symmDiff_cancel_right _ _)

private theorem toggle_mem {G : SimpleGraph V} {e : Sym2 V} (C H : EvenGraphs G)
    (he : e ∈ (edges C.val)) :
    e ∈ edges (toggle C H).val ↔ e ∉ (edges H.val) := by
  change e ∈ edges (H.val ∆ C.val) ↔ _
  simp only [mem_edges] at he ⊢
  simp [symmDiff_def,he]

private theorem edge_average {G : SimpleGraph V} (w : Sym2 V → ℤ)
    (e : Sym2 V) (C : EvenGraphs G) (he : e ∈ (edges C.val)) :
    (∑ J : EvenGraphs G, if e ∈ (edges J.val) then w e else 0) +
      (∑ J : EvenGraphs G, if e ∈ (edges J.val) then w e else 0) =
      (Fintype.card (EvenGraphs G) : ℤ) * w e := by
  let f (J : EvenGraphs G) := if e ∈ (edges J.val) then w e else (0 : ℤ)
  change (∑ J, f J) + (∑ J, f J) = _
  calc
    (∑ J, f J) + (∑ J, f J) = (∑ J, f J) + (∑ J, f (toggle C J)) := by
      rw [(toggle C).sum_comp f]
    _ = ∑ J, (f J + f (toggle C J)) := Finset.sum_add_distrib.symm
    _ = _ := by
      trans ∑ _ : EvenGraphs G, w e
      · apply Finset.sum_congr rfl
        intro J _
        change (if e ∈ (edges J.val) then w e else 0) +
          (if e ∈ edges (toggle C J).val then w e else 0) = w e
        simp only [toggle_mem C J he]
        split <;> simp_all
      · simp

private theorem degree_eq_ncard (G : SimpleGraph V) (v : V) :
    G.degree v = (G.neighborSet v).ncard := by
  rw [← card_neighborFinset_eq_degree, Set.ncard_eq_toFinset_card]
  congr 1
  ext x
  simp

private theorem degree_of_cycles {G : SimpleGraph V} (h : G.IsCycles) :
    ∀ v, Even (G.degree v) := by
  intro v
  rw [degree_eq_ncard]
  by_cases ne : (G.neighborSet v).Nonempty
  · rw [h ne]
    decide
  · rw [Set.not_nonempty_iff_eq_empty.mp ne, Set.ncard_empty]
    decide

private theorem cycles_of_degree {G H : SimpleGraph V} (hh : H ≤ G)
    (subcubic : ∀ v, G.degree v ≤ 3) (even : ∀ v, Even (H.degree v)) : H.IsCycles := by
  intro v hn
  have up := (degree_le_of_le hh : H.degree v ≤ G.degree v).trans (subcubic v)
  have ne : (H.neighborFinset v).Nonempty := by simpa [neighborFinset_def] using hn
  have pos : 0 < H.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ne
  obtain ⟨k,hk⟩ := even v
  rw [← degree_eq_ncard]
  omega

private theorem covered_of_bridgeless {G : SimpleGraph V}
    (noBridge : ∀ e, e ∈ (edges G) → ¬ G.IsBridge e) :
    ∀ e, e ∈ (edges G) → ∃ J : EvenGraphs G, e ∈ (edges J.val) := by
  intro e he
  obtain ⟨v,p,hp,ep⟩ : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ e ∈ p.edges := by
    by_contra! h
    exact noBridge e he ((isBridge_iff_forall_cycle_notMem (mem_edges.mp he)).2 h)
  refine ⟨⟨p.toSubgraph.spanningCoe,p.toSubgraph.spanningCoe_le,
    degree_of_cycles hp.isCycles_spanningCoe_toSubgraph⟩, ?_⟩
  rw [mem_edges, Subgraph.edgeSet_spanningCoe, p.mem_edges_toSubgraph]
  exact ep

private theorem sum_weight_as_indicators {G : SimpleGraph V} (w : Sym2 V → ℤ) :
    (∑ J : EvenGraphs G, weight w J.val) =
      ∑ e ∈ (edges G), ∑ J : EvenGraphs G, if e ∈ (edges J.val) then w e else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← Finset.sum_filter]
  have eq : (edges G).filter (· ∈ (edges J.val)) = (edges J.val) := by
    ext e
    simp only [mem_filter]
    exact ⟨And.right, fun he => ⟨edges_subset J.property.1 he,he⟩⟩
  rw [weight,eq]

private theorem average {G : SimpleGraph V} (w : Sym2 V → ℤ)
    (noBridge : ∀ e, e ∈ (edges G) → ¬ G.IsBridge e) :
    (∑ J : EvenGraphs G, weight w J.val) + (∑ J : EvenGraphs G, weight w J.val) =
      (Fintype.card (EvenGraphs G) : ℤ) * weight w G := by
  rw [sum_weight_as_indicators, ← Finset.sum_add_distrib, weight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨C,hC⟩ := covered_of_bridgeless noBridge e he
  exact edge_average w e C hC

private theorem bounded_of_bounded_cycles {G : SimpleGraph V} (w : Sym2 V → ℤ) (limit : ℤ) (limit_nonpos : limit ≤ 0)
    (subcubic : ∀ v, G.degree v ≤ 3)
    (negative : ∀ H : SimpleGraph V, H ≤ G → ∀ (v : V) (p : H.Walk v v),
      p.IsCycle → weight w p.toSubgraph.spanningCoe ≤ limit) :
    ∀ H : SimpleGraph V, H ≤ G → (∀ v, Even (H.degree v)) →
      weight w H ≤ 0 ∧ ((edges H).Nonempty → weight w H ≤ limit) := by
  suffices h : ∀ n H, edgeCount H = n → H ≤ G →
      (∀ v, Even (H.degree v)) → weight w H ≤ 0 ∧ ((edges H).Nonempty → weight w H ≤ limit) from
    fun H hH even => h _ H rfl hH even
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hn hH even
    by_cases ne : (edges H).Nonempty
    · obtain ⟨e,he⟩ := ne
      induction e using Sym2.ind with
      | h a b =>
        have adj : H.Adj a b := mem_edges.mp he
        have cyclic := cycles_of_degree hH subcubic even
        obtain ⟨v,p,hp,mem⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp
          ⟨adj,cyclic.reachable_deleteEdges adj⟩
        let C := p.toSubgraph.spanningCoe
        have hCH : C ≤ H := p.toSubgraph.spanningCoe_le
        have hC : s(a,b) ∈ (edges C) := by
          change s(a,b) ∈ (edges p.toSubgraph.spanningCoe)
          rw [mem_edges, Subgraph.edgeSet_spanningCoe, p.mem_edges_toSubgraph]
          exact mem
        have hsubset : (edges C) ⊆ (edges H) := edges_subset hCH
        let R := H \ C
        have redges : (edges R) = (edges H) \ (edges C) := by
          ext x
          simp [R]
        have smaller : edgeCount R < n := by
          unfold edgeCount at hn ⊢
          rw [redges, Finset.card_sdiff_of_subset hsubset, hn]
          have hpos := card_pos.mpr ⟨_,hC⟩
          have hle := card_le_card hsubset
          omega
        have remEven : ∀ v, Even (R.degree v) := by
          change ∀ v, Even ((H \ C).degree v)
          have eq : H ∆ C = H \ C := by simp [symmDiff_def, sdiff_eq_bot_iff.mpr hCH]
          rw [← eq]
          exact even_symmDiff even (degree_of_cycles hp.isCycles_spanningCoe_toSubgraph)
        have rem := (ih (edgeCount R) smaller R rfl (sdiff_le.trans hH) remEven).1
        have neg := negative H hH v p hp
        change weight w C ≤ limit at neg
        have add : weight w R + weight w C = weight w H := by
          simpa only [weight,redges] using
            (Finset.sum_sdiff (f := w) hsubset)
        omega
    · have empty : (edges H) = ∅ := not_nonempty_iff_eq_empty.mp ne
      simp [weight,empty]

/-- A finite bridgeless subcubic graph with at least one edge and a nonnegative
total integer edge weight has a simple cycle of nonnegative weight. The walk is
returned in a spanning subgraph of the input. -/
theorem exists_nonnegative_cycle {G : SimpleGraph V} (w : Sym2 V → ℤ)
    (someEdge : (edges G).Nonempty) (subcubic : ∀ v, G.degree v ≤ 3)
    (noBridge : ∀ e, e ∈ (edges G) → ¬ G.IsBridge e)
    (nonnegative : 0 ≤ weight w G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∃ (v : V) (p : H.Walk v v),
      p.IsCycle ∧ 0 ≤ weight w p.toSubgraph.spanningCoe := by
  by_contra! negative
  have nonpos (J : EvenGraphs G) := bounded_of_bounded_cycles w (-1) (by decide) subcubic
    (fun H hH v p hp => by have := negative H hH v p hp; omega)
    J.val J.property.1 J.property.2
  obtain ⟨e,he⟩ := someEdge
  obtain ⟨J,hJ⟩ := covered_of_bridgeless noBridge e he
  have ne : (edges J.val).Nonempty := ⟨e,hJ⟩
  have sumNeg : (∑ J : EvenGraphs G, weight w J.val) < 0 := by
    calc
      (∑ J : EvenGraphs G, weight w J.val) < ∑ _ : EvenGraphs G, (0 : ℤ) :=
        Finset.sum_lt_sum (fun K _ => (nonpos K).1) ⟨J,mem_univ _,by have := (nonpos J).2 ne; omega⟩
      _ = 0 := by simp
  have avg := average w noBridge
  have mulNonNeg : 0 ≤ (Fintype.card (EvenGraphs G) : ℤ) * weight w G :=
    mul_nonneg (Int.natCast_nonneg _) nonnegative
  omega


/-- A sharp counting test for a cycle heavier than a prescribed nonpositive limit.
Every nonempty even subgraph is a union of one or more cycles. -/
theorem heavier_cycle_of_average {G : SimpleGraph V} (w : Sym2 V → ℤ) (limit : ℤ)
    (hle : limit ≤ 0) (subcubic : ∀ v, G.degree v ≤ 3)
    (noBridge : ∀ e, e ∈ edges G → ¬ G.IsBridge e)
    (dense : 2 * ((evenCount G : ℤ) - 1) * limit <
      (evenCount G : ℤ) * weight w G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∃ (v : V) (p : H.Walk v v),
      p.IsCycle ∧ limit < weight w p.toSubgraph.spanningCoe := by
  classical
  unfold evenCount at dense
  by_contra! negative
  let E : EvenGraphs G := ⟨⊥,bot_le,fun _ => by simp⟩
  have he : weight w E.val = 0 := by
    have empty : edges E.val = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := mem_edges.mp he
      change e ∈ (⊥ : SimpleGraph V).edgeSet at h
      simp at h
    simp only [weight,empty,Finset.sum_empty]
  have hn : 0 < Fintype.card (EvenGraphs G) := Fintype.card_pos_iff.mpr ⟨E⟩
  have bound : (∑ J : EvenGraphs G, weight w J.val) ≤
      ((Fintype.card (EvenGraphs G) : ℤ)-1)*limit := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ E),he,add_zero]
    calc
      _ ≤ ∑ _J ∈ Finset.univ.erase E, limit := by
        apply Finset.sum_le_sum
        intro J hJ
        apply (bounded_of_bounded_cycles w limit hle subcubic negative J.val J.property.1 J.property.2).2
        apply SimpleGraph.edgeFinset_nonempty.mpr
        intro h
        exact (Finset.mem_erase.mp hJ).1 (Subtype.ext (by exact h))
      _ = _ := by simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ Fintype.card (EvenGraphs G))]
  have hav := average w noBridge
  linarith

/-- Adding a nonbridge edge at least doubles the number of even edge subsets. -/
private theorem double_of_chord {G T : SimpleGraph V} (hT : T ≤ G) (conn : T.Connected)
    {a b : V} (ha : G.Adj a b) (ht : ¬ T.Adj a b) :
    let D := G.deleteEdges {s(a,b)}
    2 * Fintype.card (EvenGraphs D) ≤ Fintype.card (EvenGraphs G) := by
  classical
  let D := G.deleteEdges {s(a,b)}
  have hTD : T ≤ D := by
    intro x y hxy
    refine ⟨hT hxy,?_⟩
    intro eq
    have eq' : s(x,y) = s(a,b) := eq.1
    exact ht (show s(a,b) ∈ T.edgeSet from eq' ▸ (show s(x,y) ∈ T.edgeSet from hxy))
  have connD : D.Connected := conn.mono hTD
  obtain ⟨v,p,hp,he⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨ha,connD a b⟩
  let C : EvenGraphs G := ⟨p.toSubgraph.spanningCoe,p.toSubgraph.spanningCoe_le,
    degree_of_cycles hp.isCycles_spanningCoe_toSubgraph⟩
  have hit : s(a,b) ∈ edges C.val := by
    change s(a,b) ∈ edges p.toSubgraph.spanningCoe
    rw [mem_edges,Subgraph.edgeSet_spanningCoe,p.mem_edges_toSubgraph]
    exact he
  let incl (J : EvenGraphs D) : EvenGraphs G :=
    ⟨J.val,J.property.1.trans (G.deleteEdges_le _),J.property.2⟩
  have inj : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun X : EvenGraphs G => X.val) h)
  have miss (J : EvenGraphs D) : s(a,b) ∉ edges (incl J).val := by
    intro hm
    have hd := edges_subset J.property.1 hm
    have h' : s(a,b) ∈ (G.deleteEdges {s(a,b)}).edgeSet := mem_edges.mp hd
    simp at h'
  let f : Bool × EvenGraphs D → EvenGraphs G := fun x =>
    if x.1 then toggle C (incl x.2) else incl x.2
  have injective : Function.Injective f := by
    rintro ⟨i,J⟩ ⟨j,K⟩ eq
    cases i <;> cases j <;> simp only [f,Bool.false_eq_true,if_false,if_true] at eq
    · exact Prod.ext rfl (inj eq)
    · exact False.elim (miss J (eq ▸ ((toggle_mem C (incl K) hit).mpr (miss K))))
    · exact False.elim (miss K (eq ▸ ((toggle_mem C (incl J) hit).mpr (miss J))))
    · exact Prod.ext rfl (inj ((toggle C).injective eq))
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective f injective

/-- A connected spanning subgraph leaves one independent binary choice for each
edge outside it. In particular a spanning tree yields the cycle rank bound. -/
theorem even_count_lower {T : SimpleGraph V} (conn : T.Connected) :
    ∀ G : SimpleGraph V, T ≤ G →
      2^((edges G).card-(edges T).card) ≤ Fintype.card (EvenGraphs G) := by
  classical
  suffices bound : ∀ n (G : SimpleGraph V), (edges G).card-(edges T).card=n → T ≤ G →
      2^n ≤ Fintype.card (EvenGraphs G) from fun G le => bound _ G rfl le
  intro n
  induction n with
  | zero =>
    intro G _ _
    exact Fintype.card_pos_iff.mpr ⟨⟨⊥,bot_le,fun _ => by simp⟩⟩
  | succ n ih =>
    intro G count ht
    have strict : ¬ edges G ⊆ edges T := fun h => by have := Finset.card_le_card h; omega
    obtain ⟨e,he,ne⟩ := Finset.not_subset.mp strict
    induction e using Sym2.ind with
    | h a b =>
      let D := G.deleteEdges {s(a,b)}
      have htd : T ≤ D := by
        intro x y hxy
        refine ⟨ht hxy,?_⟩
        intro eq
        have eq' : s(x,y) = s(a,b) := eq.1
        exact ne (mem_edges.mpr (eq' ▸ (show s(x,y) ∈ T.edgeSet from hxy)))
      have ed : edges D = (edges G).erase s(a,b) := by
        ext e
        change e ∈ edges (G.deleteEdges {s(a,b)}) ↔ _
        simp only [mem_edges,edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_singleton_iff,Finset.mem_erase]
        tauto
      have dc : (edges D).card-(edges T).card=n := by
        rw [ed,Finset.card_erase_of_mem he]
        omega
      have small := ih D dc htd
      have twice := double_of_chord ht conn (mem_edges.mp he) (fun h => ne (mem_edges.mpr h))
      rw [pow_succ]; dsimp only at twice; change 2*Fintype.card (EvenGraphs D) ≤ _ at twice
      omega

/-- Every finite connected simple cubic graph has at least eight even edge subsets. -/
theorem eight_even_of_cubic {G : SimpleGraph V} (conn : G.Connected) (cubic : ∀ v, G.degree v=3) :
    8 ≤ evenCount G := by
  obtain ⟨T,ht,tree⟩ := conn.exists_isTree_le
  have count : (edges T).card+1=Fintype.card V := tree.card_edgeFinset
  have hand : Fintype.card V * 3 = 2*(edges G).card := by
    have sum := G.sum_degrees_eq_twice_card_edges
    rw [show G.edgeFinset = edges G by ext e; exact mem_edgeFinset.trans mem_edges.symm] at sum
    simpa only [cubic,Finset.sum_const,Finset.card_univ,smul_eq_mul] using sum
  obtain ⟨v⟩ := conn.nonempty
  have more := G.degree_lt_card_verts v
  rw [cubic] at more
  have exp : 3 ≤ (edges G).card-(edges T).card := by omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) exp).trans (even_count_lower tree.connected G ht)


end
end Erdos64BridgelessWeights

/- Combining cubic-base cycle weights with actual graph gluing. -/
namespace Erdos64WeightedGluing

open SimpleGraph Finset Erdos64GluingWindows Erdos64BridgelessWeights
open scoped Classical
noncomputable section

variable {I V : Type*} [Fintype I] [DecidableEq I]

/-- Disjoint, linked transit windows along one cyclic list of cells. -/
structure CycleWindows (G : SimpleGraph V) where
  windows : I → Window G
  cells : List I
  distinct : cells.Nodup
  nonempty : cells ≠ []
  disjoint : ∀ {i j}, i ≠ j → Disjoint (windows i).inside (windows j).inside
  next : cells.IsChain (fun i j => G.Adj (windows i).exit (windows j).entry)
  closing : G.Adj (windows (cells.getLast nonempty)).exit (windows (cells.head nonempty)).entry

def CycleWindows.lower {G : SimpleGraph V} (placement : CycleWindows (I := I) G) : ℕ :=
  ∑ i ∈ placement.cells.toFinset, (placement.windows i).lo

def CycleWindows.upper {G : SimpleGraph V} (placement : CycleWindows (I := I) G) : ℕ :=
  ∑ i ∈ placement.cells.toFinset, (placement.windows i).hi

/-- The total slack, adjusted for the empty even subgraph. -/
def Enough (B : SimpleGraph I) (s : ℤ) : Prop :=
  0 ≤ s ∨ -12 * ((evenCount B : ℤ)-1) < (evenCount B : ℤ)*s

/-- If cycle weights are twice the corresponding upper sums minus four times
the lower sums, a nonnegative total weight on the base forces a dyadic cycle
in the expanded graph. The weighing convention comes from assigning weight
`(sum of port-pair slacks) - 2*(slack of the omitted pair)` to each half-edge. -/
theorem exists_dyadic_of_weights_refined {B : SimpleGraph I} {G : SimpleGraph V} (w : Sym2 I → ℤ)
    (someEdge : (edges B).Nonempty) (subcubic : ∀ i, B.degree i ≤ 3)
    (noBridge : ∀ e, e ∈ edges B → ¬ B.IsBridge e)
    (density : Enough B (weight w B))
    (placed : ∀ H : SimpleGraph I, H ≤ B → ∀ (i : I) (p : H.Walk i i), p.IsCycle →
      ∃ placement : CycleWindows (I := I) G,
        3 ≤ placement.lower ∧
        weight w p.toSubgraph.spanningCoe = 2*((placement.upper : ℤ)-2*(placement.lower : ℤ))) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
  have heavy : ∃ H : SimpleGraph I, H ≤ B ∧ ∃ (i : I) (p : H.Walk i i),
      p.IsCycle ∧ -6 < weight w p.toSubgraph.spanningCoe := by
    rcases density with h | h
    · obtain ⟨H,hH,i,p,hp,hw⟩ := exists_nonnegative_cycle w someEdge subcubic noBridge h
      exact ⟨H,hH,i,p,hp,by omega⟩
    · apply heavier_cycle_of_average w (-6) (by decide) subcubic noBridge
      rwa [show 2 * ((evenCount B : ℤ) - 1) * (-6) = -12 * ((evenCount B : ℤ)-1) by ring]
  obtain ⟨H,hH,i,p,hp,hw⟩ := heavy
  obtain ⟨placement,large,eq⟩ := placed H hH i p hp
  have dense : 2*placement.lower-2 ≤ placement.upper := by omega
  exact lift_dyadic placement.windows placement.cells placement.distinct placement.nonempty
    (fun h => placement.disjoint h) placement.next placement.closing large dense

theorem exists_dyadic_of_weights {B : SimpleGraph I} {G : SimpleGraph V} (w : Sym2 I → ℤ)
    (someEdge : (edges B).Nonempty) (subcubic : ∀ i, B.degree i ≤ 3)
    (noBridge : ∀ e, e ∈ edges B → ¬ B.IsBridge e)
    (nonnegative : 0 ≤ weight w B)
    (placed : ∀ H : SimpleGraph I, H ≤ B → ∀ (i : I) (p : H.Walk i i), p.IsCycle →
      ∃ placement : CycleWindows (I := I) G,
        3 ≤ placement.lower ∧
        weight w p.toSubgraph.spanningCoe = 2*((placement.upper : ℤ)-2*(placement.lower : ℤ))) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G :=
  exists_dyadic_of_weights_refined w someEdge subcubic noBridge (Or.inl nonnegative) placed

/-- The small-library density threshold, stated through its edge and
cycle balance identities. The local weights are independent of the
orientation of the ports. -/
theorem exists_dyadic_of_small_cells {B : SimpleGraph I} {G : SimpleGraph V}
    (kind : I → Fin 5) (w : Sym2 I → ℤ)
    (someEdge : (edges B).Nonempty) (subcubic : ∀ i, B.degree i ≤ 3)
    (noBridge : ∀ e, e ∈ edges B → ¬ B.IsBridge e)
    (balance : weight w B = ∑ i, Erdos64SmallCells.kindSlack (kind i))
    (density : 0 ≤ ∑ i, Erdos64SmallCells.kindSlack (kind i))
    (placed : ∀ H : SimpleGraph I, H ≤ B → ∀ (i : I) (p : H.Walk i i), p.IsCycle →
      ∃ placement : CycleWindows (I := I) G,
        3 ≤ placement.lower ∧
        weight w p.toSubgraph.spanningCoe = 2*((placement.upper : ℤ)-2*(placement.lower : ℤ))) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G :=
  exists_dyadic_of_weights w someEdge subcubic noBridge (balance ▸ density) placed

open Erdos64SmallCells

/-- An indexing of the three neighbors identifies a pair of used ports by
the unique index of the unused neighbor. -/
abbrev PortIndex (B : SimpleGraph I) := ∀ i, B.neighborSet i ≃ Fin 3

private def halfWeight {B : SimpleGraph I} (ports : PortIndex B)
    (kind : I → Fin 5) (special : I → Fin 3) (i j : I) : ℤ :=
  if h : B.Adj i j then
    kindSlack (kind i) - 2 * slack (kindProfiles (kind i) (special i) (ports i ⟨j,h⟩))
  else 0

omit [DecidableEq I] in
private theorem total_balance {B : SimpleGraph I} (ports : PortIndex B)
    (kind : I → Fin 5) (special : I → Fin 3) :
    weight (edgeWeight (halfWeight ports kind special)) B = ∑ i, kindSlack (kind i) := by
  rw [weight_eq_sum_neighbors]
  apply Finset.sum_congr rfl
  intro i _
  let f (j : Fin 3) := kindSlack (kind i) - 2 * slack (kindProfiles (kind i) (special i) j)
  have eq := Fintype.sum_equiv (ports i) (fun j => halfWeight ports kind special i j.val) f
    (fun j => by
      have hj : B.Adj i j.val := j.property
      simp [halfWeight,f,hj])
  rw [eq]
  simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum,sum_slack]
  simp
  ring

private theorem omitted_card (a : Fin 3) : Fintype.card {i : Fin 3 // i ≠ a} = 2 := by
  rw [Fintype.card_subtype_compl (· = a)]
  simp

private theorem sum_off_three (f : Fin 3 → ℤ) (a : Fin 3) :
    (∑ j : {j : Fin 3 // j ≠ a}, f j.val) =
      (∑ j, f j) - f a := by
  have h := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin 3))) f
    (p := (· ≠ a))
  rw [Finset.subtype_univ,Finset.filter_ne'] at h
  rw [h]
  have h' := Finset.sum_erase_add (Finset.univ : Finset (Fin 3)) f (Finset.mem_univ a)
  omega

omit [DecidableEq I] in
private theorem contribution_of_pair {B C : SimpleGraph I} (hCB : C ≤ B)
    (ports : PortIndex B) (kind : I → Fin 5) (special : I → Fin 3) (i : I) (a : Fin 3)
    (two : Fintype.card (C.neighborSet i) = 2)
    (omitted : ∀ j : C.neighborSet i, ports i ⟨j.val,hCB j.property⟩ ≠ a) :
    (∑ j : C.neighborSet i, halfWeight ports kind special i j.val) =
      2 * slack (kindProfiles (kind i) (special i) a) := by
  let funIndex (j : C.neighborSet i) : {q : Fin 3 // q ≠ a} :=
    ⟨ports i ⟨j.val,hCB j.property⟩,omitted j⟩
  have inj : Function.Injective funIndex := by
    intro u v eq
    exact Subtype.ext (congrArg (fun j : B.neighborSet i => j.val)
      ((ports i).injective (congrArg Subtype.val eq)))
  let label := Equiv.ofBijective funIndex
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj,two.trans (omitted_card a).symm⟩)
  let f (q : Fin 3) := kindSlack (kind i) - 2 * slack (kindProfiles (kind i) (special i) q)
  have eq := Fintype.sum_equiv label (fun j => halfWeight ports kind special i j.val)
    (fun q => f q.val) (fun j => by simp [label,funIndex,f,halfWeight,hCB j.property])
  rw [eq,sum_off_three]
  simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum,sum_slack]
  simp
  ring

/-- To use an actual base cycle, supply the list of visited cells with their
linked windows and indicate which port index it omits at each visited cell.
The global and cycle weight identities follow from these local conditions. -/
theorem exists_dyadic_of_port_windows_refined {B : SimpleGraph I} {G : SimpleGraph V}
    (ports : PortIndex B) (kind : I → Fin 5) (special : I → Fin 3)
    (someEdge : (edges B).Nonempty) (noBridge : ∀ e, e ∈ edges B → ¬ B.IsBridge e)
    (density : Enough B (∑ i, kindSlack (kind i)))
    (placed : ∀ H : SimpleGraph I, ∀ hH : H ≤ B,
      ∀ (i : I) (p : H.Walk i i), p.IsCycle →
      ∃ (place : CycleWindows (I := I) G) (unusedPort : I → Fin 3),
        3 ≤ place.lower ∧
        (∀ v, v ∈ place.cells ↔ (p.toSubgraph.spanningCoe.neighborSet v).Nonempty) ∧
        (∀ v ∈ place.cells, ∀ j : p.toSubgraph.spanningCoe.neighborSet v,
          ports v ⟨j.val,hH (p.toSubgraph.spanningCoe_le j.property)⟩ ≠ unusedPort v) ∧
        (∀ v ∈ place.cells, (place.windows v).lo = low (kindProfiles (kind v) (special v) (unusedPort v)) ∧
          (place.windows v).hi = high (kindProfiles (kind v) (special v) (unusedPort v)))) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
  classical
  let w := edgeWeight (halfWeight ports kind special)
  have cubic (i : I) : B.degree i ≤ 3 := by
    rw [← card_neighborSet_eq_degree, Fintype.card_congr (ports i)]
    decide
  apply exists_dyadic_of_weights_refined w someEdge cubic noBridge
    ((total_balance ports kind special) ▸ density)
  intro H hH i p hp
  obtain ⟨place,unusedPort,large,visited,missing,profile⟩ := placed H hH i p hp
  let C := p.toSubgraph.spanningCoe
  have hCB : C ≤ B := p.toSubgraph.spanningCoe_le.trans hH
  let g (v : I) := 2 * ((place.windows v).hi - 2 * ((place.windows v).lo : ℤ))
  refine ⟨place,large,?_⟩
  change weight w C = _
  have byLocal : weight w C = ∑ v ∈ place.cells.toFinset, g v := by
    unfold w
    rw [weight_eq_sum_neighbors]
    have eq : place.cells.toFinset = univ.filter (· ∈ place.cells) := by ext v; simp
    rw [eq,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases he : v ∈ place.cells
    · rw [if_pos he]
      have degreeTwo := hp.isCycles_spanningCoe_toSubgraph ((visited v).mp he)
      have two : Fintype.card (C.neighborSet v) = 2 := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact degreeTwo
      rw [contribution_of_pair hCB ports kind special v (unusedPort v) two (missing v he)]
      simp [g,slack,(profile v he).1,(profile v he).2]
    · rw [if_neg he]
      exact Fintype.sum_eq_zero _ fun j => (he ((visited v).mpr ⟨j.val,j.property⟩)).elim
  rw [byLocal]
  simp only [g,CycleWindows.lower,CycleWindows.upper,Nat.cast_sum,← Finset.mul_sum,Finset.sum_sub_distrib]


theorem exists_dyadic_of_port_windows {B : SimpleGraph I} {G : SimpleGraph V}
    (ports : PortIndex B) (kind : I → Fin 5) (special : I → Fin 3)
    (someEdge : (edges B).Nonempty) (noBridge : ∀ e, e ∈ edges B → ¬ B.IsBridge e)
    (density : 0 ≤ ∑ i, kindSlack (kind i))
    (placed : ∀ H : SimpleGraph I, ∀ hH : H ≤ B,
      ∀ (i : I) (p : H.Walk i i), p.IsCycle →
      ∃ (place : CycleWindows (I := I) G) (unusedPort : I → Fin 3),
        3 ≤ place.lower ∧
        (∀ v, v ∈ place.cells ↔ (p.toSubgraph.spanningCoe.neighborSet v).Nonempty) ∧
        (∀ v ∈ place.cells, ∀ j : p.toSubgraph.spanningCoe.neighborSet v,
          ports v ⟨j.val,hH (p.toSubgraph.spanningCoe_le j.property)⟩ ≠ unusedPort v) ∧
        (∀ v ∈ place.cells, (place.windows v).lo = low (kindProfiles (kind v) (special v) (unusedPort v)) ∧
          (place.windows v).hi = high (kindProfiles (kind v) (special v) (unusedPort v)))) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G :=
  exists_dyadic_of_port_windows_refined ports kind special someEdge noBridge (Or.inl density) placed


end
end Erdos64WeightedGluing

/- Explicit finite graph representatives and checked paths for all of their port pairs. -/
namespace Erdos64CellTemplates
open SimpleGraph Erdos64SmallCells Erdos64GluingWindows
abbrev Kind := Fin 5
abbrev size : Kind → ℕ := ![1,3,7,7,15]
instance (k : Kind) : NeZero (size k) := ⟨by fin_cases k <;> decide⟩
abbrev Node (k : Kind) := Fin (size k)
def edgeLists : Array (List (ℕ × ℕ)) := #[[],[(0,1),(0,2),(1,2)],[(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)],[(0,1),(0,2),(1,2),(1,3),(2,4),(3,6),(4,5),(4,6),(5,6)],[(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(4,7),(5,8),(6,7),(7,10),(8,11),(8,12),(9,11),(9,13),(10,13),(10,14),(11,12),(12,14),(13,14)]]
def graph (k : Kind) : SimpleGraph (Node k) := SimpleGraph.fromRel
  (fun a b => (a.val,b.val) ∈ edgeLists[k.val]!)
instance (k : Kind) : DecidableRel (graph k).Adj := by unfold graph; infer_instance
def portList : Array (Array ℕ) := #[#[0,0,0],#[0,1,2],#[3,4,5],#[0,3,5],#[3,5,9]]
def port (k : Kind) (a : Fin 3) : Node k := Fin.ofNat _ ((portList[k.val]!)[a.val]!)
def unused (a b : Fin 3) : Fin 3 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
def profile (k : Kind) (a b : Fin 3) := kindProfiles k 1 (unused a b)
private def routes : Array (Array (Array (Array (List ℕ)))) := #[#[#[#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]],#[#[[],[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]],#[#[[],[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]],#[#[#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[0,1],[0,2,1],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[0,2],[0,1,2],[],[],[],[],[],[],[],[],[],[],[],[]]],#[#[[],[],[1,0],[1,2,0],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[1,2],[1,0,2],[],[],[],[],[],[],[],[],[],[],[],[]]],#[#[[],[],[2,0],[2,1,0],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[2,1],[2,0,1],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]],#[#[#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[],[3,6,4],[3,0,1,4],[3,0,2,1,4],[3,0,2,5,6,4],[3,0,1,2,5,6,4],[],[],[],[],[],[],[],[]],#[[],[],[],[3,6,5],[3,0,2,5],[3,0,1,2,5],[3,0,1,4,6,5],[3,0,2,1,4,6,5],[],[],[],[],[],[],[],[]]],#[#[[],[],[],[4,6,3],[4,1,0,3],[4,1,2,0,3],[4,1,2,5,6,3],[4,1,0,2,5,6,3],[],[],[],[],[],[],[],[]],#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[],[4,6,5],[4,1,2,5],[4,1,0,2,5],[4,1,0,3,6,5],[4,1,2,0,3,6,5],[],[],[],[],[],[],[],[]]],#[#[[],[],[],[5,6,3],[5,2,0,3],[5,2,1,0,3],[5,2,1,4,6,3],[5,2,0,1,4,6,3],[],[],[],[],[],[],[],[]],#[[],[],[],[5,6,4],[5,2,1,4],[5,2,0,1,4],[5,2,0,3,6,4],[5,2,1,0,3,6,4],[],[],[],[],[],[],[],[]],#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]],#[#[#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[],[0,1,3],[0,2,1,3],[0,2,4,6,3],[0,1,2,4,6,3],[0,1,2,4,5,6,3],[],[],[],[],[],[],[],[]],#[[],[],[],[],[0,2,4,5],[0,1,2,4,5],[0,1,2,4,6,5],[0,2,1,3,6,4,5],[],[],[],[],[],[],[],[]]],#[#[[],[],[],[3,1,0],[3,1,2,0],[3,6,4,2,0],[3,6,4,2,1,0],[3,6,5,4,2,1,0],[],[],[],[],[],[],[],[]],#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[],[3,6,5],[3,6,4,5],[3,1,2,4,5],[3,1,0,2,4,5],[3,1,0,2,4,6,5],[],[],[],[],[],[],[],[]]],#[#[[],[],[],[],[5,4,2,0],[5,4,2,1,0],[5,4,6,3,1,0],[5,4,6,3,1,2,0],[],[],[],[],[],[],[],[]],#[[],[],[],[5,6,3],[5,4,6,3],[5,4,2,1,3],[5,4,2,0,1,3],[5,6,4,2,0,1,3],[],[],[],[],[],[],[],[]],#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]],#[#[#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[],[],[3,0,2,5],[3,0,1,2,5],[3,6,4,1,2,5],[3,6,4,1,0,2,5],[3,6,7,4,1,0,2,5],[3,6,4,7,10,14,12,8,5],[3,0,1,4,7,10,14,12,8,5],[3,0,1,4,6,7,10,14,12,8,5],[3,0,1,4,6,7,10,13,9,11,8,5],[3,0,1,4,6,7,10,13,9,11,12,8,5],[3,0,1,4,6,7,10,14,13,9,11,12,8,5],[3,0,2,1,4,6,7,10,14,13,9,11,12,8,5]],#[[],[],[],[],[],[],[3,6,7,10,13,9],[3,0,2,5,8,11,9],[3,0,1,2,5,8,11,9],[3,0,1,2,5,8,12,11,9],[3,0,1,2,5,8,12,14,13,9],[3,0,1,2,5,8,11,12,14,13,9],[3,0,1,2,5,8,11,12,14,10,13,9],[3,0,1,4,6,7,10,13,14,12,8,11,9],[3,0,2,1,4,6,7,10,13,14,12,8,11,9],[3,6,7,4,1,0,2,5,8,11,12,14,10,13,9]]],#[#[[],[],[],[],[5,2,0,3],[5,2,1,0,3],[5,2,1,4,6,3],[5,2,0,1,4,6,3],[5,2,0,1,4,7,6,3],[5,8,11,9,13,10,7,6,3],[5,8,11,9,13,10,7,4,6,3],[5,8,11,9,13,10,7,4,1,0,3],[5,8,11,9,13,10,7,4,1,2,0,3],[5,8,11,9,13,10,7,6,4,1,2,0,3],[5,8,11,9,13,14,10,7,6,4,1,2,0,3],[5,8,12,11,9,13,14,10,7,6,4,1,2,0,3]],#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],#[[],[],[],[],[5,8,11,9],[5,8,12,11,9],[5,8,12,14,13,9],[5,8,11,12,14,13,9],[5,2,1,4,7,10,13,9],[5,2,0,1,4,7,10,13,9],[5,2,0,1,4,6,7,10,13,9],[5,2,0,1,4,6,7,10,14,13,9],[5,2,0,1,4,6,7,10,14,12,11,9],[5,2,0,1,4,6,7,10,13,14,12,11,9],[5,2,0,1,4,6,7,10,13,14,12,8,11,9],[5,2,1,0,3,6,4,7,10,13,14,12,8,11,9]]],#[#[[],[],[],[],[],[],[9,13,10,7,6,3],[9,11,8,5,2,0,3],[9,11,8,5,2,1,0,3],[9,11,8,5,2,1,4,6,3],[9,11,8,5,2,0,1,4,6,3],[9,11,8,5,2,0,1,4,7,6,3],[9,11,8,12,14,10,7,4,1,2,0,3],[9,11,8,12,14,10,7,6,4,1,2,0,3],[9,11,8,12,14,13,10,7,6,4,1,2,0,3],[9,13,10,14,12,11,8,5,2,0,1,4,7,6,3]],#[[],[],[],[],[9,11,8,5],[9,11,12,8,5],[9,13,14,12,8,5],[9,13,10,14,12,8,5],[9,13,10,7,4,1,2,5],[9,13,10,7,4,1,0,2,5],[9,11,12,14,10,7,4,1,2,5],[9,11,8,12,14,10,7,4,1,2,5],[9,11,8,12,14,10,7,4,1,0,2,5],[9,11,8,12,14,10,7,4,6,3,0,2,5],[9,11,8,12,14,10,7,4,6,3,0,1,2,5],[9,11,8,12,14,13,10,7,4,6,3,0,1,2,5]],#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]]]
private def route (k : Kind) (a b : Fin 3) (m : ℕ) : List (Node k) :=
  (((routes[k.val]!)[a.val]!)[b.val]!)[m]!.map (Fin.ofNat _)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem routeChecked : ∀ (k : Kind) (a b : Fin 3) (t : Fin 16),
    a ≠ b → low (profile k a b) ≤ t.val → t.val ≤ high (profile k a b) →
    let l := route k a b t.val
    l.head? = some (port k a) ∧ l.getLast? = some (port k b) ∧
      l.Nodup ∧ l.IsChain (graph k).Adj ∧ l.length = t.val := by decide +kernel

theorem port_path (k : Kind) (a b : Fin 3) (hab : a ≠ b) (t : ℕ)
    (lower : low (profile k a b) ≤ t) (upper : t ≤ high (profile k a b)) :
    ∃ p : (graph k).Walk (port k a) (port k b), p.IsPath ∧ p.length+1=t := by
  have bound : ∀ j : Profile, high j < 16 := by decide
  have good := routeChecked k a b ⟨t, upper.trans_lt (bound _)⟩ hab lower upper
  let l := route k a b t
  change l.head? = _ ∧ l.getLast? = _ ∧ l.Nodup ∧ l.IsChain _ ∧ l.length = t at good
  obtain ⟨ha,hb,nd,chain,count⟩ := good
  have hne : l ≠ [] := by intro e; simp [e] at ha
  rw [List.head?_eq_some_head hne,Option.some.injEq] at ha
  rw [List.getLast?_eq_some_getLast hne,Option.some.injEq] at hb
  rw [← ha, ← hb]
  refine ⟨Walk.ofSupport l hne chain, Walk.IsPath.mk' (by simpa using nd), ?_⟩
  rw [Walk.length_ofSupport, count]
  have := List.length_pos_iff.mpr hne
  omega
end Erdos64CellTemplates

namespace Erdos64ConcreteExpansion
open SimpleGraph Erdos64GluingWindows Erdos64SmallCells Erdos64WeightedGluing Erdos64CellTemplates
open scoped Classical
noncomputable section

variable {I V : Type*} [Fintype I] [DecidableEq I]

/-- A graph containing disjoint embedded copies of the five explicit cells.
Each base edge connects the corresponding indexed ports. -/
structure Expansion (B : SimpleGraph I) (G : SimpleGraph V) where
  kind : I → Kind
  ports : PortIndex B
  cell : ∀ i, graph (kind i) →g G
  inj : ∀ i, Function.Injective (cell i)
  disjoint : ∀ {i j}, i ≠ j → Disjoint (Set.range (cell i)) (Set.range (cell j))
  link : ∀ (i j : I) (h : B.Adj i j), G.Adj
    (cell i (port (kind i) (ports i ⟨j,h⟩))) (cell j (port (kind j) (ports j ⟨i,h.symm⟩)))

def Expansion.window {B : SimpleGraph I} {G : SimpleGraph V} (e : Expansion B G)
    (i : I) (a b : Fin 3) (h : a ≠ b) : Window G where
  entry := e.cell i (port (e.kind i) a)
  exit := e.cell i (port (e.kind i) b)
  inside := Set.range (e.cell i)
  lo := low (profile (e.kind i) a b)
  hi := high (profile (e.kind i) a b)
  ordered := (show ∀ j : Profile, low j ≤ high j by decide) _
  walks t ha hb := by
    obtain ⟨p,pp,len⟩ := port_path (e.kind i) a b h t ha hb
    refine ⟨p.map (e.cell i), (Walk.isPath_map_iff_of_injective (e.inj i)).mpr pp,
      by simpa only [Walk.length_map] using len, ?_⟩
    intro v hv
    rw [Walk.support_map,List.mem_map] at hv
    obtain ⟨j,_,rfl⟩ := hv
    exact ⟨j,rfl⟩

def next {m : ℕ} (j : Fin m) : Fin m :=
  if h : j.val + 1 < m then ⟨j.val+1,h⟩ else ⟨0,by omega⟩
def prev {m : ℕ} (j : Fin m) : Fin m :=
  if h : j.val=0 then ⟨m-1,by omega⟩ else ⟨j.val-1,by omega⟩

theorem next_val {m : ℕ} (j : Fin m) : (next j).val = if j.val+1 < m then j.val+1 else 0 := by
  unfold next; split <;> simp_all
theorem prev_val {m : ℕ} (j : Fin m) : (prev j).val = if j.val = 0 then m-1 else j.val-1 := by
  unfold prev; split <;> simp_all
@[simp] theorem prev_next {m : ℕ} (j : Fin m) : prev (next j) = j := by
  apply Fin.ext
  by_cases h : j.val+1 < m
  · have hz : (next j).val ≠ 0 := by rw [next_val,if_pos h]; omega
    rw [prev_val,if_neg hz,next_val,if_pos h]; omega
  · have hz : (next j).val = 0 := by rw [next_val,if_neg h]
    rw [prev_val,if_pos hz]
    have := j.isLt
    omega
@[simp] theorem next_prev {m : ℕ} (j : Fin m) : next (prev j) = j := by
  apply Fin.ext
  simp only [next_val,prev_val]
  have := j.isLt
  split_ifs <;> omega
theorem prev_ne_next {m : ℕ} (hm : 3 ≤ m) (j : Fin m) : prev j ≠ next j := by
  intro h
  have eq := congrArg Fin.val h
  simp only [next_val,prev_val] at eq
  have := j.isLt
  split_ifs at eq <;> omega

structure OrderedCycle (C : SimpleGraph I) where
  n : ℕ
  large : 3 ≤ n
  atVertex : Fin n ↪ I
  adj : ∀ j, C.Adj (atVertex j) (atVertex (next j))
  covers : ∀ v, (C.neighborSet v).Nonempty ↔ ∃ j, atVertex j = v

omit [Fintype I] [DecidableEq I] in
private theorem ofWalk {H : SimpleGraph I} {i : I} (p : H.Walk i i) (hp : p.IsCycle) :
    Nonempty (OrderedCycle p.toSubgraph.spanningCoe) := by
  let f : Fin p.length ↪ I := ⟨fun j => p.getVert j.val, by
    intro j k h
    exact Fin.ext (hp.getVert_injOn' (by show j.val ≤ _; omega) (by show k.val ≤ _; omega) h)⟩
  have step (j : Fin p.length) : p.getVert (j.val+1) = f (next j) := by
    change p.getVert (j.val+1) = p.getVert (next j).val
    unfold next
    split
    · rfl
    · have h : j.val+1 = p.length := by omega
      rw [h]; simp
  have adj (j : Fin p.length) : p.toSubgraph.spanningCoe.Adj (f j) (f (next j)) := by
    rw [← step]; exact p.toSubgraph_adj_getVert j.isLt
  refine ⟨⟨p.length,hp.three_le_length,f,adj,?_⟩⟩
  intro v
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨k,hedge,hk⟩ := p.toSubgraph_adj_iff.mp hu
    let j : Fin p.length := ⟨k,hk⟩
    have eq : s(f j, f (next j)) = s(v,u) := by rw [← step]; exact hedge
    rcases Sym2.eq_iff.mp eq with hv|hv
    · exact ⟨j,hv.1⟩
    · exact ⟨next j,hv.2⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,adj j⟩


private theorem two_cover {α : Type*} [Fintype α] (h : Fintype.card α = 2)
    (a b : α) (hab : a ≠ b) (c : α) : c = a ∨ c = b := by
  classical
  have both : ({a,b} : Finset α) = Finset.univ := Finset.eq_univ_of_card _ ((Finset.card_pair hab).trans h.symm)
  have hmem : c ∈ ({a,b} : Finset α) := both ▸ Finset.mem_univ c
  simpa using hmem

private theorem unused_ne : ∀ a b : Fin 3, a ≠ b → a ≠ unused a b ∧ b ≠ unused a b := by decide

theorem Expansion.contains_dyadic_refined {B : SimpleGraph I} {G : SimpleGraph V} (e : Expansion B G)
    (someEdge : (Erdos64BridgelessWeights.edges B).Nonempty)
    (noBridge : ∀ edge ∈ Erdos64BridgelessWeights.edges B, ¬ B.IsBridge edge)
    (density : Enough B (∑ i, kindSlack (e.kind i))) : ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
  classical
  apply exists_dyadic_of_port_windows_refined e.ports e.kind (fun _ => 1) someEdge noBridge density
  intro H hH i p hp
  let C := p.toSubgraph.spanningCoe
  have hCB : C ≤ B := p.toSubgraph.spanningCoe_le.trans hH
  obtain ⟨c⟩ := ofWalk p hp
  let f := c.atVertex
  have before (j : Fin c.n) : C.Adj (f j) (f (prev j)) := by
    change p.toSubgraph.spanningCoe.Adj (f j) (f (prev j))
    simpa only [next_prev] using (c.adj (prev j)).symm
  have after (j : Fin c.n) : C.Adj (f j) (f (next j)) := c.adj j
  let leftN (j : Fin c.n) : C.neighborSet (f j) := ⟨f (prev j),before j⟩
  let rightN (j : Fin c.n) : C.neighborSet (f j) := ⟨f (next j),after j⟩
  have nd (j : Fin c.n) : leftN j ≠ rightN j := fun h =>
    prev_ne_next c.large j (f.injective (congrArg Subtype.val h))
  let indexPort (j : Fin c.n) (q : C.neighborSet (f j)) :=
    e.ports (f j) ⟨q.val, hCB q.property⟩
  have pinj (j : Fin c.n) : Function.Injective (indexPort j) := by
    intro a b h
    exact Subtype.ext (congrArg (fun q : B.neighborSet (f j) => q.val) ((e.ports _).injective h))
  let a (j : Fin c.n) := indexPort j (leftN j)
  let b (j : Fin c.n) := indexPort j (rightN j)
  have anb (j : Fin c.n) : a j ≠ b j := (pinj j).ne (nd j)
  let ix (v : I) : Fin c.n := if h : ∃ j, f j = v then h.choose else ⟨0, by have := c.large; omega⟩
  have index_f (j : Fin c.n) : ix (f j) = j := by
    have ex : ∃ t, f t = f j := ⟨j,rfl⟩
    simp only [ix,dif_pos ex]
    exact f.injective ex.choose_spec
  let w (v : I) := e.window v (a (ix v)) (b (ix v)) (anb _)
  have link (j : Fin c.n) : G.Adj (w (f j)).exit (w (f (next j))).entry := by
    change G.Adj (e.cell (f j) (port _ (b (ix (f j))))) (e.cell (f (next j)) (port _ (a (ix (f (next j))))))
    rw [index_f,index_f]
    simpa only [a,b,indexPort,leftN,rightN,prev_next] using e.link (f j) (f (next j)) (hCB (after j))
  let cells := List.ofFn (fun j => f j)
  have ndList : cells.Nodup := List.nodup_ofFn.mpr f.injective
  have notNil : cells ≠ [] := fun h => by
    have hh := congrArg List.length h
    simp [cells] at hh
    have := c.large
    omega
  let place : CycleWindows (I := I) G := {
    windows := w
    cells := cells
    distinct := ndList
    nonempty := notNil
    disjoint := fun h => e.disjoint h
    next := List.isChain_ofFn.mpr (fun j hj => by
      simpa only [next, dif_pos hj] using link (⟨j,by omega⟩ : Fin c.n))
    closing := by
      simp only [cells,List.getLast_ofFn,List.head_ofFn]
      have last : next (⟨c.n-1,by have := c.large; omega⟩ : Fin c.n) = ⟨0,by have := c.large; omega⟩ := by
        apply Fin.ext
        rw [next_val, if_neg (by simp; omega)]
      simpa only [last] using link (⟨c.n-1,by have := c.large; omega⟩ : Fin c.n) }
  refine ⟨place,fun v => unused (a (ix v)) (b (ix v)),?_,?_,?_,?_⟩
  · calc
      3 ≤ c.n := c.large
      _ = cells.toFinset.card := by rw [List.toFinset_card_of_nodup ndList]; simp [cells]
      _ = ∑ _v ∈ cells.toFinset, 1 := Finset.card_eq_sum_ones _
      _ ≤ place.lower := Finset.sum_le_sum (fun v _ =>
        (show ∀ j : Profile, 1 ≤ low j by decide) _)
  · intro v
    change v ∈ List.ofFn _ ↔ (C.neighborSet v).Nonempty
    rw [List.mem_ofFn,c.covers]
  · intro v hv j
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hv
    change indexPort t j ≠ unused (a (ix (f t))) (b (ix (f t)))
    rw [index_f]
    have two := hp.isCycles_spanningCoe_toSubgraph (show (C.neighborSet (f t)).Nonempty from ⟨_,after t⟩)
    have card : Fintype.card (C.neighborSet (f t)) = 2 := by
      rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq]; exact two
    change indexPort t j ≠ unused (a t) (b t)
    rcases two_cover card (leftN t) (rightN t) (nd t) j with rfl|rfl
    · exact (unused_ne _ _ (anb t)).1
    · exact (unused_ne _ _ (anb t)).2
  · exact fun v _ => ⟨rfl,rfl⟩

theorem Expansion.contains_dyadic {B : SimpleGraph I} {G : SimpleGraph V} (e : Expansion B G)
    (someEdge : (Erdos64BridgelessWeights.edges B).Nonempty)
    (noBridge : ∀ edge ∈ Erdos64BridgelessWeights.edges B, ¬ B.IsBridge edge)
    (density : 0 ≤ ∑ i, kindSlack (e.kind i)) : ∃ k ≥ 2, cycleGraph (2^k) ⊑ G :=
  e.contains_dyadic_refined someEdge noBridge (Or.inl density)

/-- An avoiding connected cubic expansion has total cell slack at most minus twelve. -/
theorem Expansion.contains_dyadic_of_slack {B : SimpleGraph I} {G : SimpleGraph V} (e : Expansion B G)
    (conn : B.Connected)
    (noBridge : ∀ edge ∈ Erdos64BridgelessWeights.edges B, ¬ B.IsBridge edge)
    (density : -11 ≤ ∑ i, kindSlack (e.kind i)) : ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
  classical
  have cubic (i : I) : B.degree i = 3 := by
    rw [← card_neighborSet_eq_degree,Fintype.card_congr (e.ports i),Fintype.card_fin]
  have count : 8 ≤ (Erdos64BridgelessWeights.evenCount B : ℤ) := by
    exact_mod_cast Erdos64BridgelessWeights.eight_even_of_cubic conn cubic
  let half : Kind → ℤ := ![0,0,3,2,10]
  have single : ∀ k : Kind, kindSlack k = 2 * half k - 3 := by decide
  have sum : (∑ i, kindSlack (e.kind i)) = 2*(∑ i, half (e.kind i)) -
      (Fintype.card I : ℤ)*3 := by
    simp only [single, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hand : Fintype.card I * 3 = 2*B.edgeFinset.card := by
    simpa only [cubic,Finset.sum_const,Finset.card_univ,smul_eq_mul] using B.sum_degrees_eq_twice_card_edges
  have handZ : (Fintype.card I : ℤ)*3=2*(B.edgeFinset.card : ℤ) := by exact_mod_cast hand
  have margin : -10 ≤ ∑ i, kindSlack (e.kind i) := by omega
  obtain ⟨i⟩ := conn.nonempty
  let j := (e.ports i).symm 0
  have someEdge : (Erdos64BridgelessWeights.edges B).Nonempty := ⟨s(i,j.val),mem_edgeFinset.mpr j.property⟩
  apply e.contains_dyadic_refined someEdge noBridge (Or.inr ?_)
  have prod := mul_le_mul_of_nonneg_left margin (show 0 ≤ (Erdos64BridgelessWeights.evenCount B : ℤ) by omega)
  linarith

end
end Erdos64ConcreteExpansion
open SimpleGraph Erdos64CellTemplates
open scoped Classical

private theorem template_port_val (k : Kind) (a : Fin 3) :
    (port k a).val = (portList[k.val]!)[a.val]! := by
  revert k a
  decide

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R3.H1 := by
  intro V G n B kind idx f conn bridge inj disjoint adj link density
  let cell (i : Fin n) : graph (kind i) →g G := {
    toFun := fun t => f i t.val
    map_rel' := by
      intro a b h
      rcases h.2 with h | h
      · exact adj i _ _ h
      · exact (adj i _ _ h).symm }
  let e : Erdos64ConcreteExpansion.Expansion B G := {
    kind := kind
    ports := idx
    cell := cell
    inj := fun i a b eq => Fin.ext (inj i a.isLt b.isLt eq)
    disjoint := by
      intro i j hij
      apply (disjoint i j hij).mono
      · rintro v ⟨a,rfl⟩; exact ⟨a.val,rfl⟩
      · rintro v ⟨b,rfl⟩; exact ⟨b.val,rfl⟩
    link := by
      intro i j h
      change G.Adj (f i (port (kind i) _).val) (f j (port (kind j) _).val)
      simp only [template_port_val]
      exact link i j h }
  apply e.contains_dyadic_of_slack conn _ density
  intro edge he
  induction edge using Sym2.ind with
  | h a b => exact bridge (SimpleGraph.mem_edgeFinset.mp he)
