import OMAStatements.S_mo_230328
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic

open OMA.S_mo_230328
open scoped BigOperators

namespace OMA.Mo230328Proof

open Finset SimpleGraph

private theorem sumFin_eq {k : Nat} (f : Fin k → Int) :
    sumFin k f = ∑ i, f i := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

private theorem countFin_eq {k : Nat} (f : Fin k → Bool) :
    countFin k f = (univ.filter fun i => f i = true).card := by
  classical
  rw [card_eq_sum_ones, sum_filter]
  induction k with
  | zero => simp [countFin]
  | succ k ih => rw [countFin, Fin.sum_univ_castSucc, ih]; rfl

private theorem sum_bits {k : Nat} (f : Fin k → Bool) :
    (∑ i, if f i then (1 : Int) else 0) = countFin k f := by
  rw [countFin_eq]
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  simp

private theorem any_true {m : Nat} (p : Fin m → Bool) :
    anyEdgeBool m p = true ↔ ∃ e, p e = true := by
  induction m with
  | zero => simp [anyEdgeBool]
  | succ m ih =>
    rw [anyEdgeBool, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨e, he⟩ | he)
      · exact ⟨e.castSucc, he⟩
      · exact ⟨Fin.last m, he⟩
    · rintro ⟨e, he⟩
      refine Fin.lastCases ?_ (fun i hi => Or.inl ⟨i, hi⟩) e he
      exact Or.inr

private def pair {n m : Nat} (E : Fin m → Fin n × Fin n) (e : Fin m) : Sym2 (Fin n) :=
  s((E e).1, (E e).2)

private def graph {n m : Nat} (E : Fin m → Fin n × Fin n) (F : Fin m → Bool) :
    SimpleGraph (Fin n) :=
  fromEdgeSet {a | ∃ e, F e = true ∧ pair E e = a}

private theorem graph_adj {n m : Nat} (E : Fin m → Fin n × Fin n) (F : Fin m → Bool)
    (u v : Fin n) :
    (graph E F).Adj u v ↔ u ≠ v ∧ ∃ e, F e = true ∧
      (((E e).1 = u ∧ (E e).2 = v) ∨ ((E e).2 = u ∧ (E e).1 = v)) := by
  simp only [graph, fromEdgeSet_adj, Set.mem_ofPred_eq, pair, Sym2.eq_iff]
  simp only [and_comm]

private instance {n m : Nat} (E : Fin m → Fin n × Fin n) (F : Fin m → Bool) :
    DecidableRel (graph E F).Adj := fun u v =>
  decidable_of_iff _ (graph_adj E F u v).symm

private theorem bool_reachable {n m : Nat} {E : Fin m → Fin n × Fin n}
    {F : Fin m → Bool} {k : Nat} {u v : Fin n}
    (h : reachBool E F k u v = true) : (graph E F).Reachable u v := by
  induction k generalizing u v with
  | zero =>
    simp [reachBool] at h
    subst v
    exact .rfl
  | succ k ih =>
    simp only [reachBool, Bool.or_eq_true, any_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨e, he, ⟨hu, hr⟩ | ⟨hu, hr⟩⟩
    · exact ih h
    · by_cases huv : u = (E e).2
      · simpa only [huv] using ih hr
      · exact ((graph_adj E F _ _).mpr ⟨huv, e, he, Or.inl ⟨hu, rfl⟩⟩).reachable.trans (ih hr)
    · by_cases huv : u = (E e).1
      · simpa only [huv] using ih hr
      · exact ((graph_adj E F _ _).mpr ⟨huv, e, he, Or.inr ⟨hu, rfl⟩⟩).reachable.trans (ih hr)

private theorem walk_bool {n m : Nat} {E : Fin m → Fin n × Fin n}
    {F : Fin m → Bool} {u v : Fin n} (p : (graph E F).Walk u v)
    (k : Nat) (hk : p.length ≤ k) : reachBool E F k u v = true := by
  induction k generalizing u v with
  | zero =>
    cases p with
    | nil => simp [reachBool]
    | cons h p => simp [Walk.length_cons] at hk
  | succ k ih =>
    cases p with
    | nil =>
      simp only [reachBool, Bool.or_eq_true]
      exact Or.inl (ih Walk.nil (by simp))
    | cons h p =>
      have hp := ih p (by simp only [Walk.length_cons] at hk; omega)
      obtain ⟨_, e, he, hends⟩ := (graph_adj E F _ _).mp h
      simp only [reachBool, Bool.or_eq_true, any_true, Bool.and_eq_true, decide_eq_true_eq]
      right
      refine ⟨e, he, ?_⟩
      rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁, h₂.symm ▸ hp⟩
      · exact Or.inr ⟨h₁, h₂.symm ▸ hp⟩

private theorem reachable_bool {n m : Nat} {E : Fin m → Fin n × Fin n}
    {F : Fin m → Bool} {u v : Fin n} (h : (graph E F).Reachable u v) :
    reachBool E F n u v = true := by
  classical
  obtain ⟨k, p, hp⟩ := ((graph E F).reachable_iff_exists_finsetWalkLength_nonempty u v).mp h
  have hk := k.isLt
  simp only [Fintype.card_fin] at hk
  have hl := mem_finsetWalkLength_iff.mp hp
  exact walk_bool p n (by omega)

private theorem forest_ne {n m : Nat} {E : Fin m → Fin n × Fin n}
    {F : Fin m → Bool} (hF : IsForest E F) {e : Fin m} (he : F e = true) :
    (E e).1 ≠ (E e).2 := by
  intro h
  have hr := hF e he
  rw [h] at hr
  have ht := reachable_bool (E := E) (F := fun f => if f = e then false else F f)
    (Reachable.rfl (G := graph E (fun f => if f = e then false else F f)) (u := (E e).2))
  rw [ht] at hr
  contradiction

private theorem forest_inj {n m : Nat} {E : Fin m → Fin n × Fin n}
    {F : Fin m → Bool} (hF : IsForest E F) :
    Set.InjOn (pair E) {e | F e = true} := by
  intro e he f hf hp
  by_contra hne
  have h : (graph E (fun g => if g = e then false else F g)).Adj (E e).1 (E e).2 := by
    refine (graph_adj E _ _ _).mpr ⟨forest_ne hF he, f, ?_, ?_⟩
    · simpa [Ne.symm hne] using hf
    · have h' := Sym2.eq_iff.mp hp.symm
      tauto
  have ht := reachable_bool h.reachable
  rw [hF e he] at ht
  contradiction

private theorem graph_mono {n m : Nat} {E : Fin m → Fin n × Fin n} {F G : Fin m → Bool}
    (h : ∀ e, F e = true → G e = true) : graph E F ≤ graph E G := by
  intro u v huv
  obtain ⟨hne, e, he, hj⟩ := (graph_adj E F u v).mp huv
  exact (graph_adj E G u v).mpr ⟨hne, e, h e he, hj⟩

private theorem forest_graph {n m : Nat} {E : Fin m → Fin n × Fin n}
    {F : Fin m → Bool} (hF : IsForest E F) : (graph E F).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  obtain ⟨_, e, he, hends⟩ := (graph_adj E F u v).mp huv
  have hp : pair E e = s(u, v) := by
    apply Sym2.eq_iff.mpr
    tauto
  have hle : (graph E F).deleteEdges {s(u, v)} ≤
      graph E (fun f => if f = e then false else F f) := by
    intro x y hxy
    obtain ⟨ha, hb⟩ := deleteEdges_adj.mp hxy
    obtain ⟨hne, f, hf, hj⟩ := (graph_adj E F x y).mp ha
    refine (graph_adj E _ x y).mpr ⟨hne, f, ?_, hj⟩
    have hpf : pair E f = s(x, y) := by
      apply Sym2.eq_iff.mpr
      tauto
    have hfe : f ≠ e := by
      rintro rfl
      exact hb (by rw [← hpf, hp]; simp)
    simpa [hfe] using hf
  rw [isBridge_iff]
  intro hr
  have hr' := hr.mono hle
  have hc : (graph E (fun f => if f = e then false else F f)).Reachable (E e).1 (E e).2 := by
    rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simpa only [h₁, h₂] using hr'
    · simpa only [h₁, h₂] using hr'.symm
  have ht := reachable_bool hc
  rw [hF e he] at ht
  contradiction

private theorem graph_card {n m : Nat} {E : Fin m → Fin n × Fin n}
    {F G : Fin m → Bool} (hF : IsForest E F) (hGF : ∀ e, G e = true → F e = true) :
    (graph E G).edgeFinset.card = countFin m G := by
  classical
  let L : Finset (Fin m) := univ.filter fun e => G e = true
  have hL (e : Fin m) : e ∈ L ↔ G e = true := by simp [L]
  have hi : Set.InjOn (pair E) (↑L : Set (Fin m)) := by
    intro e he f hf h
    exact forest_inj hF (hGF e ((hL e).mp he)) (hGF f ((hL f).mp hf)) h
  have heq : (graph E G).edgeFinset = L.image (pair E) := by
    ext a
    refine Sym2.inductionOn a ?_
    intro u v
    rw [mem_edgeFinset, mem_edgeSet, graph, fromEdgeSet_adj, mem_image]
    simp only [hL, Set.mem_ofPred_eq]
    constructor
    · exact And.left
    · rintro ⟨e, he, hp⟩
      refine ⟨⟨e, he, hp⟩, ?_⟩
      have h := forest_ne hF (hGF e he)
      have hh := Sym2.eq_iff.mp hp
      rcases hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simpa only [h₁, h₂] using h
      · simpa only [h₁, h₂] using Ne.symm h
  rw [heq, card_image_iff.mpr hi, countFin_eq]

private theorem forest_bound {n m : Nat} {E : Fin m → Fin n × Fin n}
    {F : Fin m → Bool} (hF : IsForest E F) {S : Fin n → Bool} {H : Fin m → Bool}
    (hSH : IsNonEmptySubgraph E S H) :
    countFin m (fun e => H e && F e) + 1 ≤ countFin n S := by
  classical
  let G : Fin m → Bool := fun e => H e && F e
  have hGF (e : Fin m) (he : G e = true) : F e = true := (Bool.and_eq_true_iff.mp he).2
  let V : Finset (Fin n) := univ.filter fun v => S v = true
  have hV (v : Fin n) : v ∈ V ↔ S v = true := by simp [V]
  have hs : (graph E G).support ⊆ (↑V : Set (Fin n)) := by
    intro v hv
    obtain ⟨w, hw⟩ := ((graph E G).mem_support).mp hv
    obtain ⟨_, e, he, hj⟩ := (graph_adj E G v w).mp hw
    have hends := hSH.1 e (Bool.and_eq_true_iff.mp he).1
    apply (hV v).mpr
    rcases hj with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · exact h₁ ▸ hends.1
    · exact h₁ ▸ hends.2
  let K := (graph E G).induce (↑V : Set (Fin n))
  have hk : K.IsAcyclic := ((forest_graph hF).anti (graph_mono hGF)).induce _
  obtain ⟨v, hv⟩ := hSH.2
  let : Nonempty (↑V : Set (Fin n)) := ⟨⟨v, (hV v).mpr hv⟩⟩
  obtain ⟨L, hKL, _, hL⟩ := Connected.exists_isTree_le_of_le_of_isAcyclic
    (connected_top (V := (↑V : Set (Fin n)))) (show K ≤ ⊤ from le_top) hk
  let : Fintype (↑V : Set (Fin n)) := Subtype.fintype _
  have hcard := card_le_card (edgeFinset_mono hKL)
  have hc : K.edgeFinset.card = countFin m G :=
    (card_edgeFinset_induce_of_support_subset hs).trans (graph_card hF hGF)
  change countFin m G + 1 ≤ countFin n S
  rw [← hc, countFin_eq]
  exact (Nat.add_le_add_right hcard 1).trans_eq (hL.card_edgeFinset.trans (Fintype.card_coe V))

private theorem tree_card {n m : Nat} {E : Fin m → Fin n × Fin n}
    {T : Fin m → Bool} (hn : 2 ≤ n) (hT : IsSpanningTree E T) :
    countFin m T + 1 = n := by
  classical
  have ht : (graph E T).IsTree := ⟨(connected_iff _).mpr
    ⟨fun u v => bool_reachable (hT.2 u v), ⟨⟨0, by omega⟩⟩⟩, forest_graph hT.1⟩
  simpa only [graph_card hT.1 (fun _ h => h), Fintype.card_fin] using ht.card_edgeFinset

private def total {ι : Type} (l : List ι) (f : ι → Int) : Int := (l.map f).sum

private theorem fold_total {ι : Type} (l : List ι) (f : ι → Int) (a : Int) :
    l.foldl (fun acc t => acc + f t) a = a + total l f := by
  induction l generalizing a with
  | nil => simp [total]
  | cons t l ih => simp [total, ih, add_assoc]

private theorem fold_total_zero {ι : Type} (l : List ι) (f : ι → Int) :
    l.foldl (fun acc t => acc + f t) 0 = total l f := by
  simpa only [zero_add] using fold_total l f 0

private theorem total_le {ι : Type} (l : List ι) {f g : ι → Int}
    (h : ∀ t ∈ l, f t ≤ g t) : total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons t l ih =>
    exact add_le_add (h t (List.mem_cons_self ..))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem total_zero {ι : Type} (l : List ι) :
    total l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [total]

private theorem total_sub {ι : Type} (l : List ι) (f g : ι → Int) :
    total l (fun t => f t - g t) = total l f - total l g := by
  induction l with
  | nil => simp [total]
  | cons t l ih =>
    change f t - g t + total l (fun u => f u - g u) =
      (f t + total l f) - (g t + total l g)
    rw [ih]
    omega

private theorem total_sum {ι : Type} {k : Nat} (l : List ι) (f : Fin k → ι → Int) :
    (∑ i, total l (f i)) = total l (fun t => ∑ i, f i t) := by
  induction l with
  | nil => simp [total]
  | cons t l ih =>
    change (∑ i, (f i t + total l (f i))) = (∑ i, f i t) + total l (fun u => ∑ i, f i u)
    rw [sum_add_distrib, ih]

private theorem threshold_sum (k : Nat) (a : Int) (ha : 0 ≤ a) :
    total (List.range k) (fun i => if (i : Int) < a then 1 else 0) = min (k : Int) a := by
  induction k with
  | zero => simp [total, min_eq_left ha]
  | succ k ih =>
    rw [List.range_succ]
    unfold total at ih ⊢
    rw [List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_succ]
    split <;> omega

private theorem convex_iff {n m : Nat} (E : Fin m → Fin n × Fin n) (D : Int)
    (hD : 0 < D) (z : Fin n → Int) (y : Fin m → Int) :
    InSubgraphPolytope E D z y ↔ IsConvexCombSubgraphs E D z y false := by
  constructor
  · intro ⟨hz, hy⟩
    let l := List.range D.toNat
    let term (i : Nat) : Nat × (Fin n → Bool) × (Fin m → Bool) :=
      (1, (fun v => decide ((i : Int) < z v)), (fun e => decide ((i : Int) < y e)))
    have hd : (D.toNat : Int) = D := Int.toNat_of_nonneg hD.le
    have eval (a : Int) (ha : 0 ≤ a) (haD : a ≤ D) :
        total l (fun i => if (i : Int) < a then 1 else 0) = a := by
      simpa only [l, hd, min_eq_right haD] using threshold_sum D.toNat a ha
    refine ⟨l.map term, ?_, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      refine ⟨?_, by simp⟩
      intro e he
      simp only [term, decide_eq_true_eq] at he ⊢
      exact ⟨he.trans_le (hy e).2.1, he.trans_le (hy e).2.2⟩
    · rw [fold_total_zero]
      have hv := eval D hD.le le_rfl
      have hh (i : Nat) (hi : i ∈ l) : (i : Int) < D := by
        have h := List.mem_range.mp hi
        omega
      unfold total at hv ⊢
      rw [List.map_map]
      convert hv using 2
      apply List.map_congr_left
      intro i hi
      simp [term, hh i hi]
    · intro v
      rw [fold_total_zero]
      simpa [total, List.map_map, Function.comp_def, term] using eval (z v) (hz v).1 (hz v).2
    · intro e
      rw [fold_total_zero]
      simpa [total, List.map_map, Function.comp_def, term] using
        eval (y e) (hy e).1 ((hy e).2.1.trans (hz (E e).1).2)
  · rintro ⟨l, hl, hwt, hz, hy⟩
    simp only [fold_total_zero] at hwt hz hy
    constructor
    · intro v
      rw [← hz v, ← hwt]
      constructor
      · refine (total_zero l).symm.le.trans (total_le l ?_)
        intro t ht
        split <;> simp
      · exact total_le l (by intro t ht; split <;> simp)
    · intro e
      rw [← hy e, ← hz (E e).1, ← hz (E e).2]
      refine ⟨?_, ?_, ?_⟩
      · refine (total_zero l).symm.le.trans (total_le l ?_)
        intro t ht
        split <;> simp
      · apply total_le l
        intro t ht
        by_cases h : t.2.2 e = true
        · simp [h, ((hl t ht).1 e h).1]
        · by_cases hs : t.2.1 (E e).1 = true <;> simp [h, hs]
      · apply total_le l
        intro t ht
        by_cases h : t.2.2 e = true
        · simp [h, ((hl t ht).1 e h).2]
        · by_cases hs : t.2.1 (E e).2 = true <;> simp [h, hs]

private theorem forest_combo {n m : Nat} {E : Fin m → Fin n × Fin n} {F : Fin m → Bool}
    (hF : IsForest E F) {D : Int} {z : Fin n → Int} {y : Fin m → Int}
    (h : IsConvexCombSubgraphs E D z y true) : SatisfiesForestIneq F D z y := by
  obtain ⟨l, hl, hwt, hz, hy⟩ := h
  simp only [fold_total_zero] at hwt hz hy
  unfold SatisfiesForestIneq
  simp only [sumFin_eq, ← hz, ← hy, ← hwt]
  have hw (e : Fin m) :
      (if F e then total l (fun t => (t.1 : Int) * if t.2.2 e then 1 else 0) else 0) =
      total l (fun t => (t.1 : Int) * if t.2.2 e && F e then 1 else 0) := by
    cases F e <;> simp [total_zero]
  simp only [hw, total_sum, ← total_sub]
  apply total_le l
  intro t ht
  have hb := forest_bound hF ⟨(hl t ht).1, (hl t ht).2 rfl⟩
  simp only [← mul_sum, sum_bits]
  have hc : (countFin m (fun e => t.2.2 e && F e) : Int) ≤ (countFin n t.2.1 : Int) - 1 := by
    have hcast : (countFin m (fun e => t.2.2 e && F e) : Int) + 1 ≤
        (countFin n t.2.1 : Int) := by exact_mod_cast hb
    omega
  simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg t.1)

private theorem separates {n m : Nat} {E : Fin m → Fin n × Fin n} {T : Fin m → Bool}
    (hc : countFin m T + 1 = n) :
    let z : Fin n → Int := fun _ => 1
    let y : Fin m → Int := fun e => if T e then 1 else 0
    InSubgraphPolytope E 2 z y ∧
      (∀ F : Fin m → Bool, IsForest E F → (∃ e, T e = true ∧ F e = false) →
        SatisfiesForestIneq F 2 z y) ∧ ¬ SatisfiesForestIneq T 2 z y := by
  dsimp only
  constructor
  · refine ⟨fun _ => by norm_num, fun e => ?_⟩
    cases h : T e <;> norm_num [h]
  · have hs (F : Fin m → Bool) :
        SatisfiesForestIneq F 2 (fun _ : Fin n => 1) (fun e => if T e then 1 else 0) ↔
          (countFin m (fun e => T e && F e) : Int) ≤ (n : Int) - 2 := by
      unfold SatisfiesForestIneq
      rw [sumFin_eq, sumFin_eq]
      have h (e : Fin m) : (if F e then (if T e then (1 : Int) else 0) else 0) =
          if T e && F e then 1 else 0 := by cases F e <;> simp
      simp only [h, sum_bits, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    constructor
    · intro F _ ⟨e, he, hf⟩
      rw [hs]
      have hlt : countFin m (fun j => T j && F j) < countFin m T := by
        rw [countFin_eq, countFin_eq]
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro j hj
          simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true] at hj ⊢
          exact hj.1
        · intro h
          have hm : e ∈ univ.filter (fun j => T j = true) := by simp [he]
          rw [← h] at hm
          simp [hf] at hm
      omega
    · rw [hs]
      simp only [Bool.and_self]
      change ¬ (countFin m T : Int) ≤ (n : Int) - 2
      omega

private def singleS {n : Nat} (v : Fin n) : Fin n → Bool := fun w => decide (w = v)

private def facetS {n m : Nat} (E : Fin m → Fin n × Fin n) (T : Fin m → Bool)
    (e : Fin m) : Fin n → Bool :=
  fun w => if T e then decide (w = (E e).1 ∨ w = (E e).2) else true

private def facetH {m : Nat} (T : Fin m → Bool) (e : Fin m) : Fin m → Bool :=
  fun f => if T e then decide (f = e) else T f || decide (f = e)

private theorem single_facet {n m : Nat} (E : Fin m → Fin n × Fin n) (T : Fin m → Bool)
    (v : Fin n) :
    IsNonEmptySubgraph E (singleS v) (fun _ => false) ∧
      sumFin m (fun e => if T e then (if false then 1 else 0) else 0) =
        sumFin n (fun w => if singleS v w then 1 else 0) - 1 := by
  refine ⟨⟨by simp [OMA.S_mo_230328.IsSubgraph], ⟨v, by simp [singleS]⟩⟩, ?_⟩
  simp [sumFin_eq, singleS]

private theorem edge_facet {n m : Nat} {E : Fin m → Fin n × Fin n} {T : Fin m → Bool}
    (hc : countFin m T + 1 = n) (hT : IsForest E T) (e : Fin m) :
    IsNonEmptySubgraph E (facetS E T e) (facetH T e) ∧
      sumFin m (fun f => if T f then (if facetH T e f then 1 else 0) else 0) =
        sumFin n (fun w => if facetS E T e w then 1 else 0) - 1 := by
  rw [sumFin_eq, sumFin_eq]
  by_cases he : T e = true
  · have hne := forest_ne hT he
    refine ⟨⟨?_, ⟨(E e).1, by simp [facetS, he]⟩⟩, ?_⟩
    · intro f hf
      have h : f = e := by simpa [facetH, he] using hf
      subst f
      simp [facetS, he]
    · have h₁ (f : Fin m) :
          (if T f then (if f = e then (1 : Int) else 0) else 0) =
            if f = e then 1 else 0 := by
        by_cases hf : f = e <;> simp_all
      have h₂ (w : Fin n) :
          (if w = (E e).1 ∨ w = (E e).2 then (1 : Int) else 0) =
            (if w = (E e).1 then 1 else 0) + (if w = (E e).2 then 1 else 0) := by
        by_cases h : w = (E e).1
        · subst w
          simp [hne]
        · simp [h]
      simp [facetS, facetH, he, h₁, h₂, sum_add_distrib]
  · refine ⟨⟨by simp [OMA.S_mo_230328.IsSubgraph, facetS, he], ⟨(E e).1, by simp [facetS, he]⟩⟩, ?_⟩
    have h (f : Fin m) :
        (if T f then (if facetH T e f then (1 : Int) else 0) else 0) =
          if T f then 1 else 0 := by
      cases hf : T f <;> simp [hf, facetH, he]
    have hv : (∑ w, if facetS E T e w then (1 : Int) else 0) = (n : Int) := by
      simp [facetS, he]
    rw [hv]
    simp only [h, sum_bits]
    omega

private theorem facet_independent {n m : Nat} (E : Fin m → Fin n × Fin n) (T : Fin m → Bool)
    (α : Fin n → Int) (β : Fin m → Int)
    (hv : ∀ w, sumFin n (fun v => α v * if singleS v w then 1 else 0) +
      sumFin m (fun e => β e * if facetS E T e w then 1 else 0) = 0)
    (he : ∀ f, sumFin n (fun _ => 0) +
      sumFin m (fun e => β e * if facetH T e f then 1 else 0) = 0) :
    (∀ v, α v = 0) ∧ (∀ e, β e = 0) := by
  simp only [sumFin_eq, sum_const_zero, zero_add] at he
  have hoff (f : Fin m) (hf : T f = false) : β f = 0 := by
    have h (e : Fin m) :
        (β e * if facetH T e f then 1 else 0) = if f = e then β e else 0 := by
      by_cases hfe : f = e <;> simp [facetH, hf, hfe]
    simpa only [h, sum_ite_eq, mem_univ, if_true] using he f
  have hβ (f : Fin m) : β f = 0 := by
    have h (e : Fin m) :
        (β e * if facetH T e f then 1 else 0) = if f = e then β e else 0 := by
      cases het : T e
      · simp [hoff e het]
      · simp [facetH, het, mul_ite]
    simpa only [h, sum_ite_eq, mem_univ, if_true] using he f
  refine ⟨fun w => ?_, hβ⟩
  have h (v : Fin n) :
      (α v * if singleS v w then 1 else 0) = if w = v then α v else 0 := by
    by_cases hw : w = v <;> simp [singleS, hw]
  simpa [sumFin_eq, hβ, h] using hv w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem k4_trees :
    ∀ T ∈ k4SpanningTrees, IsSpanningTree k4Edges T := by
  intro T h
  simp only [k4SpanningTrees, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst T <;> unfold IsSpanningTree IsForest <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem k4_distinct :
    ∀ i j : Fin k4SpanningTrees.length, i.val < j.val →
      ∃ e : Fin 6, k4SpanningTrees[i] e ≠ k4SpanningTrees[j] e := by
  decide

end OMA.Mo230328Proof

open OMA.Mo230328Proof

theorem OMA.solution : type_of% @OMA.S_mo_230328.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m E D hD z y
    exact convex_iff E D hD z y
  · intro n m E F hF
    exact ⟨fun _ _ => forest_bound hF, fun _ _ _ => forest_combo hF⟩
  · intro n m E T hn hT
    have hc := tree_card hn hT
    refine ⟨hc, separates (E := E) hc, ?_⟩
    dsimp only
    refine ⟨single_facet E T, edge_facet hc hT.1, ?_⟩
    intro α β hv he
    apply facet_independent E T α β hv
    intro f
    simpa [facetH] using he f
  · refine ⟨⟨rfl, k4_trees, k4_distinct⟩, ?_, ?_⟩
    · intro x y z hx hy hz h
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        rcases hz with rfl | rfl <;> norm_num at *
    · exact ⟨3, 3, 3, by decide⟩
