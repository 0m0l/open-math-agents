import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4
import Mathlib

/-!
This proves the rooted support branch in which all twenty non-root supports
have at least two labels. It uses the weighted triple count independently
checked for the uniform-support branch of the R3 reduction. The finite
support tables and resolution traces were generated for this proof.
Their inputs and conclusion are checked by the Lean kernel.
-/


open Finset SimpleGraph

namespace UniformSupports

private def triples : Finset (Finset (Fin 7)) :=
  (univ : Finset (Fin 7)).powersetCard 3

-- Weight triples meeting a fixed pair in zero, one, or two points by 2, 0, 6.
private def weight (p t : Finset (Fin 7)) : ℕ :=
  if p ⊆ t then 6 else if Disjoint p t then 2 else 0

set_option maxRecDepth 10000 in
private theorem weight_total :
    ∀ p : Finset (Fin 7), p.card = 2 → ∑ t ∈ triples, weight p t = 50 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem weight_pair :
    ∀ p q : Finset (Fin 7), p.card = 2 → q.card = 2 →
      ∑ t ∈ triples, (if q ⊆ t then weight p t else 0) = (if p = q then 30 else 6) := by
  decide +kernel

/-- A Hall inequality on independent sets forces 21 two-point supports on seven points
to be distinct. For each chosen pair the weighted triple count isolates its multiplicity. -/
theorem pair_injective
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (numPairs : 18 ≤ (univ.filter (fun i : Fin 21 => (P i).card = 2)).card)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) :
    Set.InjOn P {i | (P i).card = 2} := by
  classical
  let pairs := univ.filter (fun i : Fin 21 => (P i).card = 2)
  let inside (t : Finset (Fin 7)) := pairs.filter (fun i => P i ⊆ t)
  have cap (t : Finset (Fin 7)) (ht : t ∈ triples) : (inside t).card ≤ 3 := by
    have ht3 : t.card = 3 := (mem_powersetCard.mp ht).2
    have clique : Gᶜ.IsClique (inside t) := by
      intro i hi j hj ne
      refine ⟨ne, fun adj => ?_⟩
      have hsubset : P i ∪ P j ⊆ t :=
        union_subset (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have count := card_le_card hsubset
      have si : (P i).card = 2 := (mem_filter.mp (mem_filter.mp hi).1).2
      have sj : (P j).card = 2 := (mem_filter.mp (mem_filter.mp hj).1).2
      rw [card_union_of_disjoint (apart i j adj), si, sj, ht3] at count
      omega
    have cover : (inside t).biUnion P ⊆ t := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).2 hxi
    exact (hall _ clique).trans (ht3 ▸ card_le_card cover)
  intro i sizeI j _ same
  change (P i).card = 2 at sizeI
  by_contra ne
  let p := P i
  let copies := univ.filter (fun k : Fin 21 => P k = p)
  have two : 2 ≤ copies.card := by
    have sub : {i, j} ⊆ copies := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, same.symm⟩
    simpa [ne] using card_le_card sub
  have bound : ∑ t ∈ triples, (inside t).card * weight p t ≤ 150 := by
    calc
      _ ≤ ∑ t ∈ triples, 3 * weight p t :=
        sum_le_sum fun t ht => Nat.mul_le_mul_right _ (cap t ht)
      _ = 150 := by rw [← Finset.mul_sum, weight_total p sizeI]
                    decide
  have count : ∑ t ∈ triples, (inside t).card * weight p t = 6 * pairs.card + 24 * copies.card := by
    calc
      _ = ∑ t ∈ triples, ∑ k ∈ pairs, if P k ⊆ t then weight p t else 0 := by
        apply sum_congr rfl
        intro t _
        rw [← sum_filter]
        simp [inside]
      _ = ∑ k ∈ pairs, ∑ t ∈ triples, if P k ⊆ t then weight p t else 0 :=
        sum_comm
      _ = ∑ k ∈ pairs, (6 + if P k = p then 24 else 0) := by
        apply sum_congr rfl
        intro k hk
        rw [weight_pair p (P k) sizeI (mem_filter.mp hk).2]
        by_cases h : P k = p
        · simp [h]
        · have hr : p ≠ P k := Ne.symm h
          simp [h, hr]
      _ = 6 * pairs.card + 24 * copies.card := by
        have hf : pairs.filter (fun k => P k = p) = copies := by
          ext k
          simp only [pairs, copies, mem_filter, mem_univ, true_and]
          exact and_iff_right_of_imp (fun eq => eq.symm ▸ (show p.card = 2 from sizeI))
        rw [sum_add_distrib, ← sum_filter]
        simp [hf, Nat.mul_comm]
  change 18 ≤ pairs.card at numPairs
  omega

theorem injective
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (size : ∀ i, (P i).card = 2)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) :
    Function.Injective P := by
  have count : 18 ≤ (univ.filter (fun i : Fin 21 => (P i).card = 2)).card := by simp [size]
  exact fun i j eq => pair_injective G P count apart hall (size i) (size j) eq

private theorem set_card : Fintype.card {p : Finset (Fin 7) // p.card = 2} = 21 := by
  decide +kernel

/-- Transport the uniformly supported case to any fixed enumeration of all pairs. -/
theorem relabel
    (U : Fin 21 → Finset (Fin 7)) (u_size : ∀ i, (U i).card = 2)
    (u_inj : Function.Injective U)
    (impossible : ∀ (G : SimpleGraph (Fin 21)), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (U i) (U j)) →
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion U).card) → False)
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (p_size : ∀ i, (P i).card = 2)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) : False := by
  classical
  let toEquiv (Q : Fin 21 → Finset (Fin 7)) (sz : ∀ i, (Q i).card = 2)
      (inj : Function.Injective Q) : Fin 21 ≃ {p : Finset (Fin 7) // p.card = 2} :=
    Equiv.ofBijective (fun i => ⟨Q i, sz i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ eq => inj (congrArg Subtype.val eq), by rw [Fintype.card_fin, set_card]⟩)
  let e := (toEquiv U u_size u_inj).trans
    (toEquiv P p_size (injective G P p_size apart hall)).symm
  have agrees (i : Fin 21) : P (e i) = U i := by
    exact congrArg Subtype.val
      ((toEquiv P p_size (injective G P p_size apart hall)).apply_symm_apply
        (toEquiv U u_size u_inj i))
  apply impossible (G.comap e) (CliqueFree.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained tri)
  · intro i j adj
    simpa only [agrees] using apart (e i) (e j) adj
  · intro I free
    have independent : Gᶜ.IsClique (I.map e.toEmbedding) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (free hi hj (fun eq => ne (congrArg e eq))).2⟩
    have covered : (I.map e.toEmbedding).biUnion P = I.biUnion U := by
      ext a
      simp only [mem_biUnion, mem_map]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, ha⟩
        exact ⟨i, hi, agrees i ▸ ha⟩
      · rintro ⟨i, hi, ha⟩
        exact ⟨e i, ⟨i, hi, rfl⟩, (agrees i).symm ▸ ha⟩
    simpa only [card_map, covered] using hall _ independent

end UniformSupports

namespace OMA.Ramsey38.Resolution

abbrev Clause := Nat × Nat
abbrev Step := Nat × Nat × Nat

def Sat (a : Nat → Bool) (c : Clause) : Prop :=
  ∃ v, (c.1.testBit v = true ∧ a v = true) ∨ (c.2.testBit v = true ∧ a v = false)

private def bit (v : Nat) := Nat.shiftLeft 1 v

private theorem testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private def clear (x v : Nat) : Nat := x ^^^ (x &&& bit v)

private theorem clear_of_ne (x v w : Nat) (h : v ≠ w) :
    (clear x v).testBit w = x.testBit w := by
  rw [clear, Nat.testBit_xor, Nat.testBit_and, testBit_bit, decide_eq_false h]
  simp

def resolvent (v : Nat) (p q : Clause) : Clause :=
  (Nat.lor (clear p.1 v) q.1, Nat.lor p.2 (clear q.2 v))

theorem resolution (a : Nat → Bool) (v : Nat) (p q : Clause)
    (hp : Sat a p) (hq : Sat a q) : Sat a (resolvent v p q) := by
  cases hv : a v
  · obtain ⟨w, h | h⟩ := hp
    · have hne : v ≠ w := fun e => by rw [e, h.2] at hv; cases hv
      exact ⟨w, Or.inl ⟨by simp [resolvent, Nat.testBit_or, clear_of_ne _ _ _ hne, h.1], h.2⟩⟩
    · exact ⟨w, Or.inr ⟨by simp [resolvent, Nat.testBit_or, h.1], h.2⟩⟩
  · obtain ⟨w, h | h⟩ := hq
    · exact ⟨w, Or.inl ⟨by simp [resolvent, Nat.testBit_or, h.1], h.2⟩⟩
    · have hne : v ≠ w := fun e => by rw [e, h.2] at hv; cases hv
      exact ⟨w, Or.inr ⟨by simp [resolvent, Nat.testBit_or, clear_of_ne _ _ _ hne, h.1], h.2⟩⟩

inductive IndexTree where
  | leaf (v : Clause)
  | node (left right : IndexTree)

def IndexTree.make (base : Clause) : Nat → IndexTree
  | 0 => .leaf base
  | d + 1 => let sub := IndexTree.make base d; .node sub sub

def IndexTree.get : IndexTree → Nat → Clause
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)

def IndexTree.set : IndexTree → Nat → Clause → IndexTree
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)

def IndexTree.All (P : Clause → Prop) : IndexTree → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P

private theorem IndexTree.make_all {P : Clause → Prop} {x : Clause} (hx : P x) :
    ∀ d, (IndexTree.make x d).All P
  | 0 => hx
  | d + 1 => ⟨IndexTree.make_all hx d, IndexTree.make_all hx d⟩

private theorem IndexTree.get_all {P : Clause → Prop} :
    ∀ (t : IndexTree), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold IndexTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _

private theorem IndexTree.set_all {P : Clause → Prop} :
    ∀ (t : IndexTree), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold IndexTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩

def load (t : IndexTree) (id : Nat) (cs : List Clause) : IndexTree :=
  match cs with
  | [] => t
  | c :: rest => load (t.set id c) (id + 1) rest

private theorem load_all {a : Nat → Bool} :
    ∀ (cs : List Clause) (t : IndexTree) (id : Nat),
      t.All (Sat a) → (∀ c ∈ cs, Sat a c) → (load t id cs).All (Sat a)
  | [], _, _, ht, _ => ht
  | c :: rest, t, id, ht, hcs =>
    load_all rest (t.set id c) (id + 1) (t.set_all ht id c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

def execute (t : IndexTree) (id : Nat) (steps : List Step) : IndexTree :=
  match steps with
  | [] => t
  | (l, r, v) :: rest => execute (t.set id (resolvent v (t.get l) (t.get r))) (id + 1) rest

private theorem execute_all {a : Nat → Bool} :
    ∀ (steps : List Step) (t : IndexTree) (id : Nat),
      t.All (Sat a) → (execute t id steps).All (Sat a)
  | [], _, _, ht => ht
  | (l,r,v) :: rest, t, id, ht =>
    execute_all rest (t.set id _) (id + 1)
      (t.set_all ht id _ (resolution a v _ _ (t.get_all ht l) (t.get_all ht r)))

private def base : Clause := (1, 1)

private theorem base_sat (a : Nat → Bool) : Sat a base := by
  cases h : a 0
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩
  · exact ⟨0, Or.inl ⟨rfl, h⟩⟩

def verify (depth : Nat) (cs : List Clause) (steps : List Step) (last : Nat) : Bool :=
  let t := load (IndexTree.make base depth) 0 cs
  (execute t cs.length steps).get last == (0, 0)

theorem verify_sound (a : Nat → Bool) (depth : Nat) (cs : List Clause)
    (steps : List Step) (last : Nat) (hc : ∀ c ∈ cs, Sat a c)
    (h : verify depth cs steps last = true) : False := by
  let t := load (IndexTree.make base depth) 0 cs
  have ht := load_all cs (IndexTree.make base depth) 0 (IndexTree.make_all (base_sat a) depth) hc
  have ex := (execute t cs.length steps).get_all (execute_all steps t cs.length ht) last
  have eq : (execute t cs.length steps).get last = (0, 0) := beq_iff_eq.mp h
  rw [eq] at ex
  obtain ⟨v, h | h⟩ := ex <;> simp at h

end OMA.Ramsey38.Resolution

namespace OMA.Ramsey38.Resolution

open Finset SimpleGraph

def edgeVariable (i j : Fin 21) : Nat := i.val * 21 + j.val

def adjacency (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] (t : Nat) : Bool :=
  decide (G.Adj (Fin.ofNat 21 (t / 21)) (Fin.ofNat 21 (t % 21)))

theorem adjacency_var (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] (i j : Fin 21) :
    adjacency G (edgeVariable i j) = decide (G.Adj i j) := by
  have hi : Fin.ofNat 21 ((i.val * 21 + j.val) / 21) = i := by
    apply Fin.ext
    change ((i.val * 21 + j.val) / 21) % 21 = i.val
    omega
  have hj : Fin.ofNat 21 ((i.val * 21 + j.val) % 21) = j := by
    apply Fin.ext
    change ((i.val * 21 + j.val) % 21) % 21 = j.val
    omega
  simp only [adjacency, edgeVariable, hi, hj]

inductive GraphClause where
  | triangle (i j k : Fin 21)
  | hall (vertices : Finset (Fin 21)) (mask : Nat)

def GraphClause.interpret : GraphClause → Clause
  | .triangle i j k => (0, bit (edgeVariable i j) ||| bit (edgeVariable i k) ||| bit (edgeVariable j k))
  | .hall _ mask => (mask, 0)

def GraphClause.valid (P : Fin 21 → Finset (Fin 7)) : GraphClause → Prop
  | .triangle _ _ _ => True
  | .hall S mask => (S.biUnion P).card < S.card ∧
      ∀ i j : S, i.val < j.val → Disjoint (P i) (P j) → mask.testBit (edgeVariable i j) = true

instance (P : Fin 21 → Finset (Fin 7)) (c : GraphClause) : Decidable (c.valid P) := by
  cases c <;> unfold GraphClause.valid <;> infer_instance

private theorem no_independent_has_edge (G : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (noInd : ¬ Gᶜ.IsClique S) : ∃ i j : S, i.val < j.val ∧ G.Adj i j := by
  classical
  by_contra! noEdge
  apply noInd
  intro i hi j hj hne
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact noEdge ⟨i, hi⟩ ⟨j, hj⟩ hlt
  · exact fun e => noEdge ⟨j, hj⟩ ⟨i, hi⟩ hgt e.symm

theorem GraphClause.sound (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (P : Fin 21 → Finset (Fin 7)) (c : GraphClause)
    (tri : G.CliqueFree 3) (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ J : Finset (Fin 21), Gᶜ.IsClique J → J.card ≤ (J.biUnion P).card)
    (hc : c.valid P) : Sat (adjacency G) c.interpret := by
  cases c with
  | triangle i j k =>
    by_cases eij : G.Adj i j
    · by_cases eik : G.Adj i k
      · have ejk : ¬ G.Adj j k := fun e =>
          G.isIndepSet_neighborSet_of_triangleFree tri i eij eik e.ne e
        exact ⟨edgeVariable j k, Or.inr ⟨by simp [interpret, Nat.testBit_or, testBit_bit],
          (adjacency_var G j k).trans (decide_eq_false ejk)⟩⟩
      · exact ⟨edgeVariable i k, Or.inr ⟨by simp [interpret, Nat.testBit_or, testBit_bit],
          (adjacency_var G i k).trans (decide_eq_false eik)⟩⟩
    · exact ⟨edgeVariable i j, Or.inr ⟨by simp [interpret, Nat.testBit_or, testBit_bit],
        (adjacency_var G i j).trans (decide_eq_false eij)⟩⟩
  | hall S mask =>
    have hc' : (S.biUnion P).card < S.card ∧
        ∀ i j : S, i.val < j.val → Disjoint (P i) (P j) → mask.testBit (edgeVariable i j) = true := hc
    obtain ⟨i, j, hlt, e⟩ := no_independent_has_edge G S (fun h => (Nat.not_le_of_gt hc'.1) (hall S h))
    exact ⟨edgeVariable i j, Or.inl ⟨hc'.2 i j hlt (dis i j e),
      (adjacency_var G i j).trans (decide_eq_true e)⟩⟩

def checkInputs (P : Fin 21 → Finset (Fin 7)) (clauses : List GraphClause) : Bool :=
  clauses.all (fun c => decide (c.valid P))

theorem graph_unsat (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ J : Finset (Fin 21), Gᶜ.IsClique J → J.card ≤ (J.biUnion P).card)
    (depth : Nat) (clauses : List GraphClause) (steps : List Step) (last : Nat)
    (hc : checkInputs P clauses = true)
    (h : verify depth (clauses.map GraphClause.interpret) steps last = true) : False := by
  classical
  apply verify_sound (adjacency G) depth _ steps last _ h
  intro c hmem
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmem
  exact row.sound G P tri dis hall
    (of_decide_eq_true (List.all_eq_true.mp hc row hrow))

end OMA.Ramsey38.Resolution

namespace OMA.Ramsey38.Profile

open Finset SimpleGraph
open scoped BigOperators

def pairUniverse : Finset (Finset (Fin 7)) := (Finset.univ : Finset (Fin 7)).powersetCard 2
def pairRows (P : Fin 21 → Finset (Fin 7)) : Finset (Fin 21) :=
  Finset.univ.filter (fun i => (P i).card = 2)

theorem pairUniverse_card : pairUniverse.card = 21 := by decide +kernel

theorem pairUniverse_mem (S : Finset (Fin 7)) :
    S ∈ pairUniverse ↔ S.card = 2 := by
  simp [pairUniverse, Finset.mem_powersetCard]

theorem pairRows_mem (P : Fin 21 → Finset (Fin 7)) (i : Fin 21) :
    i ∈ pairRows P ↔ (P i).card = 2 := by
  simp [pairRows]

theorem pair_image_subset (P : Fin 21 → Finset (Fin 7)) :
    (pairRows P).image P ⊆ pairUniverse := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
  exact (pairUniverse_mem _).mpr ((pairRows_mem P i).mp hi)

theorem permutation_extension {n : Nat} (f : Fin n → Fin 7)
    (hf : Function.Injective f) (bound : n ≤ 7) :
    ∃ σ : Equiv.Perm (Fin 7), ∀ i, σ (f i) = Fin.castLE bound i := by
  exact Equiv.Perm.exists_extending_pair f (Fin.castLE bound) hf
    (fun _ _ e => Fin.ext (congrArg (fun x : Fin 7 => x.val) e))

def missingQuad : Finset (Finset (Fin 7)) := {{0,1}}
def missingTriples (apart : Bool) : Finset (Finset (Fin 7)) :=
  if apart then {{0,1}, {2,3}} else {{0,1}, {0,2}}

theorem normalize_one (Q : Finset (Fin 7)) (hq : Q.card = 2) :
    ∃ σ : Equiv.Perm (Fin 7), Q.map σ.toEmbedding = {0,1} := by
  obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp hq
  have inj : Function.Injective (![a,b] : Fin 2 → Fin 7) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨σ, hσ⟩ := permutation_extension ![a,b] inj (by decide : 2 ≤ 7)
  have ha : σ a = 0 := hσ 0
  have hb : σ b = 1 := hσ 1
  exact ⟨σ, by simp [ha, hb]⟩

theorem normalize_two (Q R : Finset (Fin 7))
    (hq : Q.card = 2) (hr : R.card = 2) (ne : Q ≠ R) :
    ∃ apart : Bool, ∃ σ : Equiv.Perm (Fin 7),
      ({Q, R} : Finset (Finset (Fin 7))).image (fun x => x.map σ.toEmbedding) =
        missingTriples apart := by
  classical
  by_cases h : Disjoint Q R
  · obtain ⟨a,b,nab,rfl⟩ := card_eq_two.mp hq
    obtain ⟨c,d,ncd,rfl⟩ := card_eq_two.mp hr
    have cross (x : Fin 7) (hx : x ∈ ({a,b} : Finset (Fin 7)))
        (y : Fin 7) (hy : y ∈ ({c,d} : Finset (Fin 7))) : x ≠ y :=
      fun e => Finset.disjoint_left.mp h hx (e.symm ▸ hy)
    have nac : a ≠ c := cross a (by simp) c (by simp)
    have nad : a ≠ d := cross a (by simp) d (by simp)
    have nbc : b ≠ c := cross b (by simp) c (by simp)
    have nbd : b ≠ d := cross b (by simp) d (by simp)
    have inj : Function.Injective (![a,b,c,d] : Fin 4 → Fin 7) := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨σ, hσ⟩ := permutation_extension ![a,b,c,d] inj (by decide : 4 ≤ 7)
    have ha : σ a = 0 := hσ 0
    have hb : σ b = 1 := hσ 1
    have hc : σ c = 2 := hσ 2
    have hd : σ d = 3 := hσ 3
    exact ⟨true, σ, by simp [missingTriples, ha, hb, hc, hd]⟩
  · obtain ⟨a, haq, har⟩ := Finset.not_disjoint_iff.mp h
    have qc : (Q.erase a).card = 1 := by rw [card_erase_of_mem haq, hq]
    have rc : (R.erase a).card = 1 := by rw [card_erase_of_mem har, hr]
    obtain ⟨b, hb⟩ := card_eq_one.mp qc
    obtain ⟨c, hc⟩ := card_eq_one.mp rc
    have eqQ : Q = {a,b} := (insert_erase haq).symm.trans (congrArg (insert a) hb)
    have eqR : R = {a,c} := (insert_erase har).symm.trans (congrArg (insert a) hc)
    have nab : a ≠ b := fun eq => (notMem_erase a Q) (by rw [hb, eq]; simp)
    have nac : a ≠ c := fun eq => (notMem_erase a R) (by rw [hc, eq]; simp)
    have nbc : b ≠ c := fun e => ne (eqQ.trans (e.symm ▸ eqR.symm))
    have inj : Function.Injective (![a,b,c] : Fin 3 → Fin 7) := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨σ, hσ⟩ := permutation_extension ![a,b,c] inj (by decide : 3 ≤ 7)
    have ha : σ a = 0 := hσ 0
    have hb : σ b = 1 := hσ 1
    have hc : σ c = 2 := hσ 2
    exact ⟨false, σ, by simp [eqQ, eqR, missingTriples, ha, hb, hc]⟩


theorem remap_pairs (P : Fin 21 → Finset (Fin 7))
    (σ : Equiv.Perm (Fin 7)) (M : Finset (Finset (Fin 7)))
    (h : (pairRows P).image P = pairUniverse \ M) :
    (pairRows (fun i => (P i).map σ.toEmbedding)).image (fun i => (P i).map σ.toEmbedding) =
      pairUniverse \ M.image (fun s => s.map σ.toEmbedding) := by
  let f := σ.finsetCongr
  have fU : pairUniverse.image f = pairUniverse := by
    ext u
    constructor
    · intro hu
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      simpa [f, pairUniverse_mem] using (pairUniverse_mem _).mp hp
    · intro hu
      refine mem_image.mpr ⟨f.symm u, ?_, f.apply_symm_apply u⟩
      simpa [f, pairUniverse_mem] using (pairUniverse_mem _).mp hu
  have rows : pairRows (fun i => (P i).map σ.toEmbedding) = pairRows P := by
    ext i
    simp [pairRows_mem]
  rw [rows]
  change (pairRows P).image (f ∘ P) = pairUniverse \ M.image f
  rw [← image_image, h, image_sdiff _ _ f.injective, fU]

theorem match_rows
    (V Q : Fin 21 → Finset (Fin 7)) (S : Finset (Finset (Fin 7)))
    (vpairs : (pairRows V).image V = S)
    (qpairs : ∀ i, i ∈ pairRows Q → Q i ∈ S)
    (qinj : Set.InjOn Q ↑(pairRows Q))
    (extras : Fin 21 → Fin 21)
    (agreeE : ∀ i, i ∉ pairRows Q → V (extras i) = Q i)
    (extraInj : ∀ i j, i ∉ pairRows Q → j ∉ pairRows Q → extras i = extras j → i = j) :
    ∃ g : Fin 21 ↪ Fin 21, ∀ i, V (g i) = Q i := by
  classical
  have agreeP (i : Fin 21) (hi : i ∈ pairRows Q) : ∃ j, V j = Q i := by
    obtain ⟨j, -, e⟩ := mem_image.mp (vpairs.symm ▸ qpairs i hi)
    exact ⟨j,e⟩
  let g (i : Fin 21) := if hi : i ∈ pairRows Q then (agreeP i hi).choose else extras i
  have rowAgreement (i : Fin 21) : V (g i) = Q i := by
    by_cases hi : i ∈ pairRows Q
    · simpa only [g, dif_pos hi] using (agreeP i hi).choose_spec
    · simpa only [g, dif_neg hi] using agreeE i hi
  refine ⟨⟨g, ?_⟩, rowAgreement⟩
  intro i j h
  have eqV := congrArg V h
  rw [rowAgreement, rowAgreement] at eqV
  have hm : i ∈ pairRows Q ↔ j ∈ pairRows Q := by simp [pairRows_mem, eqV]
  by_cases hi : i ∈ pairRows Q
  · exact qinj hi (hm.mp hi) eqV
  · have hj := mt hm.mpr hi
    exact extraInj i j hi hj (by simpa only [g, dif_neg hi, dif_neg hj] using h)


theorem missing_data (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (count : 18 ≤ (pairRows P).card) :
    ∃ M : Finset (Finset (Fin 7)), M ⊆ pairUniverse ∧
      M.card = 21 - (pairRows P).card ∧ (pairRows P).image P = pairUniverse \ M := by
  have hi : Set.InjOn P ↑(pairRows P) := by
    intro i hi j hj e
    exact UniformSupports.pair_injective G P count dis hall
      ((pairRows_mem P i).mp hi) ((pairRows_mem P j).mp hj) e
  have sub := pair_image_subset P
  refine ⟨pairUniverse \ (pairRows P).image P, sdiff_subset, ?_, (Finset.sdiff_sdiff_eq_self sub).symm⟩
  rw [card_sdiff_of_subset sub, pairUniverse_card, card_image_of_injOn hi]


end OMA.Ramsey38.Profile

/-! Check the normalized support profiles for the fixed excess 99.
The pair multigraph and the multiset of larger supports determine a profile.
Each clause is derived solely from triangle-freeness or a Hall inequality.
The generated inputs and certificate are verified by the kernel. -/

namespace OMA.Ramsey38.Excess99

open Finset SimpleGraph
open OMA.Ramsey38.Resolution

private def decodeSteps : Nat → Nat → List Step
  | 0, _ => []
  | n + 1, data =>
    (data % 65536, (data / 65536) % 65536, (data / 4294967296) % 4096) ::
      decodeSteps n (data / 17592186044416)

def case0Supports : Fin 21 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4, 5, 6}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

private def case0Inputs : List GraphClause := [
  GraphClause.triangle 1 4 14,
  GraphClause.triangle 1 4 19,
  GraphClause.triangle 1 4 20,
  GraphClause.triangle 1 7 13,
  GraphClause.triangle 1 7 18,
  GraphClause.triangle 1 7 20,
  GraphClause.triangle 1 9 11,
  GraphClause.triangle 1 9 16,
  GraphClause.triangle 1 9 20,
  GraphClause.triangle 1 11 18,
  GraphClause.triangle 1 11 19,
  GraphClause.triangle 1 13 16,
  GraphClause.triangle 1 13 19,
  GraphClause.triangle 1 14 16,
  GraphClause.triangle 1 14 18,
  GraphClause.triangle 2 3 14,
  GraphClause.triangle 2 3 19,
  GraphClause.triangle 2 3 20,
  GraphClause.triangle 2 6 13,
  GraphClause.triangle 2 6 18,
  GraphClause.triangle 2 6 20,
  GraphClause.triangle 2 9 10,
  GraphClause.triangle 2 9 15,
  GraphClause.triangle 2 9 20,
  GraphClause.triangle 2 10 18,
  GraphClause.triangle 2 10 19,
  GraphClause.triangle 2 13 15,
  GraphClause.triangle 2 13 19,
  GraphClause.triangle 2 14 15,
  GraphClause.triangle 2 14 18,
  GraphClause.triangle 3 7 12,
  GraphClause.triangle 3 7 17,
  GraphClause.triangle 3 7 20,
  GraphClause.triangle 3 8 11,
  GraphClause.triangle 3 8 16,
  GraphClause.triangle 3 8 20,
  GraphClause.triangle 3 11 17,
  GraphClause.triangle 3 11 19,
  GraphClause.triangle 3 12 16,
  GraphClause.triangle 3 12 19,
  GraphClause.triangle 3 14 16,
  GraphClause.triangle 3 14 17,
  GraphClause.triangle 4 6 12,
  GraphClause.triangle 4 6 17,
  GraphClause.triangle 4 6 20,
  GraphClause.triangle 4 8 10,
  GraphClause.triangle 4 8 15,
  GraphClause.triangle 4 8 20,
  GraphClause.triangle 4 10 17,
  GraphClause.triangle 4 10 19,
  GraphClause.triangle 4 12 15,
  GraphClause.triangle 4 12 19,
  GraphClause.triangle 4 14 15,
  GraphClause.triangle 4 14 17,
  GraphClause.triangle 5 6 11,
  GraphClause.triangle 5 6 16,
  GraphClause.triangle 5 6 20,
  GraphClause.triangle 5 7 10,
  GraphClause.triangle 5 7 15,
  GraphClause.triangle 5 7 20,
  GraphClause.triangle 5 10 16,
  GraphClause.triangle 5 10 19,
  GraphClause.triangle 5 11 15,
  GraphClause.triangle 5 11 19,
  GraphClause.triangle 5 14 15,
  GraphClause.triangle 5 14 16,
  GraphClause.triangle 6 11 17,
  GraphClause.triangle 6 11 18,
  GraphClause.triangle 6 12 16,
  GraphClause.triangle 6 12 18,
  GraphClause.triangle 6 13 16,
  GraphClause.triangle 6 13 17,
  GraphClause.triangle 7 10 17,
  GraphClause.triangle 7 10 18,
  GraphClause.triangle 7 12 15,
  GraphClause.triangle 7 12 18,
  GraphClause.triangle 7 13 15,
  GraphClause.triangle 7 13 17,
  GraphClause.triangle 8 10 16,
  GraphClause.triangle 8 10 18,
  GraphClause.triangle 8 11 15,
  GraphClause.triangle 8 11 18,
  GraphClause.triangle 8 13 15,
  GraphClause.triangle 8 13 16,
  GraphClause.triangle 9 10 16,
  GraphClause.triangle 9 10 17,
  GraphClause.triangle 9 11 15,
  GraphClause.triangle 9 11 17,
  GraphClause.triangle 9 12 15,
  GraphClause.triangle 9 12 16,
  GraphClause.hall {1, 2, 3, 4, 5} 0x200002000000,
  GraphClause.hall {1, 2, 6, 7, 8} 0x1000010000000,
  GraphClause.hall {1, 2, 10, 11, 12} 0x10000100000000,
  GraphClause.hall {1, 2, 15, 16, 17} 0x200002000000000,
  GraphClause.hall {1, 3, 5, 6, 8} 0x8000000000800000000000000000,
  GraphClause.hall {1, 3, 5, 6, 9} 0x8000000000000000000040000000,
  GraphClause.hall {1, 3, 5, 8, 9} 0x800000000040000000,
  GraphClause.hall {1, 3, 5, 10, 12} 0x80000000008000000000000000000,
  GraphClause.hall {1, 3, 5, 10, 13} 0x80000000000000000000400000000,
  GraphClause.hall {1, 3, 5, 12, 13} 0x8000000000400000000,
  GraphClause.hall {1, 3, 5, 15, 17} 0x1000000000100000000000000000000,
  GraphClause.hall {1, 3, 5, 15, 18} 0x1000000000000000000008000000000,
  GraphClause.hall {1, 3, 5, 17, 18} 0x100000000008000000000,
  GraphClause.hall {1, 6, 8, 10, 12} 0x400000000040000000000000000000000000000000000,
  GraphClause.hall {1, 6, 8, 10, 14} 0x400000000000000000000000000000000000800000000,
  GraphClause.hall {1, 6, 8, 12, 14} 0x40000000000000000000000000800000000,
  GraphClause.hall {1, 6, 8, 15, 17} 0x8000000000800000000000000000000000000000000000,
  GraphClause.hall {1, 6, 8, 15, 19} 0x8000000000000000000000000000000000010000000000,
  GraphClause.hall {1, 6, 8, 17, 19} 0x800000000000000000000000010000000000,
  GraphClause.hall {1, 10, 12, 15, 17} 0x8000000000800000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {1, 10, 12, 15, 20} 0x8000000000000000000000000000000000000000000000000000000020000000000,
  GraphClause.hall {1, 10, 12, 17, 20} 0x800000000000000000000000000000000000000000000020000000000,
  GraphClause.hall {2, 4, 5, 7, 8} 0x10000100000000000000000000000,
  GraphClause.hall {2, 4, 5, 7, 9} 0x10000000000000008000000000000,
  GraphClause.hall {2, 4, 5, 8, 9} 0x100000000008000000000000,
  GraphClause.hall {2, 4, 5, 11, 12} 0x100001000000000000000000000000,
  GraphClause.hall {2, 4, 5, 11, 13} 0x100000000000000080000000000000,
  GraphClause.hall {2, 4, 5, 12, 13} 0x1000000000080000000000000,
  GraphClause.hall {2, 4, 5, 16, 17} 0x2000020000000000000000000000000,
  GraphClause.hall {2, 4, 5, 16, 18} 0x2000000000000001000000000000000,
  GraphClause.hall {2, 4, 5, 17, 18} 0x20000000001000000000000000,
  GraphClause.hall {2, 7, 8, 11, 12} 0x800008000000000000000000000000000000000000000,
  GraphClause.hall {2, 7, 8, 11, 14} 0x800000000000000000000000000000100000000000000,
  GraphClause.hall {2, 7, 8, 12, 14} 0x8000000000000000000000000100000000000000,
  GraphClause.hall {2, 7, 8, 16, 17} 0x10000100000000000000000000000000000000000000000,
  GraphClause.hall {2, 7, 8, 16, 19} 0x10000000000000000000000000000002000000000000000,
  GraphClause.hall {2, 7, 8, 17, 19} 0x100000000000000000000000002000000000000000,
  GraphClause.hall {2, 11, 12, 16, 17} 0x10000100000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {2, 11, 12, 16, 20} 0x10000000000000000000000000000000000000000000000000004000000000000000,
  GraphClause.hall {2, 11, 12, 17, 20} 0x100000000000000000000000000000000000000000000004000000000000000,
  GraphClause.hall {3, 4, 6, 7, 9} 0x40000400000000000000000,
  GraphClause.hall {3, 4, 10, 11, 13} 0x400004000000000000000000,
  GraphClause.hall {3, 4, 15, 16, 18} 0x8000080000000000000000000,
  GraphClause.hall {3, 6, 9, 10, 13} 0x80000000000000080000000000000000000000000000000000,
  GraphClause.hall {3, 6, 9, 10, 14} 0x80000000000000000000000000000020000000000000000000,
  GraphClause.hall {3, 6, 9, 13, 14} 0x80000000000000020000000000000000000,
  GraphClause.hall {3, 6, 9, 15, 18} 0x1000000000000001000000000000000000000000000000000000,
  GraphClause.hall {3, 6, 9, 15, 19} 0x1000000000000000000000000000000400000000000000000000,
  GraphClause.hall {3, 6, 9, 18, 19} 0x1000000000000000400000000000000000000,
  GraphClause.hall {3, 10, 13, 15, 18} 0x1000000000000001000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {3, 10, 13, 15, 20} 0x1000000000000000000000000000000000000000000000000000800000000000000000000,
  GraphClause.hall {3, 10, 13, 18, 20} 0x1000000000000000000000000000000000000800000000000000000000,
  GraphClause.hall {4, 7, 9, 11, 13} 0x100000000010000000000000000000000000000000000000000,
  GraphClause.hall {4, 7, 9, 11, 14} 0x100000000000000000000000004000000000000000000000000,
  GraphClause.hall {4, 7, 9, 13, 14} 0x10000000000000004000000000000000000000000,
  GraphClause.hall {4, 7, 9, 16, 18} 0x2000000000200000000000000000000000000000000000000000,
  GraphClause.hall {4, 7, 9, 16, 19} 0x2000000000000000000000000080000000000000000000000000,
  GraphClause.hall {4, 7, 9, 18, 19} 0x200000000000000080000000000000000000000000,
  GraphClause.hall {4, 11, 13, 16, 18} 0x2000000000200000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {4, 11, 13, 16, 20} 0x2000000000000000000000000000000000000000000000100000000000000000000000000,
  GraphClause.hall {4, 11, 13, 18, 20} 0x200000000000000000000000000000000000100000000000000000000000000,
  GraphClause.hall {5, 8, 9, 12, 13} 0x200002000000000000000000000000000000000000000000000,
  GraphClause.hall {5, 8, 9, 12, 14} 0x200000000000000000000800000000000000000000000000000,
  GraphClause.hall {5, 8, 9, 13, 14} 0x2000000000000000800000000000000000000000000000,
  GraphClause.hall {5, 8, 9, 17, 18} 0x4000040000000000000000000000000000000000000000000000,
  GraphClause.hall {5, 8, 9, 17, 19} 0x4000000000000000000010000000000000000000000000000000,
  GraphClause.hall {5, 8, 9, 18, 19} 0x40000000000000010000000000000000000000000000000,
  GraphClause.hall {5, 12, 13, 17, 18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {5, 12, 13, 17, 20} 0x4000000000000000000000000000000000000000020000000000000000000000000000000,
  GraphClause.hall {5, 12, 13, 18, 20} 0x40000000000000000000000000000000000020000000000000000000000000000000,
  GraphClause.hall {6, 7, 10, 11, 14} 0x2000020000000000000000000000000000000000,
  GraphClause.hall {6, 7, 15, 16, 19} 0x40000400000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 15, 19} 0x200000000000000000002000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 15, 20} 0x200000000000000000000000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 19, 20} 0x2000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 16, 19} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 16, 20} 0x400000000000000000000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 19, 20} 0x400000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 17, 19} 0x800000000080000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 17, 20} 0x800000000000000000000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 19, 20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {9, 13, 14, 18, 19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {9, 13, 14, 18, 20} 0x1000000000000000000000000020000000000000000000000000000000000000000000000000000,
  GraphClause.hall {9, 13, 14, 19, 20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
  GraphClause.hall {10, 11, 15, 16, 20} 0x40000400000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 1, 2, 3, 5, 8, 12, 17} 0x108800000200000000000,
  GraphClause.hall {0, 1, 2, 5, 7, 8, 12, 17} 0x108000000000010000000000000000000010000000,
  GraphClause.hall {0, 1, 2, 5, 8, 11, 12, 17} 0x100000000000000000800000000000000100000000000000000000100000000,
  GraphClause.hall {0, 1, 2, 5, 8, 12, 14, 17} 0x800000000000000000000000000000000000000000000000800000000000000100000800000000,
  GraphClause.hall {0, 1, 2, 5, 8, 12, 15, 17} 0x8000000000000000000008000000000000001000000000000000200000000000000,
  GraphClause.hall {0, 1, 10, 11, 12, 13, 14, 20} 0x20d00000000,
  GraphClause.hall {0, 2, 6, 7, 8, 9, 14, 19} 0x2109000000000000,
  GraphClause.hall {0, 2, 10, 11, 12, 13, 14, 20} 0x4190000000000000,
  GraphClause.hall {0, 2, 15, 16, 17, 18, 19, 20} 0x7200000000000000,
  GraphClause.hall {0, 3, 4, 5, 7, 9, 13, 18} 0x210000000000010000000000400000000000000000,
  GraphClause.hall {0, 3, 4, 5, 9, 13, 14, 18} 0x1000000000000000000000000000000000000000000000000800004000020000000000000000000,
  GraphClause.hall {0, 3, 4, 5, 9, 13, 15, 18} 0x1000000000000000000001000000000000000000001000008000000000000000000000000,
  GraphClause.hall {0, 3, 4, 5, 9, 13, 18, 19} 0x10000000000000000000000000000000000000000010000080000400000000000000000000,
  GraphClause.hall {0, 3, 15, 16, 17, 18, 19, 20} 0xd80000000000000000000,
  GraphClause.hall {0, 4, 6, 7, 8, 9, 14, 19} 0x84140000000000000000000000,
  GraphClause.hall {0, 5, 6, 7, 8, 9, 14, 19} 0x10818000000000000000000000000000,
  GraphClause.hall {0, 5, 10, 11, 12, 13, 14, 20} 0x20980000000000000000000000000000,
  GraphClause.hall {0, 6, 7, 8, 9, 14, 15, 19} 0x200000000000000000000000001000008000040000000000000000000000000000000000000000,
  GraphClause.hall {0, 6, 7, 8, 9, 14, 16, 19} 0x400000000000000000000000002000010000000000400000000000000000000000000000000000,
  GraphClause.hall {0, 6, 10, 11, 12, 13, 14, 20} 0x40e0000000000000000000000000000000000,
  GraphClause.hall {0, 6, 15, 16, 17, 18, 19, 20} 0x5c00000000000000000000000000000000000,
  GraphClause.hall {0, 7, 15, 16, 17, 18, 19, 20} 0xb40000000000000000000000000000000000000000,
  GraphClause.hall {0, 10, 11, 12, 13, 14, 15, 20} 0x200001000008000040000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 10, 15, 16, 17, 18, 19, 20} 0x3c00000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 11, 15, 16, 17, 18, 19, 20} 0x740000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 14, 15, 16, 17, 18, 19, 20} 0x1e00000000000000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {1, 2, 3, 5, 11, 12} 0x10000000000c000000200100000000,
  GraphClause.hall {1, 2, 4, 5, 10, 12} 0x80001400000000010000002000000,
  GraphClause.hall {1, 2, 4, 5, 15, 17} 0x1000028000000000200000002000000,
  GraphClause.hall {1, 2, 10, 12, 16, 17} 0x10000000000c00000000000000000000000000000000000000000010002000000000,
  GraphClause.hall {1, 3, 5, 9, 18, 19} 0x10000000000400000000018040000000,
  GraphClause.hall {1, 4, 6, 7, 8, 9} 0x140000000000000052000000,
  GraphClause.hall {1, 6, 7, 8, 16, 19} 0x10000000000400000000000000000000000012010000000,
  GraphClause.hall {1, 6, 8, 10, 15, 20} 0x108400000004000000000000000000000000020000000000,
  GraphClause.hall {1, 7, 10, 11, 12, 14} 0xa000000000000000000000000000000910000000,
  GraphClause.hall {1, 8, 12, 14, 15, 17} 0xa00000000008000000000000000000008000000000000000000000000000000000000800000000,
  GraphClause.hall {2, 3, 4, 5, 15, 18} 0x1000008000000001200200000000000,
  GraphClause.hall {2, 3, 10, 11, 12, 13} 0xc000090200000000000,
  GraphClause.hall {2, 6, 7, 8, 10, 14} 0x400002000000000000000000000000111000000000000,
  GraphClause.hall {2, 6, 7, 8, 15, 19} 0x8000040000000000000000000000002201000000000000,
  GraphClause.hall {2, 6, 10, 11, 12, 14} 0x60000000000000000000111000000000000,
  GraphClause.hall {2, 7, 11, 14, 16, 17} 0xc00000000000000100000000000000000000100000000000000000000000000100000000000000,
  GraphClause.hall {2, 9, 16, 17, 18, 19} 0x6000000000000000000000000000000000003008000000000000,
  GraphClause.hall {2, 13, 16, 17, 18, 20} 0x6000000000000000000000000000000000000000000000000000000005080000000000000,
  GraphClause.hall {3, 4, 7, 9, 10, 13} 0x80000000012000000000000000400000400000000000000000,
  GraphClause.hall {3, 4, 11, 13, 15, 18} 0x1000000000240000000000000000000000000000000000008000004000000000000000000,
  GraphClause.hall {3, 5, 8, 9, 15, 18} 0x1000048000000000000001000000000000800000000000000000,
  GraphClause.hall {3, 6, 10, 14, 15, 18} 0x1200000000000000000001000000000000000000001000000000000000020000000000000000000,
  GraphClause.hall {3, 7, 10, 11, 13, 14} 0x12000000000000000000024400000000000000000,
  GraphClause.hall {3, 9, 13, 14, 15, 18} 0x1200001000000000000000000001000000000000000000000000000000020000000000000000000,
  GraphClause.hall {3, 11, 15, 16, 18, 20} 0x240000000000000000000000000000000000000000884000000000000000000,
  GraphClause.hall {4, 5, 7, 9, 17, 18} 0x4000000000300000000000010020000000000000000000000000,
  GraphClause.hall {4, 6, 7, 9, 10, 14} 0x80000000002000000000000004440000000000000000000000,
  GraphClause.hall {4, 10, 11, 13, 15, 20} 0x1000000000040000000000000000000000000000000000108400000000000000000000000,
  GraphClause.hall {5, 6, 8, 9, 15, 19} 0x1000008000000000000011008000000000000000000000000000,
  GraphClause.hall {5, 8, 12, 14, 17, 18} 0x1800000000040000000000000000000040000000000000000800000000000000000000000000000,
  GraphClause.hall {5, 10, 12, 13, 15, 20} 0x1000008000000000000000000000000000000000021080000000000000000000000000000,
  GraphClause.hall {6, 10, 12, 14, 17, 20} 0x800000000000000000000800000000000000000004840000000000000000000000000000000000]

set_option maxRecDepth 12000 in
private def case0Proof : List Step := [
  decodeSteps 15 0x29000800f60e300f5006f0a000f4008e06200f3008f137003500f210f00f100a804b002700f007300ef006102200ee006301c000300ed07c003d00ec03000eb005b0ce00ea009b08b001200e90c700550085,
  decodeSteps 15 0x23000d010505300200104060003301030b2010200680e40101008d073010000ca07c003d00ff0ba004f009c135004000fd0e500fc00a2034001900fb02000fa005c124001b00f90d100f800ad0c8000600f7,
  decodeSteps 15 0xc9005801140b501130097039001a01120b7005201110250110005d08f010f006a028010e006b0cd0007010d0fa000a010c05a002b010b046010a008206701090092136010800a50a7010700a701900010106,
  decodeSteps 15 0x135004001230e5012200a2034001901210200120005c124001b011f0d1011e00ad0c80006011d0290008011c10b011b006e0e3011a006f0620119008f05e003001181370035011710f011600a80cc01150089,
  decodeSteps 15 0xbc013200a90900131008a0530130008c0470023012f06f012e005e07d0038012d10e012c009f08a0045012b023012a006901900000129027000e012802d0127005a0500126006603e001101250f800240081,
  decodeSteps 15 0x135004001410e5014000a2092013f00a30340019013e020013d005c124001b013c138013b00ab0d1013a00ad0c800060139029000801380e30137006f0620136008f05e003001351370035013404a01330083,
  decodeSteps 15 0xf600500150047014f005e0e2014e00ae04a0021014d073003c014c022014b006205e014a008301c00030149067003101480300147005b0cd0146009208b001201450c70054008505200fe014312001240142,
  decodeSteps 15 0x290008015f10b015e006e0a0015d008e079015c007603c015b0078038001d015a136004101590b30158007a09f0157007b0fa015600a5028000a01550a2004a01540b70153006b08e015200a106f00370151,
  decodeSteps 15 0x73016e00610a4016d007c07c003d016c0a0004d016b0c8016a008e0ce0057009b06501440168135004001670e5016600a2034001901650200164005c124001b0163138016200ab0d1016100ad0c800060160,
  decodeSteps 15 0x1360041017d0a2017c00a10fa017b00a5028000a017a070003a01790b70178006b05c017700700330176007103e00170175063002e017410c017300800f80172008104f017100840b80022017004b0026016f,
  decodeSteps 15 0xa5004b018c05e018b008306700310093135004001890e5018800a2092018700a3034001901860200185005c124001b01840d1018300ad06f0182005f0470181006007d00380180122017f009e08e0037017e,
  decodeSteps 15 0x79018a019b1350040019a0e5019900a2092019800a3124001b0197138019600ab06f0195005f0470194006007d0038019310e0192009f03c01910077038001d01900b3018f007a09f018e007b04a0021018d,
  decodeSteps 15 0x122004701aa02701a9006607d01a8009e01c000401a70f9000901a606f003801a504701a4005e01e01a3005f12101a20094025000701a1053002301a008e0046019f0b8019e00cf04f002200e101e0169019c,
  decodeSteps 15 0x8f01b9006c02d001001b804a002501b705e01b6008304b01b500d410f002701b4067003101b30cd01b200920a501b1009313701b000a80bc01af00aa0c7005401ae08b01ad008504d01ac0086050002901ab,
  decodeSteps 15 0x63002e01c809d003901c704f01c6008408901c500a010c002601c40f80042007f135004001c20e501c100a209201c000a3034001901bf02001be005c07401bd00740f6003e01bc0e201bb00ae028000a01ba,
  decodeSteps 15 0x22000301d707301d6006204b01d50063079003c01d406501d3007603c01d2007705a002b01d104601d0008209f001e01cf03801ce007b138001d01cd0d101cc00ac033001701cb07001ca007105c01c90072,
  decodeSteps 15 0x12201e6009e08b00470145135004001e40e501e300a209201e200a3034001901e102001e0005c07401df00740f6003e01de0e201dd00ae028000a01dc0b701db006b08f01da006c030001401d901c01d8005b,
  decodeSteps 15 0x7401f500740f6003e01f40e201f300ae028000a01f207c003f01f108f01f0006c030001401ef01c01ee005b0c801ed008e01e000601ec06f01eb005f02701ea00cd0a5000401e907d003801e80cd01e70091,
  decodeSteps 15 0x630032020404f0203008404b00260202073020100610220200006301c000301ff079003c01fe03001fd005b03c001300770a001e501fb135004001fa0e501f900a209201f800a3034001901f702001f6005c,
  decodeSteps 15 0xb80213007c08e021200a108a004402110b2004e0067074020f0074060020e00750f6003e020d0e2020c00ae07c003f020b0ce020a009b0900209008a10c020800800f8020700810c8005702060a00205008e,
  decodeSteps 15 0xe2022200ae028000a022107c003f022008f021f006c0ce021e009b10c021d00800f8021c00810890042021b0c80057021a0a00219008e09d021800a00e30217006d120021600c50a4004802150a2004c0214,
  decodeSteps 15 0x6f0231005f047023000600530023022f0890036022e0e4022d008d09d004900a005201c3022b03e01fc022a10b02100229135004002280e5022700a2034001902260200225005c074022400740f6003e0223,
  decodeSteps 15 0x7900410240065023f00760630032023e04f023d008404d0028023c0c7023b00860cd0054023a0a5023900910670238009210f00330237137023600a80bc023500aa062003502340c80233008f01e00060232,
  decodeSteps 15 0x2d0010024f0500024024e019024d005a027024c00660680002024b0f900090096135004002490e5024800a2034001902470200246005c07402450074060024400750f6003e02430e2024200ae136024100a5,
  decodeSteps 15 0x136025e00a50a7025d00a70790041025c065025b007603c025a00770e30259006d0290258006e01c0005025705e003002560300255005b04a025400830900013025303e001402520f8025100810520250008a,
  decodeSteps 15 0x23000e026d0b2026c0068067026b00930600033026a0e2004e0269074026800730f6003e00ae037019d02660fa022c026510b024a0264135004002630e5026200a2092026100a303400190260020025f005c,
  decodeSteps 15 0x1c027c005b0d10017027b138027a00ac124027900ad0a000030278028000c027708f0276006c0620275009005a002b0274137003502730460272008210f027100a8050001f0270027026f00660a50004026e,
  decodeSteps 15 0xe3028b006f0e2028a00ae09d004802890a2004a02880b2004e028708a02860067089028500a008e028400a10f80042028310c0044007f13500400281092028000a30b8027f007d0a4027e007e0300014027d,
  decodeSteps 15 0x138029a00ac124029900ad028000c02980b70297006b08f0296006c0790295007603c02940078038001d0293136004102920b30291007a09f0290007b0a7028f00a60290005028e0f60050028d10b028c006e,
  decodeSteps 15 0x3c001d02a90b202a8006807902a70077136004102a60e4004f02a505302a4008d0a7002000a6065028202a2135004002a109202a000a30b8029f007d0a4029e007e0300014029d01c029c005b0d10017029b,
  decodeSteps 15 0x9202b800a30a402b7007e0d1001702b613802b500ac07302b4006204b02b3006307c003d02b20ba02b1009c05a002c02b004602af008209f001e02ae050001f02ad02702ac006603802ab007b023000e02aa,
  decodeSteps 15 0xfa02c700a50a702c600a60f602c500ae029000502c4020000a02c3074003e02c20e302c1006f0f802c000b102302bf00b4027000e02be05e003002bd05002bc006604a00240083135004002ba0e502b900a2,
  decodeSteps 15 0x7c003d02d60ba02d5009c0f902d400960b3005102d309f02d2007903802d1007a03c001d02d0046001e02cf07902ce007706502cd007805a02cc008208f002b02cb0e2003c02ca136004102c902802c8006c,
  decodeSteps 15 0x9d004802e50f902e4009608902e300a0090004300de02202a302e106802bb02e0135004002df0e502de00a209202dd00a3030001402dc01c02db005b0d1001702da13802d900ac07302d8006204b02d70063,
  decodeSteps 15 0x138001d02f40a0004d02f30c802f2008e06202f100900d102f000ac020000602ef029000802ee137003502ed03402ec005c0e302eb006f0bc02ea00a913602e900c80e4001802e804d002802e7068002f02e6,
  decodeSteps 15 0x700303007105c03020072038030100b50a2003a030008e02ff00a1063002e02fe04f02fd0084047002202fc06f02fb005e01e02fa0060079003702f907d003802f806502f7007603c02f6007712202f5009e,
  decodeSteps 15 0x2d000f031210b005803110190310005a0e3030f006d0670001030e09d0048030d0cd030c0092089030b00a00f80042030a10c0059007f13500400308092030700a30b80306007d0a40305007e03000140304,
  decodeSteps 15 0x92032100a30b80320007d0a4031f007e0300014031e070031d0071038031c00b50a2003a031b08e031a00a108f0319006a0280318006b0cc031700c008b004603160b50053031504d031400870c903130097,
  decodeSteps 15 0x5a002c03300bc002f032f046032e008210f032d00aa050001f032c027032b00660a50004032a06703290093019000103280600033032702d0326005a0370325007505300110324120001a008c13500400322,
  decodeSteps 15 0x5a002c00ce03302e2033e0b70309033d1210323033c1350040033b092033a00a30a40339007e0300014033801c0337005b0700336007105c033500720a2003a03340280333006b039033200d606803310095,
  decodeSteps 15 0xe4034e008d089034d00a0052034c00bc0340018034b0fa0025034a08f004203490200348005c0b70347006a0280346006c0a7034500a70190001034401c000503430f90009034205c002e034106803400096,
  decodeSteps 15 0x27035d00660b30021035c04f0022035b038035a007a06303590084138001d03580d1035700ac10b0032035610f003303550e30354006d0290353006e0bc035200aa01e000803510530023035009d0048034f,
  decodeSteps 15 0xe3036c006d029036b006e01e0008036a09d0048036906f0368005f089003600a0135004003660e5036500a2092036400a30b80363007d0a40362007e0f80361008105e0031036004a035f00830500024035e,
  decodeSteps 15 0x5e0031037b04a037a00830b30021037909f037800790380377007a138001d03760d1037500ac074037400730f6003e03730e2037200ae0b2004e037108a0370006708e0044036f0a2036e00a110b004a036d,
  decodeSteps 15 0x520025038a0cc03890089053038800bc033001603870460020038605c0385007205a0384008208f002b03830b7002e006a06003670381135004003800e5037f00a20b8037e007d0a4037d007e10c037c0080,
  decodeSteps 15 0x135004003990e5039800a20b80397007d0f80396008105e0031039504a039400830500024039304f002203920630391008407903900077065038f0078039038e00b71360041038d0fa038c00a50a7038b00a6,
  decodeSteps 15 0x12203a8009e0a0004d03a70c803a6008e06203a500900ce005703a407c03a3009b073003d03a204b03a100610fa002503a010f0027039f136039e00a5137039d00a80650035039c0790041007603c0382039a,
  decodeSteps 15 0xcc03b7008909003b6008a08a004503b50f6005603b40b203b300670e2004e00ae135004003b10e503b000a209203af00a30a403ae007e0f803ad008105e003103ac04a03ab008306f03aa005e07d003803a9,
  decodeSteps 15 0x3c03c600da124000c03c5138001d00ab047039b03c305203b203c2135004003c109203c000a30b803bf007d0a403be007e06f03bd005e07d003803bc12203bb009e10e03ba009f0a0004d03b90c803b8008e,
  decodeSteps 15 0xce03d5009a07c03d4009c073003d03d30c8005703d202203d100620a003d0008e122004d03cf07d03ce009e06f003803cd01e03cc005f025000703cb03903ca005d037001a03c90b7005203c802803c7006b,
  decodeSteps 15 0xa403e4007e10c03e300800f803e200810cd03e100920c9005903e00b503df0097121005303de0f903dd009406803dc009505a002c03db04603da008209f001e03d90b303d8007903803d7007b0ba005103d6,
  decodeSteps 15 0x6203f3008f122004d03f207d03f1009e06f003803f004703ef005e0e403ee008b05303ed008c03c001803ec0bc002303eb06503ea0078137003500a9135004003e80e503e700a209203e600a30b803e5007d,
  decodeSteps 15 0x121005304020f9040100940680400009505a002c03ff04603fe0082050001f03fd02703fc0066020000903fb03403fa005c09f001e03f90b303f800790ba005103f70ce03f6009a0c8005703f50a003f4008e,
  decodeSteps 15 0xc80057041109f041000790a0040f008e10e004b040e122004d009d12003e9040c1350040040b092040a00a30b80409007d0a40408007e10c040700800f8040600810cd040500920c9005904040b504030097,
  decodeSteps 15 0xb80420007d0a4041f007e10c041e00800f8041d00810cd041c00920a5041b00930c90059041a0b504190097121005304180f9041700940730416006107c003d04150ce0414009b0ba0413009c0b300510412,
  decodeSteps 15 0xce042f009a0650030042e0c70055042d03c042c007804d042b00860e40018042a137002904290530428008d0bc002300a903d0267042603e033f042506703c4042404b040d0423135004004220e5042100a2,
  decodeSteps 15 0x50043e0064027043d0065046001f043c05a043b0082122004d043a07d0439009e068002c043806f003804370470436005e0f904350096020000904340340433005c04a002104320ba0051043105e04300083,
  decodeSteps 15 0xba0051044d05e044c008307c044b009c029044a006f0d100080449138044800ac023000e04470b20446006808a04450069060002a044405c002d044307004420070074044100730a7003b04400fa003f00a7,
  decodeSteps 15 0x10c045c007f0c9005900970e3043f045a0500459006402704580065046001f045705a04560082122004d045507d0454009e068002c045306f003804520470451005e01e0450005f0f9044f009604a0021044e,
  decodeSteps 15 0x9f046b0079038046a007a0a5004b04690cd0468009106704670093025000704660390465005d135001c04640e5046300a203d0019046205e003104610b80460007d04a045f00830f80024045e0b50053045d,
  decodeSteps 15 0xb3045b047a0500479006402704780065046001f047705a04760082122004d047510e0474009d07d0473009e068002c047206f0038047101e0470005f121046f00950f9046e00960200009046d034046c005c,
  decodeSteps 15 0xa50489009301c0004048809f004b04870300486005b0b3048500790380484007b08b001204830f9005104820c70481008504d04800087068047f009602d000f047e0e30055047d019047c005a0290002006f,
  decodeSteps 15 0x5a04980082122004d049710e0496009d0e5049500a4060002a04940900045049307404920073037049100750520490008a04a0025048f07c003f048e05e048d00830ce048c009b0ba048b009c0670031048a,
  decodeSteps 15 0x3304a7007106504a60076039001604a508f002b04a402504a3005d08e04a200c3023000d04a110c004404a00b2049f00680f8049e007f04a0024049d05e002d0083050049b0064027049a0065046001f0499,
  decodeSteps 15 0xfa000a00c70fa049c04b505004b40064046001f04b305a04b20082122004d04b110e04b0009d07d04af009e090004504ae0cc04ad008813604ac00a50a704ab00a7070003b04aa079004104a905c04a80070,
  decodeSteps 15 0xa5004b04c50f6005004c407304c3006206704c200930e204c100ae05e003104c007c003d04bf0b8004e04be03d04bd007d04a04bc00830ba04bb009c034001904ba0f8002404b90f9005104b802004b7005c,
  decodeSteps 15 0xb204d4006702304d30069138000e04d212404d100ab025000d04d0079004104cf03904ce005d06504cd0076038001c04cc08f002b04cb0b704ca006a02804c9006c0b304c8007a09f04c7007b022000c04c6,
  decodeSteps 15 0xa704e300a6070003b04e205c04e1007003304e0007103e001704df05e002d04de0f802bc008105004dc006402704db0065046001f04da05a04d90082122004d04d810e04d7009d13504d600a30e504d500a4,
  decodeSteps 15 0x67003104f20b804f1007d0cd04f000920b50053045c092047b04ee08a04b604ed13604dd04ec05004eb006402704ea0065122004d04e907d04e8009e0b204e7006702304e60069138000e04e50d104e400ac,
  decodeSteps 15 0x46001f050105a0500008201c000404ff03004fe005b03e001404fd068002c04fc10c04fb00800f804fa008112104f900950f904f80096020000904f704a002404f603404f5005c05e04f4008303d001904f3,
  decodeSteps 15 0x121051000950f9050f00960ce0057050e0ba050d009a0b30051050c038050b007a135050a00a2039001c0509063003405080250507005d04f05060084022000b050504b002600630500503006402705020065,
  decodeSteps 15 0x4b0026051f073003d00610e50504051d050051c0064027051b0065046001f051a05a051900820c80518008e0620517009001c000405160300515005b03e00140514068002c051310c051200800f805110081,
  decodeSteps 15 0x50052e0064046001f052d062052c0090135052b00a30e5052a00a40630034052904f0528008405e0030052709d0048052604a052500830c7052400db0f8002405230ce0055052210c0521007f07c0520009b,
  decodeSteps 15 0x1360028053d0fa053c00a50a7053b00a6020000a053a07c003f05390340538005c0ce0537009b033001505360f8005705350700534007110c0533007f07d003b053208e0044053110e0530009f090004500c3,
  decodeSteps 15 0x1c0004054c030054b005b135054a00a30630034054904f0548008408f002b0547137003505460280545006c08a054400e8060002a0543074054200730370541007508b001205400c7053f008504d053e0087,
  decodeSteps 15 0x670031055b073003c055a04b055900610cd0558009210f002705570c70054055604d05550086137002900a80e3052f05530500552006402705510065046001f055005a054f00820c8054e008e062054d0090,
  decodeSteps 15 0xc8056a008e01c000405690300568005b0e5056700a40790566007603c0565007809000130564136004105630cc056200880520561008a0fa056000a504a0025055f0f60056055e05e055d00830e2055c00ae,
  decodeSteps 15 0x39001c05790250578005d022000b05770730576006209d00390575089057400a004d057300df02d000f057208f004205710190570005a0280001006c092051e056e0650554056d050056c0064027056b0065,
  decodeSteps 15 0xc80588008e06705870093070058600b804a002405850ce0057058405e058300830ba0582009a0e500310581135058000a2092057f00a4068002c057e121057d00950f9057c00960b30051057b038057a007a,
  decodeSteps 15 0x10b059700b30190001059601e00070595065002b059409f004a0593047059200600b305910079063059000cb04a0021058f1350034058e05e058d00830e5003100a2050058b0064046001f058a05a05890082,
  decodeSteps 15 0x6205a600900cd05a5009106705a4009310c05a3007f0c9005905a20b505a10097060002a05a008e0044059f037059e00750a2059d00a1039001a059c0b70052059b025059a005d08f0599006a0280598006b,
  decodeSteps 15 0x2d001105b501905b4005a023000005b3028000105b20b205b1006808f05b0006c065002b05af0ba004f05ae07905ad007607c05ac009c0fa003f05ab136004100a505005a90064046001f05a805a05a70082,
  decodeSteps 15 0x34001805c4136004105c302005c2005c0fa000a00a512005aa05c005005bf0064046001f05be05a05bd008206205bc009006705bb009303e05ba0081060002a05b907405b800730e405b7008b05305b6008c,
  decodeSteps 15 0x3e05d300810c9005905d20b505d1009702305d00069019000005cf02d05ce005a053001105cd12005cc008c0e405cb008d0b7005205ca08f05c9006a02805c8006b065002b05c707905c6007603c05c50078,
  decodeSteps 15 0x6505e20078138000e05e10e3003005e002905df006f0d1000800ac0a004ef05dd0a5056f05dc0f8058c05db08a05c105da05005d90064046001f05d805a05d7008206205d600900cd05d5009110c05d4007f,
  decodeSteps 15 0x10e004b05f107d05f0009f03e001405ef06f003805ee01e05ed005f0f805ec008104a002405eb05e05ea0083020000605e90ce005705e803405e7005c0ba05e6009a03c001805e50b2004f05e402305e30068,
  decodeSteps 15 0x530600008d0bc002305ff0a2004c05fe08e05fd00a113705fc00a904d002905fb08a004405fa0b205f900670c705f80086033001505f705c002d007205005f5006402705f4006501c000405f303005f2005b,
  decodeSteps 15 0x47060f005e01e060e005f10c060d00800f8060c008104f0022060b04a0024060a05e0609008306306080084020000606070340606005c0e500190605135060400a2062003406030a0060200901200601008b,
  decodeSteps 15 0xf90009061e0c90059061d121061c00940b5005300970e405f6061a05006190064027061800650b80617007c03d0616007e01c000406150300614005b10e004b061307d0612009f03e0014061106f00380610,
  decodeSteps 15 0x6f0038062d047062c005e10c062b00800f8062a008104f0022062904a0024062805e06270083063062600840620625008f135003406240e5062300a203400190622067003106210200620005c0cd061f0092,
  decodeSteps 15 0x28063c006c090063b00c30fa000a063a03c0013063907905ab00770c8061b063705006360064027063500650b80634007c03d0633007e01c000406320300631005b10e004b063007d062f009f03e0014062e,
  decodeSteps 15 0x4a0025064b05e003100830270649006503d0648007e01c000406470300646005b10e004b06451220644009d0e5064300a4034001906420200641005c0f900090640121063f009408e0046063e08f0047063d,
  decodeSteps 15 0xa7003b065a136065900a60fa065800a7028000a065704f002806560790041065508f0654006c0650653007603c06520077063065100840900013065005a002b064f0620034064e052064d008a067064c00bd,
  decodeSteps 15 0x1c000406690300668005b10e004b066707d0666009f135066500a30e5066400a4034001906630200662005c0f9000906610680660009604d065f00871370029065e0bc065d00a905c002f065c070065b0070,
  decodeSteps 15 0x4b00260678073067700610220676006309d00390675089067400a0023067300d1138000e067208f004206710280670006c124000c00ab0920638066e08b064a066d050066c0064027066b006503d066a007e,
  decodeSteps 15 0x70068700b0020000906860ba005106850340684005c0ce0683009a0e500190682135068100a2092068000a403e0014067f10c067e00800f8067d00810c80057067c062067b008f0630034067a04f06790084,
  decodeSteps 15 0x3c00130696047002206950a0004c069401e069300600c80692008e039069100d302000060690135001c068f034068e005c0e5001900a2027068c006503d068b007e01c0004068a0300689005b0b306880079,
  decodeSteps 15 0x3806a5007b12106a400940b5005306a30c906a20097037001206a108e004606a0060069f00750a2069e00a10630032069d0cc0058069c04f069b0084090069a008805206990089120069800ba02d00100697,
  decodeSteps 15 0x19000206b402d06b3005a04d000f06b2052001006b10c706b0008609006af008a03c001306ae0ce005506ad07906ac007707c05ac009b02706aa00650b806a9007c03d06a8007e01c000406a703006a6005b,
  decodeSteps 15 0x25000b06c30e5003d06c203906c1005d135001c00a210b06ab06bf02706be006503d06bd007e01c000406bc03006bb005b03806ba007b06806b90096037001206b807406b700740e306b6006d02906b5006e,
  decodeSteps 15 0x4d06d2008702d000f06d1137002906d001906cf005a10f06ce00a8029000206cd10b06cc006e0e306cb006f0ce005506ca0cc005806c905206c8008907c06c7009b04b002706c607306c5006102206c40063,
  decodeSteps 15 0x4a06e100830f9000906e00f8002406df10c061e007f09f066f06dd0f9068d06dc08b06c006db05006da00640b806d9007c03806d8007b12106d7009406806d600960b5005306d50c906d400970c706d30085,
  decodeSteps 15 0x25000706f005e002d06ef03906ee005d04a06ed0083038001c06ec0b30021007a05006ea006402706e900650b806e8007c03d06e7007e0cd06e6009106706e50093034001906e405e003106e302006e2005c,
  decodeSteps 15 0x1906ff005a01c06fe005b028000106fd029000506fc08f06fb006c0e306fa006f08b004700e90cd06f8009113506f700a209206f600a406f003806f5070003b06f404706f3005e01e06f2005f05c06f10070,
  decodeSteps 15 0xb8070e007c03d070d007e067070c0093092070b00a40e2004e070a0f6070900ae1220708009e0ba004f07070ce0706009a0cc005607050f80057070403e070300810520702008902d0010070103000140700,
  decodeSteps 15 0x39071d005d038001c071c0b3071b007a0b70050071a08f0719006a0cc071800dd0330016071708b0047071605c0715007204d07140087136002807131370029071205e002d071104a071000830f8002400d8,
  decodeSteps 15 0xc8070f072c050072b00640b8072a007c0cd07290091135072800a20e2004e07270f6072600ae1220725009e0ba004f07240620723008f0630034072204f072100840470022072001e071f00600250007071e,
  decodeSteps 15 0x34073b005c0c9073a009710c005907390f80738007f03e0737008002d0011073604a002407350190734005a05e073300830280001073205c002d073108f0730006c033072f00720c70015072e08b00470085,
  decodeSteps 15 0x50074a0064027074900650b80748007c0cd0747009106707460093092074500a41220744009e0530743008d0460020074205a07410082068002c0740121073f00950f9073e00960200009073d0b50053073c,
  decodeSteps 15 0x790041075903c07580077034001807570ba004f07560200755005c07c0754009c028000a0753074003f07520b70751006b03707500074124001b074f0b30050074e03803c5007a07d06f9074c0e4072d074b,
  decodeSteps 15 0x65076800761200767008b0e3076600c605e003007650a0004c076404a076300830c80762008e052002507610cc005600890b8075f007c03d075e007e0e2004e075d0f6075c00ae136075b00a60fa075a00a7,
  decodeSteps 15 0x200777005c0b30776007a04a077500830c80774008f01e00060773047002100600a7074d07710e4076007700b8076f007c0e2004e076e0f6076d00ae136076c00a60fa076b00a70a2076a00c407900410769,
  decodeSteps 15 0x7c0786009b0fa003f0785136078400a50a7078300a7025000d07820530020078107900410780039077f005d065077e007603c077d00770e4077c008d0340018077b038001c077a05e0030077906200350778,
  decodeSteps 15 0x135079500a208a0794006702307930068138000e0792124079100ab037001b0790074078f0074060078e007505a002a078d10f0033078c046078b0082137078a00a804d002907890c7078800860ce00550787,
  decodeSteps 15 0x138000e07a412407a300ab0d107a200ac037001b07a106007a0007510b079f006d029079e006f01e0008079d0630032079c047079b006004f00220084050079900640270798006503d0797007e06707960093,
  decodeSteps 15 0xf6003e07b304f07b2008404a07b100dc0fa002507b0136002800a5078042707ae0a405de07ad0a506de07ac0e506eb07ab0b2077207aa0e3079a07a902707a800650b807a7007c03d07a6007e02307a50068,
  decodeSteps 15 0x7807c2006402707c100660f9000907c012107bf009406807be0096029000207bd0b8005307bc10b07bb006e03d07ba007d037001b07b90cc005807b807407b7007406007b6007505207b50089063003207b4,
  decodeSteps 15 0x8a07d1006909007d0008810e004507cf0ba004f00e60c907cd00980b507cc0099120005207cb0e407ca008b034001807c902007c8005c138001d07c712407c600ab02d000f07c501907c4005a050002907c3,
  decodeSteps 15 0x2007e0005c138001d07df0d107de00ac02d000f07dd01907dc005a0bc07db00a9047002307da01e07d900600c8000607d8029000807d710b07d6006e06207d5008f023000007d40cc005807d30b207d20068,
  decodeSteps 15 0x8907ef00a00f9004307ee0b2004f07ed02307ec006812107eb0094136000d07ea08e004607e90b8005300c113707ce07e70c907e600980b507e50099120005207e40e407e3008b05307e2008c034001807e1,
  decodeSteps 15 0xd107fe00ac0c707fd008608b07fc0087039001c07fb02507fa005d0cd000707f9029000807f810b07f7006e0e307f6006f0a507f5009109d004907f40ce005507f30cc005807f209007f100880ba07f0009a,
  decodeSteps 15 0xb80022080d0bc0023080c03d080b007d10f080a00aa037001b0809074080800740600807007506700330806089003608050a5022d00930c9080300980b508020099120005208010e40800008b138001d07ff,
  decodeSteps 15 0x73003d081c074081b00bf078003e00e701e080408190b508180099120005208170e40816008b0530815008c138001d0814124081300ab062081200b90630034081104f0810008406f080f005f047080e0060,
  decodeSteps 15 0x138001d082b0d1082a00ac0c7082900860e5082800a2092082700a30cc082600e010b005808250e30824006d0290823006e0f6082200c501e000808210ce0055082006f081f005f07c081e009b07d0038081d,
  decodeSteps 15 0x3d083a007d12108390094068083800960ce0837009a02d0010083608b004608350190834005a0c708330085029000208320e30055006f04d07e80830135081a082f0c9082e00980b5082d00991200052082c,
  decodeSteps 15 0x9f0849007b0f6005008480e2084700ae0a2004a08460cc00580845090084400880520843008908e084200a10300013084109d00490840089083f00a00b2083e00d50f90043083d0b8004e083c0ba004f083b,
  decodeSteps 15 0x121004608580190857005a0f908560094028000108550890043085408f0853006c08a085200d710e004508511220047009d0c9084f00980b5084e00991200052084d0e4084c008b0340018084b0b3084a007a,
  decodeSteps 15 0x9f0867007b0f6005008660e2086500ae0a2004a08640cc005808630900862008808e086100a1030001308600cd085f0091067085e00930c70054085d10c0059085c03e085b008008b085a008502d00110859,
  decodeSteps 15 0x136002808760fa087500a50a7087400a601c00050873074003f08720300871005b037001200740a50850086f0c9086e00980b5086d00991200052086c0e4086b008b053086a008c034001808690b30868007a,
  decodeSteps 15 0xb508850099120005208840b30883007a0f6005008820e30881006d0290880006e135087f00c50630034087e04f087d00840ba0051087c0ce087b009a07c087a009c0c70055087908b0878008504d08770086,
  decodeSteps 15 0x135089400c506300340893121089200940680891009604a089000dc0190002088f0470021088e0b80053088d02d088c005a01e088b006003d088a007d0d10008088903e00110888124088700ad037001b00b6,
  decodeSteps 15 0x4b08a3006102208a2006201c000308a1052002708a0030089f005b0900013008a0f90886089d0b5089c00991200052089b0e4089a008b0530899008c034001808980b30897007a0f6005008960290895006e,
  decodeSteps 15 0xb308b2007a0f6005008b10e208b000ae0e308af006d0c808ae008f0a008ad009001e000608ac04708ab006004a002108aa0bc002308a905e08a8008310f08a700aa065003008a607908a50076073003c08a4,
  decodeSteps 15 0x2908c1006e0e208c000ae068000208bf073003c08be02208bd0062121000b0095038083108bb10b087008ba062089e08b90b508b80099120005208b70e408b6008b05308b5008c034001808b402008b3005c,
  decodeSteps 15 0x121005300940c908cf00980b508ce0099120005208cd05308cc008c07908cb007706508ca0078062003508c90c808c8008f02d001108c701908c6005a039001608c50f6005608c410b005808c302508c2005d,
  decodeSteps 15 0x6508df0078062003508de0a008dd009009008dc00880e2003c08db0f608da00ae0b3005008d909f08d8007909d004908d710e004b08d612208d5009d08908d400a00f9004308d30a4004d08d20b808d1007c,
  decodeSteps 15 0xf808ee007f05a002b08ed0ce005708ec04608eb008207c08ea009b04b001e08e90e5003d08e802208e7006309208e600a401c000308e50300014005b0b508e30099120005208e20e408e1008b07908e00077,
  decodeSteps 15 0x6508fd0078062003508fc0c808fb008f0a008fa009002d001108f901908f8005a0e2003c08f70f608f600ae0b3005008f509f08f400790cd08f3009106708f20093028000108f110c005908f008f08ef006c,
  decodeSteps 15 0x136090c00a603d0019090b039001c090a0f6005009090250908005d0b80907007d0e2090600ae023000d09050b2004e00680a508e409030c9090200980b5090100991200052090005308ff008c07908fe0077,
  decodeSteps 15 0x8f091b006c0bc091a00aa092001409190470023091805a002b091701e0916006004609150082135091400a30e5091300a40200006091209f001e09110a700200910034090f005c0b3090e0079038090d007b,
  decodeSteps 15 0x1200052092a0530929008c06509280078062003509270c80926008f0a0092500900d100170924124092300ad0520922008904b092100610220920006201c0003091f028000c091e10f0027091d030091c005b,
  decodeSteps 15 0x62003509390c80938008f02d001109370190936005a05c09350072063002e09340f60056093310b005809320e30931006d0290930006e0680002092f05e003000e40cc08d0092d0730904092c0b5092b0099,
  decodeSteps 15 0x470948005e01e0947005f020000609460b8002209450bc002309440340943005c03d0942007d10f094100aa0e50019094004b002708e80c9093e00980b5093d00991200052093c053093b008c065093a0078,
  decodeSteps 15 0x530957008c0790956007706509550078062003509540c80953008f0a0095200900700951007105c09500072063002e094f04f094e0084052094d0089078094c00ba0a2003a094b08e094a00a106f00370949,
  decodeSteps 15 0x280966006c0190001096502d0964005a052001009630900962008a0f90043096110e00450960121095f0094122095e009d0a4004d095d0b80053007c033092e095b0cc093f095a0b50959009912000520958,
  decodeSteps 15 0x62003509750c80974008f0a00973009010c097200800f8097100810ce005709700cd0059096f0a5096e0091067096d00920ba096c009a09d0049096b0b2004f096a08a09690067089096800a008f00420967,
  decodeSteps 15 0xa50984009109d00490983089098200a00b80981007d039098000b7033097f00d90cc0016097e1210053097d090097c00880f9004300940c9097a00980b509790099120005209780e40977008b06509760078,
  decodeSteps 15 0x10b0993006d09f004a007903e095c099103d097b09900c9098f00980b5098e00991200052098d0e4098c008b065098b00780620035098a0c80989008f10c098800800f8098700810ce005709860cd00590985,
  decodeSteps 15 0x3909a2005d0f809a1007f03e09a0008002d0011099f0cc0016099e052099d008904b0027099c073099b0061050099a00af04a002409990e2003c099805e099700830f6099600ae0e3003009950b300500994,
  decodeSteps 15 0xc909b100980b509b00099120005209af05309ae008c07909ad007706509ac007810f09ab00a80bc09aa00a9047002309a906f09a8005e01e09a7006008e003709a60a209a500a1025000709a410c005909a3,
  decodeSteps 15 0x6f09c0005e08e003709bf0a209be00a110c005909bd0f809bc007f07009bb007105c09ba0072063002e09b9078003a09b805009b700640cc09b600ba04a002409b510b005809b40e309b3006d05e00300083,
  decodeSteps 15 0x6f09cf005e0a509ce009106709cd0092060003309cc09d004909cb0740368007303309b209c90c909c800980b509c70099120005209c605309c5008c07909c4007706509c300780bc09c200a9047002309c1,
  decodeSteps 15 0x9009de008a0e409dd008d0a509dc00910f909db00940890043022d03c08bc09d9137099209d80cd09ca09d70b509d60099120005209d50e409d4008b05309d3008c10f09d200a80bc09d100a9047002309d0,
  decodeSteps 15 0x4a09ed0083019000009ec02d09eb005a027000e09ea05009e900660a4001f09e80f8002409e70b809e6007c03d09e5007e10c09e4007f03e09e30081052001009e2053001109e1121005309e00cd005909df,
  decodeSteps 15 0xd109fc00ac01e000809fb022000c09fa04709f9006004b09f8006309f001e09f70b3002100790c909f500980b509f4009908f09f3006a10b005809f20e309f1006d05a002b09f005e003009ef04609ee0082,
  decodeSteps 15 0x9d00480a0b0f80a0a007f089004200a013809f60a080c90a07009808f0a06006a0280a05006b10b00580a040e30a03006d0290a02006e05a002b0a0105e00300a0004609ff008204a09fe008312409fd00ab,
  decodeSteps 15 0x8f0a1a006a10b00580a190e30a18006d13700350a170380a1600b21350a1500d2039001c0a1406300340a130250a12005d04f0a110084022000b0a100b800530a0f04b0a0e00630a40a0d007c10c00260a0c,
  decodeSteps 15 0x2d0a29005a0700a2800700330a27007204d000f0a260a2003a0a250c70a24008608e0a2300a103400150a2210c00440a210200a20005c0f80a1f007f02700090a1e050002400660c90a1c00980b50a1b0099,
  decodeSteps 15 0xe30a38006d0290a37006e05e00300a3604a0a35008313700350a340bc0a3300a908a0a3200690380a3100b21350a3000d2039001c0a2f0780a2e00b30f90a2d00940680a2c009501900020a2b05c002f0a2a,
  decodeSteps 15 0xb2004e0a4712100530a460230a4500680f90a4400940680a43009501900020a42138000e0a410b300510a4002d0a3f005a0380a3e007a04d000f00b90230a090a3c1210a1d0a3b0c90a3a009810b00580a39,
  decodeSteps 15 0xe30a56006d0290a55006e05e00300a5404a0a5300830c80a52008f0f600560a510e20a5000ae05000240a4f08900420a4e0ce00570a4d0270a4c00660ba0a4b009a09d0a4a00a00a400480a490b80a48007c,
  decodeSteps 15 0x5300110a651200a64008c0e40a63008d09d00490a620a2004c0a6108e0a6000a10c70a5f00e308a00440a5e0ce00550a5d0b20a5c00670ba004f009a0c90a5a00980b50a59009908f0a58006a10b00580a57,
  decodeSteps 15 0xc90a74009808f0a73006a0280a72006b10b00580a710e30a70006d05a002b0a6f05e00300a6e0a00a6d009010c0a6c007f03e0a6b00810cd00590a6a0a50a6900910670a68009201900010a6702d0a66005a,
  decodeSteps 15 0x9f0a83007b0e2003c0a820f60a8100ae0c800560a800a00a7f008e09d00480a7e122004d0a7d10e0a7c009d0890a7b00a00f800420a7a0a5004b0a7910c0a78007f0cd005900910620a3d0a760f80a5b0a75,
  decodeSteps 15 0x1c0a92005b07c0a91009c02200030a900e5003d0a8f04b0a8e00630920a8d00a4046001e0a8c05a002c00820c90a8a009808f0a89006a10b00580a880e30a87006d0790a86007603c0a850078038001d0a84,
  decodeSteps 15 0x9f0aa1007b01900020aa002d0a9f005a0e2003c0a9e0f60a9d00ae0c800560a9c0a00a9b008e0b80a9a007c03d0a99007e05200100a9812100530a970900a96008a0f90a95009403000130a940ba00510a93,
  decodeSteps 15 0xb2002d0ab006700310aaf08a0aae006707c0aad00bb060002a0aac074003f00730a40a8b0aaa0c90aa900980b50aa8009910b00580aa70290aa6006e0790aa5007603c0aa40078038001d0aa30b30aa2007a,
  decodeSteps 15 0x46001e0abf05200270abe05a0abd00820900abc008a0d10abb00ad01e00080aba03000130ab9092002c0ab801c0ab7005b0470ab600600e50ab500a40a700050ab404a00210ab305e0ab200830fa0ab100a7,
  decodeSteps 15 0xe500310a8f0730aab0acd0c90acc00980280acb006b10b00580aca0290ac9006e03c0ac80078038001d0ac70b30ac6007a09f0ac5007b0bc002f0ac410f0ac300aa04b0ac200610220ac10062124000c0ac0,
  decodeSteps 15 0x3900160add0250adc005d0780adb00b30a2003a0ada08e0ad900a106f00370ad80470ad7005e01e0ad6005f0cd00070ad50d100080ad404a00210ad305e0ad200830670ad100921240ad000ad022000c0acf,
  decodeSteps 15 0x10c0aec007f10e0aeb009d0a5004b0a7805c0ace0ae90c90ae800980280ae7006b10b00580ae60290ae5006e0790ae4007603c0ae30078038001d0ae20b30ae1007a09f0ae0007b0700adf00700330ade0072,
  decodeSteps 15 0x38001d0afb0b30afa007a09f0af9007b1210af800950f90af700960ba00510af60b800530af50a40af4007c0ce0af3009a09d00480af20c700550af108b0af000850890aef00a00f800420aee12200470aed,
  decodeSteps 15 0x200b0a005c10f0b0900aa0fa000a0b0805200270b070900b06008a0a70b0500a701c00050b040300013005b0680aea0b020c90b0100980b50b00009908f0aff006a10b00580afe0e30afd006d03c0afc0078,
  decodeSteps 15 0x6f0b19005f0470b1800600730b17006204b0b16006308e00370b150e2003c0b140a20b1300a10f60b1200ae0c800560b110a00b10008e120004c0b0f0e40b0e008b0530b0d008c03400180b0c0bc00230b0b,
  decodeSteps 15 0x680b28009501900020b2702d0011005a0650a770b251380b030b240c90b2300980280b22006b10b00580b210290b20006e0790b1f007603c0b1e00781240b1d00ab0d10b1c00ac01e00080b1b022000c0b1a,
  decodeSteps 15 0x9200380b370e50b3600a403d00190b3506700310b340b80b33007d0a40b32007e0cd0b3100920a50b3000930e300480b2f0e400490b2e12100530b2d10c00590b2c0290b2b006f03e0b2a00800530b29008d,
  decodeSteps 15 0x10e0b46009f08a00450b4508b00470b440b20b4300670c705f800850c90b4100980b50b4000990280b3f006b0520b3e0089020000a0b3d04a00250b3c0340b3b005c05e0b3a008308900360b3909d0b3800a0,
  decodeSteps 15 0x670b55009201900010b540b8004e0b5302d0b52005a03d0010007d07d0b420b5008f0b4f006a0280b4e006b0900b4d00880520b4c0089020000a0b4b04a00250b4a0340b49005c05e0b4800831220b47009e,
  decodeSteps 15 0x2900080b640e30048006f0c90b6200980280b61006b0520b60008907c003f0b5f0700b5e00be0780b5d00e50a2003a0b5c0f6003e0b5b08e0b5a00a10e20b5900ae08a00440b580cd00590b570b20b560067,
  decodeSteps 15 0xa2003a0b731350b7200c00f80b71007f08900420b700c800570b6f0620b6e008f09d0b6d00a006300340b6c07300390b6b0220b6a006204f0b690084124000c0b680b800220b670a40b66007c0d10b6500ad,
  decodeSteps 15 0xcd0b8200920bc0b8100aa02500070b8005300230b7f0390324005d06f0b510b7d10c0b630b7c08f0b7b006a0280b7a006b07c003f0b790ce0b78009b0470b77005e01e0b76005f0700b7500be0780b7400e5,
  decodeSteps 15 0x520b910089020000a0b9004a00250b8f0340b8e005c0370b8d007402d00100b8c0e500190b8b0190b8a005a0920b8900a404b0b8800c906700010b8710f00270b8606f00380b850470b84005e01e0b83005f,
  decodeSteps 15 0xf90ba0009408900430b9f09d0b9e00a007300390b9d0e300480b9c0220b9b006210b0b9a006d0290b99006f124000c0b9806300320b9704f0b9600840d10b9500ad01e00080b94047002200600280b92006b,
  decodeSteps 15 0x5e0baf008305c0bae00700330bad00710c700150bac0b2002d0bab08a0baa006708b0852008503d0b930ba80b50ba700990280ba6006b0900ba500880600ba400730b80ba3007d0a40ba2007e12100530ba1,
  decodeSteps 15 0xa40bbe007e0c70bbd008503400150bbc0e300480bbb0e2005400cc0740b7e0bb907d0bb80b500700ba90bb708f0bb6006a0280bb5006b0900bb400880520bb30089020000a0bb204a00250bb10340bb0005c,
  decodeSteps 15 0xba0bcd009a0a500490bcc0b2004f0bcb08a0bca00670230bc900680cd0bc800910670bc7009301900010bc6025000d0bc510e00450bc410c00590bc302d0bc2005a1220bc1009d03d00100bc008b00470bbf,
  decodeSteps 15 0xbc002f0bdc05e0bdb00830b2002d00d00c90bd9009808f0bd8006a0280bd7006b0900bd600880520bd500891360bd400a50a70bd300a7070003b0bd20330bd1007108900420bd009d0bcf00a00ce00570bce,
  decodeSteps 15 0x65002b0beb03c0bea007803000130be901c0be8005b02900050be70e30be6006f0a400480be50b80be4007c0a50be300e202700040be212100530be10500be000660680bdf009504a00240bde092002c0bdd,
  decodeSteps 15 0xb80bfa007d0f9000908d10e40bda0bf80b50bf7009908f0bf6006a0900bf500880a70bf400a7070003b0bf305c0bf2007008900420bf109d0bf000a00ce00570bef0530bee008d04600200bed05a0bec0082,
  decodeSteps 15 0x8b0c09008703400150c0812200470c070200c06005c10e0c05009d08a00450c040b20c0300670230c02006901900000c0105e002d0c0002d0bff005a04a0bfe008303d00100bfd05000240bfc0270bfb0066,
  decodeSteps 15 0x10f002700aa0b50c17009908f0c16006a0900c1500880520c1400891360c1300a50a70c1200a7070003b0c1105c0c1000700330c0f00710620c0e008f06300340c0d04f0c0c008404d00280c0b0c70c0a0086,
  decodeSteps 15 0x520c2700890a70c2600a7070003b0c250a00c24008e0e50c2300a20920c2200a30a20c2100c006f00380c20120004c0c1f0470c1e005e0530c1d008c07c0c1c00be0bc00230c1b073003d0c1a04b0c190061,
  decodeSteps 15 0xcd00590c360670c3500921240c3400ad01900010c33022000c0c3202d0c31005a04b0c30006303d00100c2f10f00270c2e0b80c2d007d0bc0c2c00aa068002f0c2b121005300950c80bf90c291350c180c28,
  decodeSteps 15 0xcd0c4500920ce0c44009b0f80057030a0f80c2a0c420c90c4100980b50c4000990280c3f006b0520c3e00890a70c3d00a7070003b0c3c05c0c3b00700330c3a007110c0c39007f03e0c3800810d100170c37,
  decodeSteps 15 0x10e0c54009f08a00450c5308b00470c520230c51006904d0c500087025000d0c4f0390c4e005d02d000f0c4d135001c0c4c0190c4b005a0e50c4a00a206200000c4906700010c4807c003d0c470c80c46008f,
  decodeSteps 15 0x3d00100c6308900420c620a40c61007e09d0c6000a00920c5f00c203000140c5e0e300480c5d01c0c5c005b0290005006f0c90c5a009808f0c59006a0280c58006b0900c5700881360c5600a51220c55009e,
  decodeSteps 15 0x520c7200890a70c7100a71220c70009e10e0c6f009f08a00450c6e08b00470c6d09f0c6c007b0a5004b0c6b0cd0c6a00910670c69009301900010c6810c00590c6702d0c66005a0f80c65007f03e0c640080,
  decodeSteps 15 0x230c81006904d0c80008704b0c7f00610220c7e0062124000c0c7d10f00270c7c1370c7b00a81380c7a00ab027000e0c79050002900660380c5b0c770c90c76009808f0c75006a0280c74006b0900c730088,
  decodeSteps 14 0x7707af0c8f0b709da0c8e0cc0b260c8d0fa0bba0c8c07d0c430c8b0730c780c8a08f0c89006a0280c88006b0900c8700880520c8600891220c85009e10e0c84009f08a00450c8308b00470c82].flatten

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case0InputsValid :
    checkInputs case0Supports case0Inputs = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case0Verified :
    verify 12 (case0Inputs.map GraphClause.interpret) case0Proof 3216 = true := by decide +kernel

def case1Supports : Fin 21 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4, 5, 6}, {0, 1, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

private def case1Inputs : List GraphClause := [
  GraphClause.triangle 1 9 20,
  GraphClause.triangle 2 3 14,
  GraphClause.triangle 2 3 19,
  GraphClause.triangle 2 3 20,
  GraphClause.triangle 2 6 13,
  GraphClause.triangle 2 6 18,
  GraphClause.triangle 2 6 20,
  GraphClause.triangle 2 9 10,
  GraphClause.triangle 2 9 15,
  GraphClause.triangle 2 9 20,
  GraphClause.triangle 2 10 18,
  GraphClause.triangle 2 10 19,
  GraphClause.triangle 2 13 15,
  GraphClause.triangle 2 13 19,
  GraphClause.triangle 2 14 15,
  GraphClause.triangle 2 14 18,
  GraphClause.triangle 3 7 17,
  GraphClause.triangle 3 7 20,
  GraphClause.triangle 3 8 11,
  GraphClause.triangle 3 8 16,
  GraphClause.triangle 3 8 20,
  GraphClause.triangle 3 11 19,
  GraphClause.triangle 3 12 16,
  GraphClause.triangle 3 12 19,
  GraphClause.triangle 3 14 16,
  GraphClause.triangle 3 14 17,
  GraphClause.triangle 4 6 12,
  GraphClause.triangle 4 6 17,
  GraphClause.triangle 4 6 20,
  GraphClause.triangle 4 8 10,
  GraphClause.triangle 4 8 15,
  GraphClause.triangle 4 8 20,
  GraphClause.triangle 4 10 19,
  GraphClause.triangle 4 12 15,
  GraphClause.triangle 4 12 19,
  GraphClause.triangle 4 14 15,
  GraphClause.triangle 4 14 17,
  GraphClause.triangle 5 6 11,
  GraphClause.triangle 5 6 16,
  GraphClause.triangle 5 7 10,
  GraphClause.triangle 5 7 15,
  GraphClause.triangle 5 7 20,
  GraphClause.triangle 5 10 16,
  GraphClause.triangle 5 10 19,
  GraphClause.triangle 5 11 15,
  GraphClause.triangle 5 11 19,
  GraphClause.triangle 5 14 15,
  GraphClause.triangle 5 14 16,
  GraphClause.triangle 6 11 17,
  GraphClause.triangle 6 11 18,
  GraphClause.triangle 6 12 16,
  GraphClause.triangle 6 12 18,
  GraphClause.triangle 6 13 16,
  GraphClause.triangle 6 13 17,
  GraphClause.triangle 7 10 17,
  GraphClause.triangle 7 10 18,
  GraphClause.triangle 7 12 15,
  GraphClause.triangle 7 12 18,
  GraphClause.triangle 7 13 15,
  GraphClause.triangle 7 13 17,
  GraphClause.triangle 8 10 16,
  GraphClause.triangle 8 11 15,
  GraphClause.triangle 8 11 18,
  GraphClause.triangle 8 13 15,
  GraphClause.triangle 8 13 16,
  GraphClause.triangle 9 10 16,
  GraphClause.triangle 9 10 17,
  GraphClause.triangle 9 11 15,
  GraphClause.triangle 9 11 17,
  GraphClause.triangle 9 12 15,
  GraphClause.triangle 9 12 16,
  GraphClause.hall {1, 2, 3, 4, 5} 0x200000000000,
  GraphClause.hall {1, 2, 6, 7, 8} 0x1000000000000,
  GraphClause.hall {1, 2, 10, 11, 12} 0x10000000000000,
  GraphClause.hall {1, 2, 15, 16, 17} 0x200000000000000,
  GraphClause.hall {1, 2, 4, 5, 7, 8} 0x10000100000000000000000000000,
  GraphClause.hall {1, 2, 4, 5, 11, 12} 0x100001000000000000000000000000,
  GraphClause.hall {1, 2, 4, 5, 16, 17} 0x2000020000000000000000000000000,
  GraphClause.hall {1, 2, 7, 8, 11, 12} 0x800008000000000000000000000000000000000000000,
  GraphClause.hall {1, 2, 7, 8, 16, 17} 0x10000100000000000000000000000000000000000000000,
  GraphClause.hall {1, 2, 11, 12, 16, 17} 0x10000100000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {2, 4, 5, 7, 9} 0x10000000000000008000000000000,
  GraphClause.hall {2, 4, 5, 8, 9} 0x100000000008000000000000,
  GraphClause.hall {2, 4, 5, 11, 13} 0x100000000000000080000000000000,
  GraphClause.hall {2, 4, 5, 12, 13} 0x1000000000080000000000000,
  GraphClause.hall {2, 4, 5, 16, 18} 0x2000000000000001000000000000000,
  GraphClause.hall {2, 4, 5, 17, 18} 0x20000000001000000000000000,
  GraphClause.hall {2, 7, 8, 11, 14} 0x800000000000000000000000000000100000000000000,
  GraphClause.hall {2, 7, 8, 12, 14} 0x8000000000000000000000000100000000000000,
  GraphClause.hall {2, 7, 8, 16, 19} 0x10000000000000000000000000000002000000000000000,
  GraphClause.hall {2, 7, 8, 17, 19} 0x100000000000000000000000002000000000000000,
  GraphClause.hall {2, 11, 12, 16, 20} 0x10000000000000000000000000000000000000000000000000004000000000000000,
  GraphClause.hall {2, 11, 12, 17, 20} 0x100000000000000000000000000000000000000000000004000000000000000,
  GraphClause.hall {3, 4, 6, 7, 9} 0x40000400000000000000000,
  GraphClause.hall {3, 4, 10, 11, 13} 0x400004000000000000000000,
  GraphClause.hall {3, 4, 15, 16, 18} 0x8000080000000000000000000,
  GraphClause.hall {3, 5, 6, 8, 9} 0x8000000000800000000000000000,
  GraphClause.hall {3, 5, 10, 12, 13} 0x80000000008000000000000000000,
  GraphClause.hall {3, 5, 15, 17, 18} 0x1000000000100000000000000000000,
  GraphClause.hall {3, 6, 9, 10, 13} 0x80000000000000080000000000000000000000000000000000,
  GraphClause.hall {3, 6, 9, 10, 14} 0x80000000000000000000000000000020000000000000000000,
  GraphClause.hall {3, 6, 9, 13, 14} 0x80000000000000020000000000000000000,
  GraphClause.hall {3, 6, 9, 15, 18} 0x1000000000000001000000000000000000000000000000000000,
  GraphClause.hall {3, 6, 9, 15, 19} 0x1000000000000000000000000000000400000000000000000000,
  GraphClause.hall {3, 6, 9, 18, 19} 0x1000000000000000400000000000000000000,
  GraphClause.hall {3, 10, 13, 15, 18} 0x1000000000000001000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {3, 10, 13, 15, 20} 0x1000000000000000000000000000000000000000000000000000800000000000000000000,
  GraphClause.hall {3, 10, 13, 18, 20} 0x1000000000000000000000000000000000000800000000000000000000,
  GraphClause.hall {4, 7, 9, 11, 13} 0x100000000010000000000000000000000000000000000000000,
  GraphClause.hall {4, 7, 9, 11, 14} 0x100000000000000000000000004000000000000000000000000,
  GraphClause.hall {4, 7, 9, 13, 14} 0x10000000000000004000000000000000000000000,
  GraphClause.hall {4, 7, 9, 16, 18} 0x2000000000200000000000000000000000000000000000000000,
  GraphClause.hall {4, 7, 9, 16, 19} 0x2000000000000000000000000080000000000000000000000000,
  GraphClause.hall {4, 7, 9, 18, 19} 0x200000000000000080000000000000000000000000,
  GraphClause.hall {4, 11, 13, 16, 18} 0x2000000000200000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {4, 11, 13, 16, 20} 0x2000000000000000000000000000000000000000000000100000000000000000000000000,
  GraphClause.hall {4, 11, 13, 18, 20} 0x200000000000000000000000000000000000100000000000000000000000000,
  GraphClause.hall {5, 8, 9, 12, 13} 0x200002000000000000000000000000000000000000000000000,
  GraphClause.hall {5, 8, 9, 12, 14} 0x200000000000000000000800000000000000000000000000000,
  GraphClause.hall {5, 8, 9, 13, 14} 0x2000000000000000800000000000000000000000000000,
  GraphClause.hall {5, 8, 9, 17, 18} 0x4000040000000000000000000000000000000000000000000000,
  GraphClause.hall {5, 8, 9, 17, 19} 0x4000000000000000000010000000000000000000000000000000,
  GraphClause.hall {5, 8, 9, 18, 19} 0x40000000000000010000000000000000000000000000000,
  GraphClause.hall {5, 12, 13, 17, 18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {5, 12, 13, 17, 20} 0x4000000000000000000000000000000000000000020000000000000000000000000000000,
  GraphClause.hall {5, 12, 13, 18, 20} 0x40000000000000000000000000000000000020000000000000000000000000000000,
  GraphClause.hall {6, 7, 10, 11, 14} 0x2000020000000000000000000000000000000000,
  GraphClause.hall {6, 7, 15, 16, 19} 0x40000400000000000000000000000000000000000,
  GraphClause.hall {6, 8, 10, 12, 14} 0x400000000040000000000000000000000000000000000,
  GraphClause.hall {6, 8, 15, 17, 19} 0x8000000000800000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 15, 19} 0x200000000000000000002000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 15, 20} 0x200000000000000000000000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 19, 20} 0x2000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 16, 19} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 16, 20} 0x400000000000000000000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 19, 20} 0x400000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 17, 19} 0x800000000080000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 17, 20} 0x800000000000000000000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 19, 20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {9, 13, 14, 19, 20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
  GraphClause.hall {10, 11, 15, 16, 20} 0x40000400000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {10, 12, 15, 17, 20} 0x8000000000800000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {1, 3, 6, 7, 8, 9} 0xc00000000040000000,
  GraphClause.hall {1, 10, 15, 16, 17, 20} 0xc00000000000000000000000000000000000000000000020000000000,
  GraphClause.hall {0, 3, 4, 5, 9, 13, 18, 20} 0x20000000000000000000020000100000800000000000000000000,
  GraphClause.hall {0, 9, 10, 11, 12, 13, 14, 20} 0x20380000000000000000000000000000000000000000000000000,
  GraphClause.hall {2, 7, 8, 9, 13, 14} 0x2000010000000000000000000000000188000000000000,
  GraphClause.hall {2, 7, 8, 14, 19, 20} 0x100000800000000000000000000000006100000000000000,
  GraphClause.hall {2, 9, 11, 12, 13, 14} 0x300000000000000000000000000000000000188000000000000,
  GraphClause.hall {2, 11, 12, 13, 18, 20} 0x40000200000000000000000000000000000000000000000000005080000000000000,
  GraphClause.hall {2, 11, 12, 14, 19, 20} 0x80000400000000000000000000000000000000000000000000006100000000000000,
  GraphClause.hall {3, 6, 9, 10, 15, 20} 0x21080000000000004000000000000000800000000000000000000,
  GraphClause.hall {3, 6, 10, 14, 15, 18} 0x1200000000000000000001000000000000000000001000000000000000020000000000000000000,
  GraphClause.hall {4, 7, 9, 11, 16, 20} 0x22100000000800000000000000100000000000000000000000000]

set_option maxRecDepth 12000 in
private def case1Proof : List Step := [
  decodeSteps 15 0x9000a7006605200a6006708e00a5007f03d000200a403c000500a3120000c00a206f002600a106500a00056047009f0060053009e006a03e0003009d0bc0014009c05a001b009b046009a005d0a700110093,
  decodeSteps 15 0xce0044007802d00b5004703000b4004803900b3004a038000100b204f001800b1077002f00b006300af005f0c900ae00760b7001e00ad08f00ac0081060002100ab0a2003800aa0cc004500a903700a80054,
  decodeSteps 15 0xb7001e00c508f00c40081089003000c309d00c2007e0e300c1008d0a4003600c00b800bf004f03d00be005a0e5000b00bd121004000bc0f900bb007213500ba0082062002300b90ba003e00b80c800b7006d,
  decodeSteps 15 0x73002a00d40f9003e00d304b00d2006106800d1007410f001700d00bc001f008a10b00b600ce02d00cd004703400cc0049038000100cb0b300ca005704f001800c9077002f00c806300c7005f0b500c60077,
  decodeSteps 15 0x3700e30053120000c00e205a001a00e104600e0005d0530011006a02d00de0047038000100dd0b300dc00570fa00db0085050001900da07800d900620f6002c00d807c002d00d70ba00d6007a0e200d5008c,
  decodeSteps 15 0x8a003300f20a4003b00f10f6004300f00b800ef004f0b200ee00800e2003c008c07400df00ec03900eb004a0fa00ea00850a700e9008604a001500e805e00e7005e0b2001d00e608a00e5008006000e4004c,
  decodeSteps 15 0x30010100480390100004a0a700ff00860cc00fe006709000fd006803c000500fc033000800fb07000fa005106500f90056062002400f807d002900f70c800f6006d0a000f5006e12200f4007c10e00f3007d,
  decodeSteps 15 0x600110004c037010f005308b0004010e120000c010d0670022010c0c7010b0063053010a006a0cd0109007004600110108047001401070e2004101060e30042010501e0104008e0290000008f05200ed0102,
  decodeSteps 15 0x2d011f0047030011e0048039011d004a0380001011c0b3011b00570fa011a00850a70119008610f011800880bc01170089068001f01160f9011500740ba003e01140ce0113007807c0112007a074002d0111,
  decodeSteps 15 0x8e012e007f06f0026012d1210034012c047012b0060068012a00730b8001301290bc001f012803d0127005913701260089052000201250650024012403c012300560900005006813600cf012113701030120,
  decodeSteps 15 0x3e013d005b0530003006a02d013b0047030013a00480c70139006408b0138006503700040137060013600540e3004201350c8004401340620133006d10b0132008d063002101310a20038013004f012f005f,
  decodeSteps 15 0xfa002d014c136014b00850a7014a008707d00290149077002f01480c9014700760b5014600771220145007c10e0144007d08f003501430a5003901420cd0141006f0b701400081120003f013f10c0046013e,
  decodeSteps 15 0xb7015b00810f6003d015a0e20041008c04d012201580ce013c015702d0156004703001550048034015400490c70153006408b015200650370004015103300070150070014f0051074014e005307c014d0079,
  decodeSteps 15 0xe4016a00690530169006a038000101680330007016703c000a016607001650051065016400560b3016300570460011016207d0029016105a0160005d10e015f007d08f001b015e0a50039015d0cd015c006f,
  decodeSteps 15 0x3e00030179136017800860bc01770093068001f0176077002f0175121017400730b50040007702d017200470300171004803401700049039016f004a08b0004016e120000c016d0c7016c006304d016b0065,
  decodeSteps 15 0x13501880082038000e01870c9004500940a70173018502d01840047030018300480390182004a1240181008b08b00040180120000c017f03d000d017e0b8017d005904d017c0065053017b006a0380001017a,
  decodeSteps 15 0x33000701970e3004201960c80044019510b0194008d063002101930a20038019204f0191005f08e0190007f06f0026018f047018e00600b80013018d03d018c00590520002018b0e5000b018a0cc01890067,
  decodeSteps 15 0xc901a6007610e01a5007d0a5003901a40cd01a3006f06701a2007110f002201a110c004601a003e019f005b0bc019e008a0530003019d068001f009002d019b0047034019a00490390199004a06001980054,
  decodeSteps 15 0x50001901b5078002800620ce019c01b302d01b2004703401b1004907401b0005306001af0054033000701ae07001ad005107c01ac00790fa002d01ab13601aa00850a701a9008707d002901a8077002f01a7,
  decodeSteps 15 0x8b01c4006304d01c30064038000101c20b301c10057033000801c007001bf00510ce004401be0ba01bd00780f9003e01bc12101bb007206801ba00740bc001f01b908e003401b80a201b7007f13701b60089,
  decodeSteps 15 0x53000301d3092000601d212001d1006a13501d000830e501cf008403d000b01ce063002301cd0a2003a01cc0b801cb005904f01ca005f08e01c9007f047001301c806f0026006002d01c6004703901c5004a,
  decodeSteps 15 0x6701e2007010f002201e110e003901e007d01df007d0bc01de008a068001f01dd0a70029009902d01db004703001da004803401d900490a001d8006c06201d7006d0c901d6009110c004601d503e01d4005b,
  decodeSteps 15 0x13701f1008910f01f0008a067002201ef062002401ee0a001ed006e0a501ec007110e003901eb122003b007b0c801c701e90cd01dc01e803901e7004a06001e60054033000801e507001e400510a501e3006f,
  decodeSteps 15 0xb50040020007701ff007707c01fe007a0fa002d01fd136002f008502d01fb004703001fa004806001f9005409001f8006605201f7006703d000201f603c000501f506501f400560a401f3005a0bc001f01f2,
  decodeSteps 15 0x370186020f0c701b4020e0cc01ea020d06801fc020c02d020b0047074020a005304d02090064038000102080b3020700570520206006703d000202050b802040059121020300730f9020200740ba003e0201,
  decodeSteps 15 0xe5021e0082092021d00830330007021c03d000b021b070021a00510a40219005a0f9003e0218121021700720680216007405a001c021508e003402140460213005d0a20212007f050001001b50d101590210,
  decodeSteps 15 0x73002b022d0e30042022c04b022b006110b022a008d04f001602290630021005f02d02270047034022600490390225004a0b30224004e0380223005804d00010222135000e02210c70220006408b021f0065,
  decodeSteps 15 0x30023c0048039023b004a038023a005804d00010239135000e02380c70237006408b023600650e502350082092023400830370004023303e000602320600231005410c0230005b0ce022f007807c022e007a,
  decodeSteps 15 0x4a0015024b05e001d005e02d0249004703002480048034024700490390246004a03c02450055090000502440e4000a024304d00010242135000e0241138000f009809f0211023f0ba0228023e02d023d0047,
  decodeSteps 15 0x53025a006b03d0002025903e0003025803300080257070025600510a40255005a10c0254005b0a2003a0253122003b025207d0251007c08e0250007f0a70029024f08a0032024e0b2024d00800fa024c0087,
  decodeSteps 15 0xb5026900921370024026812100400267068026600730bc001f008902d0264004703002630048034026200490390261004a03c026000550900005025f0e4000a025e0cc025d0066052025c0068120025b0069,
  decodeSteps 15 0x3002780048034027700490390276004a0650275004d03c02740055090000502730e4000a02720cc0271006605202700068120026f006903d0002026e0330008026d037000c026c0b8026b0059062026a006e,
  decodeSteps 15 0x74028700530b3028600570cd004602850a50284006f0670283007005e0020028209d0037028104a0280005e089027f007e0470012027e06f002500600790240027c038024a027b0a00265027a02d02790047,
  decodeSteps 15 0x460010029605a001b005d02d02940047030029300480390292004a10c0291005003e0290005c0530003028f0920006028e120028d006a0e4028c006b135028b00830e5028a0084037000c0289038000e0288,
  decodeSteps 15 0x92000602a512002a4006a0e402a3006b13502a200830e502a1008403c000a02a003d000b029f065029e00560a4029d005a0b5029c0075077029b0076078002e029a0b7003f02990500298006208f02970081,
  decodeSteps 15 0x3402b4004903902b3004a03302b200520c7000702b10cc000802b0053000302af092000602ae0d1000900970f8027d02ac0c9029502ab02d02aa004703002a9004803402a8004903e02a7005c053000302a6,
  decodeSteps 15 0x38000102c303d000202c2037000402c107402c000530b302bf0057089003102be0ba003e02bd07c02bc007a09d02bb007e073002702ba0fa002d02b904b02b8006110f0017009602d02b6004703002b50048,
  decodeSteps 15 0xb5004002d20cd02d1006f0c90046007502d02cf004703002ce004803402cd004903902cc004a07002cb004b03302ca00520c7000702c90cc000802c808b02c7006304d02c6006409002c5006605202c40067,
  decodeSteps 15 0xcc000802e108b02e0006304d02df006409002de006605202dd0067038000102dc03d000202db037000402da03c000502d909f02d800580b802d7005910c02d6005b12102d5007210e02d400950a5003902d3,
  decodeSteps 9 0x5c02ad02ea03e02b702e90f902d002e802d02e7004703002e6004803402e5004903902e4004a03302e300520c7000702e2].flatten

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case1InputsValid :
    checkInputs case1Supports case1Inputs = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case1Verified :
    verify 10 (case1Inputs.map GraphClause.interpret) case1Proof 747 = true := by decide +kernel

def case2Supports : Fin 21 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4, 5, 6}, {0, 1, 2}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

private def case2Inputs : List GraphClause := [
  GraphClause.triangle 2 5 20,
  GraphClause.triangle 2 7 13,
  GraphClause.triangle 2 7 18,
  GraphClause.triangle 2 7 20,
  GraphClause.triangle 2 9 11,
  GraphClause.triangle 2 9 16,
  GraphClause.triangle 2 11 18,
  GraphClause.triangle 2 11 19,
  GraphClause.triangle 2 13 16,
  GraphClause.triangle 2 14 16,
  GraphClause.triangle 3 4 14,
  GraphClause.triangle 3 4 20,
  GraphClause.triangle 3 6 13,
  GraphClause.triangle 3 6 18,
  GraphClause.triangle 3 6 20,
  GraphClause.triangle 3 9 10,
  GraphClause.triangle 3 9 15,
  GraphClause.triangle 3 10 18,
  GraphClause.triangle 3 10 19,
  GraphClause.triangle 3 13 15,
  GraphClause.triangle 3 14 15,
  GraphClause.triangle 4 7 12,
  GraphClause.triangle 4 7 17,
  GraphClause.triangle 4 8 11,
  GraphClause.triangle 4 8 16,
  GraphClause.triangle 4 8 20,
  GraphClause.triangle 4 11 19,
  GraphClause.triangle 4 12 19,
  GraphClause.triangle 4 14 16,
  GraphClause.triangle 4 14 17,
  GraphClause.triangle 5 6 17,
  GraphClause.triangle 5 8 10,
  GraphClause.triangle 5 8 15,
  GraphClause.triangle 5 8 20,
  GraphClause.triangle 5 10 17,
  GraphClause.triangle 5 12 15,
  GraphClause.triangle 5 12 19,
  GraphClause.triangle 5 14 15,
  GraphClause.triangle 5 14 17,
  GraphClause.triangle 6 12 16,
  GraphClause.triangle 6 12 18,
  GraphClause.triangle 6 13 16,
  GraphClause.triangle 6 13 17,
  GraphClause.triangle 7 12 15,
  GraphClause.triangle 7 12 18,
  GraphClause.triangle 7 13 15,
  GraphClause.triangle 7 13 17,
  GraphClause.triangle 8 10 16,
  GraphClause.triangle 8 10 18,
  GraphClause.triangle 8 11 15,
  GraphClause.triangle 8 11 18,
  GraphClause.triangle 8 13 15,
  GraphClause.triangle 9 10 16,
  GraphClause.triangle 9 10 17,
  GraphClause.triangle 9 11 15,
  GraphClause.triangle 9 11 17,
  GraphClause.triangle 9 12 15,
  GraphClause.triangle 9 12 16,
  GraphClause.hall {1, 2, 3, 6, 8} 0x200000000000000000,
  GraphClause.hall {1, 2, 3, 7, 8} 0x2000000000000,
  GraphClause.hall {1, 2, 3, 10, 12} 0x2000000000000000000,
  GraphClause.hall {1, 2, 3, 11, 12} 0x20000000000000,
  GraphClause.hall {1, 2, 3, 15, 17} 0x40000000000000000000,
  GraphClause.hall {1, 2, 3, 16, 17} 0x400000000000000,
  GraphClause.hall {1, 2, 3, 4, 5} 0x80000800000000000,
  GraphClause.hall {1, 2, 6, 8, 10, 12} 0x400000000040000000000000000000000000000000000,
  GraphClause.hall {1, 2, 6, 8, 15, 17} 0x8000000000800000000000000000000000000000000000,
  GraphClause.hall {1, 2, 10, 12, 15, 17} 0x8000000000800000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {1, 3, 7, 8, 11, 12} 0x800008000000000000000000000000000000000000000,
  GraphClause.hall {1, 3, 11, 12, 16, 17} 0x10000100000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {2, 4, 6, 8, 9} 0x100000000008000000000000,
  GraphClause.hall {2, 4, 10, 12, 13} 0x1000000000080000000000000,
  GraphClause.hall {2, 4, 15, 17, 18} 0x20000000001000000000000000,
  GraphClause.hall {2, 6, 8, 10, 14} 0x400000000000000000000000000000100000000000000,
  GraphClause.hall {2, 6, 8, 12, 14} 0x40000000000000000000100000000000000,
  GraphClause.hall {2, 6, 8, 15, 19} 0x8000000000000000000000000000002000000000000000,
  GraphClause.hall {2, 6, 8, 17, 19} 0x800000000000000000002000000000000000,
  GraphClause.hall {2, 10, 12, 15, 20} 0x8000000000000000000000000000000000000000000000000004000000000000000,
  GraphClause.hall {2, 10, 12, 17, 20} 0x800000000000000000000000000000000000000004000000000000000,
  GraphClause.hall {3, 5, 7, 8, 9} 0x20000000001000000000000000000,
  GraphClause.hall {3, 5, 11, 12, 13} 0x200000000010000000000000000000,
  GraphClause.hall {3, 5, 16, 17, 18} 0x4000000000200000000000000000000,
  GraphClause.hall {3, 7, 8, 11, 14} 0x800000000000000000000000020000000000000000000,
  GraphClause.hall {3, 7, 8, 12, 14} 0x8000000000000000000020000000000000000000,
  GraphClause.hall {3, 7, 8, 16, 19} 0x10000000000000000000000000400000000000000000000,
  GraphClause.hall {3, 7, 8, 17, 19} 0x100000000000000000000400000000000000000000,
  GraphClause.hall {3, 11, 12, 16, 20} 0x10000000000000000000000000000000000000000000000800000000000000000000,
  GraphClause.hall {4, 5, 6, 7, 9} 0x8000080000000000000000000000,
  GraphClause.hall {4, 5, 10, 11, 13} 0x80000800000000000000000000000,
  GraphClause.hall {4, 5, 15, 16, 18} 0x1000010000000000000000000000000,
  GraphClause.hall {4, 6, 9, 10, 13} 0x80000000000000080000000000000000000000000000000000,
  GraphClause.hall {4, 6, 9, 10, 14} 0x80000000000000000000000004000000000000000000000000,
  GraphClause.hall {4, 6, 9, 13, 14} 0x80000000004000000000000000000000000,
  GraphClause.hall {4, 6, 9, 15, 18} 0x1000000000000001000000000000000000000000000000000000,
  GraphClause.hall {4, 6, 9, 15, 19} 0x1000000000000000000000000080000000000000000000000000,
  GraphClause.hall {4, 6, 9, 18, 19} 0x1000000000080000000000000000000000000,
  GraphClause.hall {4, 10, 13, 15, 18} 0x1000000000000001000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {4, 10, 13, 15, 20} 0x1000000000000000000000000000000000000000000000100000000000000000000000000,
  GraphClause.hall {5, 7, 9, 11, 13} 0x100000000010000000000000000000000000000000000000000,
  GraphClause.hall {5, 7, 9, 11, 14} 0x100000000000000000000800000000000000000000000000000,
  GraphClause.hall {5, 7, 9, 13, 14} 0x10000000000800000000000000000000000000000,
  GraphClause.hall {5, 7, 9, 16, 18} 0x2000000000200000000000000000000000000000000000000000,
  GraphClause.hall {5, 7, 9, 18, 19} 0x200000000010000000000000000000000000000000,
  GraphClause.hall {5, 11, 13, 16, 18} 0x2000000000200000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {5, 11, 13, 16, 20} 0x2000000000000000000000000000000000000000020000000000000000000000000000000,
  GraphClause.hall {5, 11, 13, 18, 20} 0x200000000000000000000000000000020000000000000000000000000000000,
  GraphClause.hall {6, 7, 15, 16, 19} 0x40000400000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 15, 19} 0x200000000000000000002000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 15, 20} 0x200000000000000000000000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 19, 20} 0x2000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 16, 19} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 16, 20} 0x400000000000000000000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 19, 20} 0x400000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {8, 9, 12, 13, 14} 0x200002000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 9, 17, 18, 19} 0x4000040000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 17, 19} 0x800000000080000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 17, 20} 0x800000000000000000000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 19, 20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {10, 11, 15, 16, 20} 0x40000400000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {12, 13, 17, 18, 20} 0x4000040000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 6, 7, 8, 9, 14, 16, 19} 0x400000000000000000000000002000010000000000400000000000000000000000000000000000,
  GraphClause.hall {2, 6, 8, 10, 15, 20} 0x108400000004000000000000000000004000000000000000,
  GraphClause.hall {4, 11, 15, 16, 18, 20} 0x240000000000000000000000000000000000110800000000000000000000000]

set_option maxRecDepth 12000 in
private def case2Proof : List Step := [
  decodeSteps 15 0x330005008805c008700460730022008605f008500580b30017008409f0083004404d00820052043000a00810600015008010b002b007f02f007e0040037007d004703e007c004d07d0000007b12100080068,
  decodeSteps 15 0xfa0097007003d000700960b70031004b0450094003a03a0093003f08e002700920a20091006a051000d009010e0028008f07a008e0051122008d007706f001e008c08b002a008b05b008a00570620089005c,
  decodeSteps 15 0x3100a6003b03500a5003d08e002700a40a200a3006a10e002800a212200a1007708b002a00a00c7009f005a0e20034009e0f6009d007610b009c004303e009b004e0a70003009a09f002b00990b300980044,
  decodeSteps 15 0x3c000200b506500b400480a4001600b3137001d00b205200b100550bc00b000740e5001200af07d002100ae12100ad006813500ac006b037000800ab04d001400aa06000a9004709f001500530e3009500a7,
  decodeSteps 15 0x4900c4003c04e00c3003e03a00c2003f051000d00c110e002800c007a00bf005112200be007706f001e00bd08b002a00bc05b00bb00570c700ba005a06200b9005c048000f00b807100b7004f0a500b60065,
  decodeSteps 15 0x38000900d30b200d2004910b00d1004d09f002b00d00b300cf004404d00ce0053135001400cd0f6003100cc0e500cb006b0e200ca0076052001200c90b8002f00540cd00a800c704500c6003a03100c5003b,
  decodeSteps 15 0x780023005908f00c800e103100e0003b04900df003c03500de003d04e00dd003e03a00dc003f08e002700db0a200da006a0b700d9004203d00d8004c0fa000700d713600d6006e0a700d5007003e000300d4,
  decodeSteps 15 0xa0002d00f10b7003300f003d00ef004b07500ee00500c800ed00620fa000700ec0f6003600eb13600ea006e0a700e900700e200e8007603e000300e70c7003400e610b00e5004d06200e4005b064001c00e3,
  decodeSteps 15 0x1370100007410f00ff0075060001b00fe077002600fd03700fc00470a00001006403100fa003b03500f9003d04e00f8003e08e002700f70a200f6006a0cc00f5005d0c9003900f40b500f3007104c001300f2,
  decodeSteps 15 0xb70020010f03d010e004b0fa0007006e12000fb010c031010b003b049010a003c03a0109003f0670108005f0330005010705c010600460e40105006006801040061051001101030bc0019010207a01010051,
  decodeSteps 15 0x35011e003d04e011d003e03a011c003f0cc011b005d0480010011a0710119004f033000401180f60036011705c011600460e201150076064001801140b2002f0113038011200490780111005913600090110,
  decodeSteps 15 0xcc012d005d0480010012c071012b004f0330004012a05c012900460520128005413601270078038000901260e5001201250b2012400491350123006b04d00140122073001f01210b30120005205f00170058,
  decodeSteps 15 0x77013c00630370001013b120002d013a060013900470e4013800600510011013710f001b013607a01350051137002600730b8011f01330490132003c0350131003d04e0130003e03a012f003f08e0027012e,
  decodeSteps 15 0xc8014b0062077014a0064033000401490780025014805c014700460640018005909000e201450cd010d01440c8013401430310142003b0490141003c08e002701400a2013f006a067013e005f0a0013d0062,
  decodeSteps 15 0x2f015a004003e000000790450158003a0490157003c0350156003d05301550056092000e01541350153006c0e50152006d052001201510b8015000540a4014f005510e0028014e122014d00770a0002e014c,
  decodeSteps 15 0xf6003601690ce0037016805c016700460ba016600720e20165007605f00170164064001801630b2002f01620f9003201610780160005907d015f0069068015e007a043000b015d0bc0019015c0b70020015b,
  decodeSteps 15 0x350178003d04e0177003e0f80176004505301750056092000e01741350173006c0e50172006d0520012017104d001401700b3016f00520b8016e00540cc016d005d0480010016c071016b004f0330004016a,
  decodeSteps 15 0x9f018700530b8018600540a4018500550a0018400620770183006307800250182122002e01810640180005910e017f007705c0018017e0a5002c017d033017c00460cd00050065045017a003a0490179003c,
  decodeSteps 15 0x480196004f0c7000f005b10c01460194090015901930c8017b01920450191003a0490190003c04e018f003e03a018e003f053018d0056092000e018c135018b006c0e5018a006d0520012018904d00140188,
  decodeSteps 15 0x121002901a5122002a01a407501a300500f901a2006707d01a1006810e01a0007703c0006019f0a5002c019e065019d004807c019c006610f0024019b137019a00730bc01990075062001d019807100210197,
  decodeSteps 15 0x3101b4003b04901b3003c03501b2003d03a01b1003f03801b0004a136000901af0fa01ae006e0a701ad006f03e000301ac03d000701ab08f01aa004c10b01a9004d0a2002b01a808e01a7006a04c000c01a6,
  decodeSteps 15 0xe301c3004e0c701c2005a048000f01c10ce003501c007101bf004f0ba01be0072073001f01bd0e4003001bc05f01bb005812001ba0060067001a01b90b5003301b80cc01b7005e0c90038007104501b5003a,
  decodeSteps 15 0xb700d0004b08b01b601d103101d0003b04901cf003c03501ce003d03a01cd003f0b201cc004103801cb004a136000901ca0fa01c9006e0a701c8006f03e000301c703d000701c60b701c5004b10b01c4004d,
  decodeSteps 11 0x8a019501dd09f01d201dc04901db003c03501da003d04e01d9003e03a01d8003f0b201d7004103801d6004a136000901d50fa01d4006e03d000701d3].flatten

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case2InputsValid :
    checkInputs case2Supports case2Inputs = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case2Verified :
    verify 9 (case2Inputs.map GraphClause.interpret) case2Proof 478 = true := by decide +kernel

def case3Supports : Fin 21 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4, 5, 6}, {0, 1, 2}, {0, 1, 3}, {1, 2}, {0, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

private def case3Inputs : List GraphClause := [
  GraphClause.triangle 3 4 14,
  GraphClause.triangle 3 4 19,
  GraphClause.triangle 3 6 13,
  GraphClause.triangle 3 6 18,
  GraphClause.triangle 3 6 20,
  GraphClause.triangle 3 9 10,
  GraphClause.triangle 3 9 15,
  GraphClause.triangle 3 10 18,
  GraphClause.triangle 3 10 19,
  GraphClause.triangle 3 13 15,
  GraphClause.triangle 3 14 15,
  GraphClause.triangle 4 7 12,
  GraphClause.triangle 4 7 17,
  GraphClause.triangle 4 7 20,
  GraphClause.triangle 4 8 11,
  GraphClause.triangle 4 8 16,
  GraphClause.triangle 4 11 19,
  GraphClause.triangle 4 12 16,
  GraphClause.triangle 4 14 16,
  GraphClause.triangle 5 6 11,
  GraphClause.triangle 5 6 16,
  GraphClause.triangle 5 7 10,
  GraphClause.triangle 5 7 15,
  GraphClause.triangle 5 10 16,
  GraphClause.triangle 5 11 15,
  GraphClause.hall {1, 2, 3, 4, 5} 0x80000000000000000,
  GraphClause.hall {1, 3, 6, 7, 8} 0x200000000000000000,
  GraphClause.hall {1, 3, 10, 11, 12} 0x2000000000000000000,
  GraphClause.hall {1, 3, 15, 16, 17} 0x40000000000000000000,
  GraphClause.hall {2, 4, 6, 7, 9} 0x80000000000000000000000,
  GraphClause.hall {2, 4, 10, 11, 13} 0x800000000000000000000000,
  GraphClause.hall {2, 4, 15, 16, 18} 0x10000000000000000000000000,
  GraphClause.hall {1, 3, 7, 8, 16, 17} 0x10000100000000000000000000000000000000000000000,
  GraphClause.hall {2, 4, 6, 9, 10, 13} 0x80000000000000080000000000000000000000000000000000,
  GraphClause.hall {2, 4, 6, 9, 15, 18} 0x1000000000000001000000000000000000000000000000000000,
  GraphClause.hall {3, 5, 7, 8, 9} 0x10000000001000000000000000000,
  GraphClause.hall {3, 5, 11, 12, 13} 0x100000000010000000000000000000,
  GraphClause.hall {3, 5, 16, 17, 18} 0x2000000000200000000000000000000,
  GraphClause.hall {3, 7, 8, 11, 14} 0x800000000000000000000000020000000000000000000,
  GraphClause.hall {3, 7, 8, 12, 14} 0x8000000000000000000020000000000000000000,
  GraphClause.hall {3, 7, 8, 16, 19} 0x10000000000000000000000000400000000000000000000,
  GraphClause.hall {3, 7, 8, 17, 19} 0x100000000000000000000400000000000000000000,
  GraphClause.hall {3, 11, 12, 16, 20} 0x10000000000000000000000000000000000000000000000800000000000000000000,
  GraphClause.hall {4, 5, 6, 8, 9} 0x8000100000000000000000000000,
  GraphClause.hall {4, 5, 10, 12, 13} 0x80001000000000000000000000000,
  GraphClause.hall {4, 5, 15, 17, 18} 0x1000020000000000000000000000000,
  GraphClause.hall {4, 6, 9, 13, 14} 0x80000000004000000000000000000000000,
  GraphClause.hall {4, 6, 9, 15, 19} 0x1000000000000000000000000080000000000000000000000000,
  GraphClause.hall {4, 6, 9, 18, 19} 0x1000000000080000000000000000000000000,
  GraphClause.hall {4, 10, 13, 15, 20} 0x1000000000000000000000000000000000000000000000100000000000000000000000000,
  GraphClause.hall {4, 10, 13, 18, 20} 0x1000000000000000000000000000000100000000000000000000000000,
  GraphClause.hall {6, 7, 10, 11, 14} 0x2000020000000000000000000000000000000000,
  GraphClause.hall {6, 7, 15, 16, 19} 0x40000400000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 15, 19} 0x200000000000000000002000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 15, 20} 0x200000000000000000000000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 16, 20} 0x400000000000000000000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 19, 20} 0x400000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {10, 11, 15, 16, 20} 0x40000400000000000000000000000000000000000000000000000000000000]

set_option maxRecDepth 12000 in
private def case3Proof : List Step := [
  decodeSteps 15 0x7400470024065000c00460780045002d0f6001800440e200430039051000300420790041002507300170040060003f002c09f000b003e10c0011003d04d003c0027053003b002a0920004003a135000a0036,
  decodeSteps 15 0xb8005600280a700550038068000d005405c000f00530a20016005206f0051002b0e40050003208e004f00340510007004e07900140025045004c001a04e004b001c05b004a001d0640049001f04c00020048,
  decodeSteps 15 0x90004d0065043006400190490063001b04e0062001c05b0061001d05f0060001e064005f001f065000c005e078005d002d0cc005c0022067005b00300520001005a048000600590fa0010005807000570023,
  decodeSteps 15 0x5200740029067000100730e50008007205c000f007106f0070002b0cc006f002f135006e00350480006006d04d000a006c0890013006b070006a002309f0069002709d00680033060000b00670730015002c,
  decodeSteps 15 0x1200083003104c0009008209d0015008107400800024089001300330a40066007e043007d0019045007c001a049007b001b04e007a001c05b0079001d0640078001f04c00020077074007600240b800750020,
  decodeSteps 15 0x640092001f0c7009100210620090002e04d0000008f0480005008e1360012008d070008c00230b3008b002609f008a00270a700890037060000b0088068000d008705c000e008606f0085002b0730084002c,
  decodeSteps 6 0x8b007f0098043009700190490096001b04e0095001c05b0094001d05f0093001e].flatten

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case3InputsValid :
    checkInputs case3Supports case3Inputs = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case3Verified :
    verify 8 (case3Inputs.map GraphClause.interpret) case3Proof 153 = true := by decide +kernel

def case4Supports : Fin 21 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4, 5, 6}, {0, 1, 2}, {0, 3, 4}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

private def case4Inputs : List GraphClause := [
  GraphClause.triangle 3 4 14,
  GraphClause.triangle 3 4 19,
  GraphClause.triangle 3 7 13,
  GraphClause.triangle 3 7 18,
  GraphClause.triangle 4 8 12,
  GraphClause.triangle 4 8 17,
  GraphClause.triangle 5 7 12,
  GraphClause.triangle 5 7 17,
  GraphClause.triangle 6 10 16,
  GraphClause.triangle 6 11 15,
  GraphClause.triangle 9 10 16,
  GraphClause.triangle 9 11 15,
  GraphClause.hall {1, 3, 4, 5, 6} 0x80000000000000000,
  GraphClause.hall {1, 3, 7, 8, 9} 0x400000000000000000,
  GraphClause.hall {2, 4, 7, 10, 13} 0x10000000000000000000000000000000000000000,
  GraphClause.hall {2, 4, 7, 10, 14} 0x4000000000000000000000000,
  GraphClause.hall {2, 4, 7, 15, 18} 0x200000000000000000000000000000000000000000,
  GraphClause.hall {2, 4, 7, 15, 19} 0x80000000000000000000000000,
  GraphClause.hall {1, 2, 4, 5, 7, 8} 0x10000100000000000000000000000,
  GraphClause.hall {3, 5, 6, 11, 13} 0x20000000000000010000000000000000000,
  GraphClause.hall {3, 5, 6, 12, 13} 0x200000000010000000000000000000,
  GraphClause.hall {3, 5, 6, 16, 18} 0x400000000000000200000000000000000000,
  GraphClause.hall {3, 5, 6, 17, 18} 0x4000000000200000000000000000000,
  GraphClause.hall {3, 8, 9, 11, 14} 0x100000000000000000000000000000020000000000000000000,
  GraphClause.hall {3, 8, 9, 12, 14} 0x1000000000000000000000000020000000000000000000,
  GraphClause.hall {3, 8, 9, 16, 19} 0x2000000000000000000000000000000400000000000000000000,
  GraphClause.hall {3, 8, 9, 17, 19} 0x20000000000000000000000000400000000000000000000,
  GraphClause.hall {4, 6, 10, 12, 13} 0x10000000001000000000000000000000000,
  GraphClause.hall {4, 6, 15, 17, 18} 0x200000000020000000000000000000000000,
  GraphClause.hall {7, 9, 10, 12, 14} 0x80000000008000000000000000000000000000000000000000,
  GraphClause.hall {7, 9, 15, 17, 19} 0x1000000000100000000000000000000000000000000000000000,
  GraphClause.hall {10, 11, 15, 16, 20} 0x40000400000000000000000000000000000000000000000000000000000000]

set_option maxRecDepth 12000 in
private def case4Proof : List Step := [
  decodeSteps 15 0x67002d001104d0000002c0520001002b04c0002002a051000300290890028001308e002700150b4002600180b90025001a06000040024065000500230880022001b08d0021001c0e2000800200f60009001f,
  decodeSteps 15 0x7a003c00160c8003b00170cd003a00190700039001209f000600380a4000700370c70036001d0cc0035001e0e2000a00340f6000b001f0430032000c0460031000d0a00030000e062002f000f0a5002e0010,
  decodeSteps 12 0x5c003300480430047000c0460046000d0a00045000e0620044000f0a5004300100670042001104d000000410520001004004c0002003f0510003003e075003d0014].flatten

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case4InputsValid :
    checkInputs case4Supports case4Inputs = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case4Verified :
    verify 7 (case4Inputs.map GraphClause.interpret) case4Proof 73 = true := by decide +kernel

def case5Supports : Fin 21 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4, 5, 6}, {0, 1, 3}, {0, 2, 4}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

private def case5Inputs : List GraphClause := [
  GraphClause.triangle 3 7 13,
  GraphClause.triangle 3 7 18,
  GraphClause.triangle 4 11 19,
  GraphClause.triangle 4 14 16,
  GraphClause.triangle 5 9 10,
  GraphClause.triangle 5 10 17,
  GraphClause.triangle 5 12 15,
  GraphClause.triangle 6 8 20,
  GraphClause.triangle 7 12 18,
  GraphClause.triangle 7 13 17,
  GraphClause.hall {1, 4, 5, 10, 13} 0x80000000000000000000000000000,
  GraphClause.hall {1, 4, 5, 11, 13} 0x800000000000000000000000,
  GraphClause.hall {1, 4, 5, 15, 18} 0x1000000000000000000000000000000,
  GraphClause.hall {1, 4, 5, 16, 18} 0x10000000000000000000000000,
  GraphClause.hall {2, 3, 7, 8, 9} 0x400000000000000000,
  GraphClause.hall {2, 7, 9, 10, 14} 0x80000000000000000000000000000000000000000000000000,
  GraphClause.hall {2, 7, 9, 12, 14} 0x8000000000000000000000000000000000000000,
  GraphClause.hall {2, 7, 9, 17, 19} 0x100000000000000000000000000000000000000000,
  GraphClause.hall {3, 5, 6, 8, 9} 0x4000040000000000000000000000000000,
  GraphClause.hall {3, 5, 6, 12, 13} 0x200000000010000000000000000000,
  GraphClause.hall {3, 5, 6, 17, 18} 0x4000000000200000000000000000000,
  GraphClause.hall {4, 7, 10, 13, 14} 0x10000000000000004000000000000000000000000,
  GraphClause.hall {4, 7, 15, 18, 19} 0x200000000000000080000000000000000000000000,
  GraphClause.hall {6, 12, 13, 17, 20} 0x4000000000000000000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {6, 12, 13, 18, 20} 0x40000000000000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {8, 11, 14, 16, 19} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 11, 14, 16, 20} 0x400000000000000000000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 11, 14, 19, 20} 0x400000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {10, 12, 15, 17, 20} 0x8000000000800000000000000000000000000000000000000000000000000000000]

set_option maxRecDepth 12000 in
private def case5Proof : List Step := [
  decodeSteps 15 0x720004002a0860029001210b000600280e30027001c07a00050026051002500140a500010024067002300160fa00020022136002100190bc0020001b0620003001f0920007001e0a0001d001512200090017,
  decodeSteps 15 0x6200390015136000300380fa003700190bc0036001a06700020035092000700340a50033001610e000800180730031000a05f0030000b078002f000c064002e000d046002d000e0c7002c000f0a4002b0011,
  decodeSteps 11 0x75003200440730043000a05f0042000b0640041000d0460040000e0c7003f000f09f003e00100720004003d086003c001204c003b00130a00000003a].flatten

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case5InputsValid :
    checkInputs case5Supports case5Inputs = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case5Verified :
    verify 7 (case5Inputs.map GraphClause.interpret) case5Proof 69 = true := by decide +kernel

def case6Supports : Fin 21 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4, 5, 6}, {0, 1, 2}, {3, 4, 5}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

private def case6Inputs : List GraphClause := [
  GraphClause.triangle 3 8 14,
  GraphClause.triangle 3 8 20,
  GraphClause.triangle 3 10 12,
  GraphClause.triangle 3 12 19,
  GraphClause.triangle 4 7 14,
  GraphClause.triangle 4 7 20,
  GraphClause.triangle 4 10 11,
  GraphClause.triangle 4 11 19,
  GraphClause.triangle 5 9 12,
  GraphClause.triangle 5 9 16,
  GraphClause.triangle 5 9 20,
  GraphClause.triangle 5 13 16,
  GraphClause.triangle 5 13 19,
  GraphClause.triangle 6 9 11,
  GraphClause.triangle 6 9 15,
  GraphClause.triangle 6 9 20,
  GraphClause.triangle 6 13 15,
  GraphClause.triangle 6 13 19,
  GraphClause.triangle 7 13 18,
  GraphClause.triangle 7 14 17,
  GraphClause.triangle 8 13 18,
  GraphClause.triangle 9 11 18,
  GraphClause.triangle 9 12 18,
  GraphClause.triangle 10 11 16,
  GraphClause.triangle 10 12 15,
  GraphClause.triangle 10 12 17,
  GraphClause.hall {1, 3, 4, 7, 9} 0x80000000000000000000000,
  GraphClause.hall {1, 3, 4, 8, 9} 0x800000000000000000,
  GraphClause.hall {1, 3, 4, 11, 13} 0x800000000000000000000000,
  GraphClause.hall {1, 3, 4, 12, 13} 0x8000000000000000000,
  GraphClause.hall {2, 5, 7, 10, 11} 0x20000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {2, 5, 7, 10, 14} 0x20000000000000000000000000000000000000000,
  GraphClause.hall {2, 6, 8, 10, 12} 0x40000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {2, 6, 8, 10, 14} 0x4000000000000000000000000000000000000000000000,
  GraphClause.hall {1, 3, 7, 9, 11, 13} 0x100000000010000000000000000000000000000000000000000,
  GraphClause.hall {1, 3, 7, 9, 15, 17} 0x1000000000100000000000000000000000000000000000000000,
  GraphClause.hall {1, 4, 8, 9, 12, 13} 0x200002000000000000000000000000000000000000000000000,
  GraphClause.hall {1, 4, 12, 13, 16, 17} 0x2000020000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {2, 5, 6, 11, 12, 14} 0x20000200000000000000000000000000000,
  GraphClause.hall {2, 5, 7, 10, 18, 19} 0x200000000010000000000000000000000000000000,
  GraphClause.hall {2, 5, 11, 14, 18, 20} 0x200000000000000000000000000000020000000000000000000000000000000,
  GraphClause.hall {2, 6, 8, 10, 18, 19} 0x40000000002000000000000000000000000000000000000,
  GraphClause.hall {2, 6, 12, 14, 18, 20} 0x40000000000000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {3, 5, 7, 9, 10} 0x40000000002000000000000000000,
  GraphClause.hall {3, 5, 11, 13, 14} 0x400000000020000000000000000000,
  GraphClause.hall {3, 7, 9, 15, 19} 0x1000000000000000000000000000000400000000000000000000,
  GraphClause.hall {3, 11, 13, 15, 20} 0x1000000000000000000000000000000000000000000000000000800000000000000000000,
  GraphClause.hall {4, 6, 8, 9, 10} 0x8000000000400000000000000000000000,
  GraphClause.hall {4, 6, 12, 13, 14} 0x80000000004000000000000000000000000,
  GraphClause.hall {4, 8, 9, 16, 19} 0x2000000000000000000000000080000000000000000000000000,
  GraphClause.hall {4, 12, 13, 16, 20} 0x2000000000000000000000000000000000000000000000100000000000000000000000000,
  GraphClause.hall {5, 6, 15, 16, 18} 0x200002000000000000000000000000000000,
  GraphClause.hall {5, 7, 10, 15, 18} 0x200000000000000200000000000000000000000000000000000000000,
  GraphClause.hall {6, 8, 10, 16, 18} 0x400000000040000000000000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 15, 19, 20} 0x400000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 16, 19, 20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {9, 10, 17, 18, 19} 0x800008000000000000000000000000000000000000000000000000000,
  GraphClause.hall {9, 13, 17, 19, 20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
  GraphClause.hall {11, 12, 15, 16, 20} 0x8000080000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {13, 14, 17, 18, 20} 0x800008000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxRecDepth 12000 in
private def case6Proof : List Step := [
  decodeSteps 15 0x1230049003b0e3001900480cf004700380b5001400460c9004500240750008004410e00160043089004200260920041002a0c8000d00400d1000f003f0a0003e0022124003d003907c000c003c0a500120027,
  decodeSteps 15 0xc8001500220470057001b05f0056001c04b0055001d0dd0054001e0a10053001f0de005200200b60051002104d000000500490002004f05e0006004e072004d002b076004c002c087004b002f1370013004a,
  decodeSteps 15 0x137001300671230066003b0e3001900650cf00640038091006300290e200620035124001100610f7001700600d1005f003910b005e003a07d000a005d0e10018005c0f9005b00280a5005a00340a000120059,
  decodeSteps 15 0x120001000760520075002d0530074002e0bc0001007310f000300370ba0058007105b0070001a04b006f001d0dd006e001e0a1006d001f0de006c00200490002006b0620004006a0720069002b08b00680030,
  decodeSteps 15 0x5f0085001c04b0084001d0dd0083001e0a10082001f0b60081002104d000000800620004007f05e0006007e076007d002c087007c002f08b007b0030121007a0025079000b007908d007800330cc000e0077,
  decodeSteps 15 0x720094002b0760093002c0870092002f0cc0091002308d000e0090079008f00330cd0009008e121000b008d067008c0031068008b00320a70005008a0fa0007003610d0072008805b0087001a0470086001b,
  decodeSteps 11 0xa40089009f05b009e001a047009d001b05f009c001c04b009b001d0dd009a001e0de009900200b60098002104d000000970490002009605e00060095].flatten

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case6InputsValid :
    checkInputs case6Supports case6Inputs = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case6Verified :
    verify 8 (case6Inputs.map GraphClause.interpret) case6Proof 160 = true := by decide +kernel

def case7Supports : Fin 21 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4, 5, 6}, {0, 1, 2, 3}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

private def case7Inputs : List GraphClause := [
  GraphClause.triangle 2 5 14,
  GraphClause.triangle 2 5 19,
  GraphClause.triangle 2 5 20,
  GraphClause.triangle 2 7 13,
  GraphClause.triangle 2 7 18,
  GraphClause.triangle 2 7 20,
  GraphClause.triangle 2 9 11,
  GraphClause.triangle 2 9 16,
  GraphClause.triangle 2 9 20,
  GraphClause.triangle 2 11 18,
  GraphClause.triangle 2 11 19,
  GraphClause.triangle 2 13 16,
  GraphClause.triangle 2 13 19,
  GraphClause.triangle 2 14 16,
  GraphClause.triangle 2 14 18,
  GraphClause.triangle 3 4 14,
  GraphClause.triangle 3 4 19,
  GraphClause.triangle 3 4 20,
  GraphClause.triangle 3 6 13,
  GraphClause.triangle 3 6 18,
  GraphClause.triangle 3 6 20,
  GraphClause.triangle 3 9 10,
  GraphClause.triangle 3 9 15,
  GraphClause.triangle 3 9 20,
  GraphClause.triangle 3 10 18,
  GraphClause.triangle 3 10 19,
  GraphClause.triangle 3 13 15,
  GraphClause.triangle 3 13 19,
  GraphClause.triangle 3 14 15,
  GraphClause.triangle 3 14 18,
  GraphClause.triangle 4 7 12,
  GraphClause.triangle 4 7 17,
  GraphClause.triangle 4 7 20,
  GraphClause.triangle 4 8 11,
  GraphClause.triangle 4 8 16,
  GraphClause.triangle 4 8 20,
  GraphClause.triangle 4 11 17,
  GraphClause.triangle 4 11 19,
  GraphClause.triangle 4 12 16,
  GraphClause.triangle 4 12 19,
  GraphClause.triangle 4 14 16,
  GraphClause.triangle 4 14 17,
  GraphClause.triangle 5 6 12,
  GraphClause.triangle 5 6 17,
  GraphClause.triangle 5 6 20,
  GraphClause.triangle 5 8 10,
  GraphClause.triangle 5 8 15,
  GraphClause.triangle 5 8 20,
  GraphClause.triangle 5 10 17,
  GraphClause.triangle 5 10 19,
  GraphClause.triangle 5 12 15,
  GraphClause.triangle 5 12 19,
  GraphClause.triangle 5 14 15,
  GraphClause.triangle 5 14 17,
  GraphClause.triangle 6 11 17,
  GraphClause.triangle 6 11 18,
  GraphClause.triangle 6 12 16,
  GraphClause.triangle 6 12 18,
  GraphClause.triangle 6 13 16,
  GraphClause.triangle 6 13 17,
  GraphClause.triangle 7 10 17,
  GraphClause.triangle 7 10 18,
  GraphClause.triangle 7 12 15,
  GraphClause.triangle 7 12 18,
  GraphClause.triangle 7 13 15,
  GraphClause.triangle 7 13 17,
  GraphClause.triangle 8 10 16,
  GraphClause.triangle 8 10 18,
  GraphClause.triangle 8 11 15,
  GraphClause.triangle 8 11 18,
  GraphClause.triangle 8 13 15,
  GraphClause.triangle 8 13 16,
  GraphClause.triangle 9 10 16,
  GraphClause.triangle 9 10 17,
  GraphClause.triangle 9 11 15,
  GraphClause.triangle 9 11 17,
  GraphClause.triangle 9 12 15,
  GraphClause.triangle 9 12 16,
  GraphClause.hall {1, 2, 3, 4, 5} 0x80000800000000000,
  GraphClause.hall {1, 2, 3, 6, 7, 8} 0x200002000000000000,
  GraphClause.hall {1, 2, 3, 10, 11, 12} 0x2000020000000000000,
  GraphClause.hall {1, 2, 3, 15, 16, 17} 0x40000400000000000000,
  GraphClause.hall {1, 2, 4, 6, 8, 9} 0x100000000008000000000000,
  GraphClause.hall {1, 2, 4, 10, 12, 13} 0x1000000000080000000000000,
  GraphClause.hall {1, 2, 4, 15, 17, 18} 0x20000000001000000000000000,
  GraphClause.hall {1, 2, 6, 7, 8, 9} 0xa000000000000,
  GraphClause.hall {1, 2, 10, 11, 12, 13} 0xa0000000000000,
  GraphClause.hall {1, 2, 15, 16, 17, 18} 0x1400000000000000,
  GraphClause.hall {1, 3, 5, 7, 8, 9} 0x20000000001000000000000000000,
  GraphClause.hall {1, 3, 5, 11, 12, 13} 0x200000000010000000000000000000,
  GraphClause.hall {1, 3, 5, 16, 17, 18} 0x4000000000200000000000000000000,
  GraphClause.hall {1, 3, 6, 7, 8, 9} 0x1200000000000000000,
  GraphClause.hall {1, 3, 10, 11, 12, 13} 0x12000000000000000000,
  GraphClause.hall {1, 3, 15, 16, 17, 18} 0x240000000000000000000,
  GraphClause.hall {1, 4, 5, 6, 7, 9} 0x8000080000000000000000000000,
  GraphClause.hall {1, 4, 5, 10, 11, 13} 0x80000800000000000000000000000,
  GraphClause.hall {1, 4, 5, 15, 16, 18} 0x1000010000000000000000000000000,
  GraphClause.hall {1, 4, 6, 7, 8, 9} 0x180000000000000000000000,
  GraphClause.hall {1, 4, 10, 11, 12, 13} 0x1800000000000000000000000,
  GraphClause.hall {1, 4, 15, 16, 17, 18} 0x30000000000000000000000000,
  GraphClause.hall {1, 5, 6, 7, 8, 9} 0x28000000000000000000000000000,
  GraphClause.hall {1, 5, 10, 11, 12, 13} 0x280000000000000000000000000000,
  GraphClause.hall {1, 5, 15, 16, 17, 18} 0x5000000000000000000000000000000,
  GraphClause.hall {2, 6, 8, 10, 12} 0x400000000040000000000000000000000000000000000,
  GraphClause.hall {2, 6, 8, 10, 14} 0x400000000000000000000000000000100000000000000,
  GraphClause.hall {2, 6, 8, 12, 14} 0x40000000000000000000100000000000000,
  GraphClause.hall {2, 6, 8, 15, 17} 0x8000000000800000000000000000000000000000000000,
  GraphClause.hall {2, 6, 8, 15, 19} 0x8000000000000000000000000000002000000000000000,
  GraphClause.hall {2, 6, 8, 17, 19} 0x800000000000000000002000000000000000,
  GraphClause.hall {2, 10, 12, 15, 17} 0x8000000000800000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {2, 10, 12, 15, 20} 0x8000000000000000000000000000000000000000000000000004000000000000000,
  GraphClause.hall {2, 10, 12, 17, 20} 0x800000000000000000000000000000000000000004000000000000000,
  GraphClause.hall {3, 7, 8, 11, 12} 0x800008000000000000000000000000000000000000000,
  GraphClause.hall {3, 7, 8, 11, 14} 0x800000000000000000000000020000000000000000000,
  GraphClause.hall {3, 7, 8, 12, 14} 0x8000000000000000000020000000000000000000,
  GraphClause.hall {3, 7, 8, 16, 17} 0x10000100000000000000000000000000000000000000000,
  GraphClause.hall {3, 7, 8, 16, 19} 0x10000000000000000000000000400000000000000000000,
  GraphClause.hall {3, 7, 8, 17, 19} 0x100000000000000000000400000000000000000000,
  GraphClause.hall {3, 11, 12, 16, 17} 0x10000100000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {3, 11, 12, 16, 20} 0x10000000000000000000000000000000000000000000000800000000000000000000,
  GraphClause.hall {3, 11, 12, 17, 20} 0x100000000000000000000000000000000000000000800000000000000000000,
  GraphClause.hall {4, 6, 9, 10, 13} 0x80000000000000080000000000000000000000000000000000,
  GraphClause.hall {4, 6, 9, 10, 14} 0x80000000000000000000000004000000000000000000000000,
  GraphClause.hall {4, 6, 9, 13, 14} 0x80000000004000000000000000000000000,
  GraphClause.hall {4, 6, 9, 15, 18} 0x1000000000000001000000000000000000000000000000000000,
  GraphClause.hall {4, 6, 9, 15, 19} 0x1000000000000000000000000080000000000000000000000000,
  GraphClause.hall {4, 6, 9, 18, 19} 0x1000000000080000000000000000000000000,
  GraphClause.hall {4, 10, 13, 15, 18} 0x1000000000000001000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {4, 10, 13, 15, 20} 0x1000000000000000000000000000000000000000000000100000000000000000000000000,
  GraphClause.hall {4, 10, 13, 18, 20} 0x1000000000000000000000000000000100000000000000000000000000,
  GraphClause.hall {5, 7, 9, 11, 13} 0x100000000010000000000000000000000000000000000000000,
  GraphClause.hall {5, 7, 9, 11, 14} 0x100000000000000000000800000000000000000000000000000,
  GraphClause.hall {5, 7, 9, 13, 14} 0x10000000000800000000000000000000000000000,
  GraphClause.hall {5, 7, 9, 16, 18} 0x2000000000200000000000000000000000000000000000000000,
  GraphClause.hall {5, 7, 9, 16, 19} 0x2000000000000000000010000000000000000000000000000000,
  GraphClause.hall {5, 7, 9, 18, 19} 0x200000000010000000000000000000000000000000,
  GraphClause.hall {5, 11, 13, 16, 18} 0x2000000000200000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {5, 11, 13, 16, 20} 0x2000000000000000000000000000000000000000020000000000000000000000000000000,
  GraphClause.hall {5, 11, 13, 18, 20} 0x200000000000000000000000000000020000000000000000000000000000000,
  GraphClause.hall {6, 7, 10, 11, 14} 0x2000020000000000000000000000000000000000,
  GraphClause.hall {6, 7, 15, 16, 19} 0x40000400000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 15, 19} 0x200000000000000000002000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 15, 20} 0x200000000000000000000000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {6, 10, 14, 19, 20} 0x2000000000000000000004000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 16, 19} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 16, 20} 0x400000000000000000000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {7, 11, 14, 19, 20} 0x400000000000000000000800000000000000000000000000000000000000000,
  GraphClause.hall {8, 9, 12, 13, 14} 0x200002000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 9, 17, 18, 19} 0x4000040000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 17, 19} 0x800000000080000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 17, 20} 0x800000000000000000000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {8, 12, 14, 19, 20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
  GraphClause.hall {9, 13, 14, 18, 19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {9, 13, 14, 18, 20} 0x1000000000000000000000000020000000000000000000000000000000000000000000000000000,
  GraphClause.hall {9, 13, 14, 19, 20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
  GraphClause.hall {10, 11, 15, 16, 20} 0x40000400000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {12, 13, 17, 18, 20} 0x4000040000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 1, 2, 3, 6, 8, 12, 17} 0x840000000000000000200000000000000000,
  GraphClause.hall {0, 1, 2, 3, 8, 11, 12, 17} 0x100000000000000000800000000000000000000000000000020000000000000,
  GraphClause.hall {0, 1, 2, 3, 8, 12, 15, 17} 0x8000000000000000000008000000000000000000000000040000000000000000000,
  GraphClause.hall {0, 1, 2, 3, 8, 12, 16, 17} 0x10000000000000000000010000000000000000000000000000000400000000000000,
  GraphClause.hall {0, 1, 2, 4, 6, 10, 12, 15} 0x8000000000000000000000000000000040000000001000000000000000000000000,
  GraphClause.hall {0, 1, 2, 4, 6, 10, 13, 15} 0x1000000000000000000000000000000000000080000000000000000000080000000000000,
  GraphClause.hall {0, 1, 2, 4, 6, 10, 15, 17} 0x800000000000000000000800000000020000000000000000000000000,
  GraphClause.hall {0, 1, 2, 4, 6, 10, 15, 18} 0x1000000000000000000001000000000000000000001000000000000000,
  GraphClause.hall {0, 1, 3, 5, 7, 8, 11, 16} 0x10800000000000000020000000000000000000000000000,
  GraphClause.hall {0, 1, 3, 5, 7, 9, 11, 16} 0x2100000000000000000000000000000001000000000000000000,
  GraphClause.hall {0, 1, 3, 5, 7, 11, 12, 16} 0x10000000000000000000000000008000000000200000000000000000000000000000,
  GraphClause.hall {0, 1, 3, 5, 7, 11, 13, 16} 0x2000000000000000000000000000000010000000000000000000010000000000000000000,
  GraphClause.hall {0, 1, 3, 5, 7, 11, 16, 17} 0x100000000000000000000100000000004000000000000000000000000000000,
  GraphClause.hall {0, 1, 3, 5, 7, 11, 16, 18} 0x200000000000000000000200000000000000000000200000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 6, 9, 13, 18} 0x1080000008000000000000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 7, 9, 13, 18} 0x210000000000000000080000000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 9, 10, 13, 18} 0x1000000080000000000000000000080000000000000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 9, 11, 13, 18} 0x200000000000100000000000000000000000000800000000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 9, 13, 16, 18} 0x2000000000000000000002000000000000000000000000010000000000000000000000000,
  GraphClause.hall {1, 2, 3, 4, 6, 8} 0x100000280000000000000000,
  GraphClause.hall {1, 2, 3, 4, 10, 12} 0x1000002080000000000000000,
  GraphClause.hall {1, 2, 3, 4, 15, 17} 0x20000040080000000000000000,
  GraphClause.hall {1, 2, 3, 5, 7, 8} 0x20000000000000002800000000000,
  GraphClause.hall {1, 2, 3, 5, 11, 12} 0x200000000000000020800000000000,
  GraphClause.hall {1, 2, 3, 5, 16, 17} 0x4000000000000000400800000000000,
  GraphClause.hall {1, 2, 4, 5, 6, 9} 0x8000000000000008800000000000,
  GraphClause.hall {1, 2, 4, 5, 10, 13} 0x80000000000000080800000000000,
  GraphClause.hall {1, 2, 4, 5, 15, 18} 0x1000000000000001000800000000000,
  GraphClause.hall {1, 3, 4, 5, 7, 9} 0x80001080000000000000000,
  GraphClause.hall {1, 3, 4, 5, 11, 13} 0x800010080000000000000000,
  GraphClause.hall {1, 3, 4, 5, 16, 18} 0x10000200080000000000000000,
  GraphClause.hall {0, 1, 2, 3, 4, 6, 10, 15} 0x42280000000000000000,
  GraphClause.hall {0, 1, 2, 3, 4, 8, 12, 17} 0x21100000080000000000000000,
  GraphClause.hall {0, 1, 2, 3, 5, 7, 11, 16} 0x422800000000000,
  GraphClause.hall {0, 1, 2, 3, 5, 8, 12, 17} 0x4220000000000000000800000000000,
  GraphClause.hall {0, 1, 2, 3, 8, 9, 12, 17} 0x4200000000000000000000000000000001000008000000000000,
  GraphClause.hall {0, 1, 2, 3, 8, 12, 17, 18} 0x40000000000000000000040000000000000000000000000200001000000000000000,
  GraphClause.hall {0, 1, 2, 4, 5, 6, 10, 15} 0x1088000000000000000800000000000,
  GraphClause.hall {0, 1, 2, 4, 5, 9, 13, 18} 0x1088800000000000,
  GraphClause.hall {0, 1, 2, 4, 6, 7, 10, 15} 0x42000000000000000080000000002000000000000,
  GraphClause.hall {0, 1, 2, 4, 6, 10, 15, 16} 0x400000000000000000000400000000010000000000400000000000000,
  GraphClause.hall {0, 1, 3, 4, 5, 7, 11, 16} 0x10880000080000000000000000,
  GraphClause.hall {0, 1, 3, 4, 5, 9, 13, 18} 0x211080000000000000000,
  GraphClause.hall {0, 1, 3, 5, 6, 7, 11, 16} 0x420000008000000000200000000000000000,
  GraphClause.hall {0, 1, 3, 5, 7, 11, 15, 16} 0x40000000000000000000040000000001000000000040000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 9, 12, 13, 18} 0x40000000000000000200000000000000000000200001000000000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 9, 13, 17, 18} 0x4000000000000000000004000000000000000000004000020000000000000000000000000,
  GraphClause.hall {0, 6, 7, 8, 9, 12, 14, 19} 0x80000000000000000200000000008000040000000000000000000000000000000000,
  GraphClause.hall {0, 6, 7, 8, 9, 14, 15, 19} 0x200000000000000000000000001000008000040000000000000000000000000000000000000000,
  GraphClause.hall {0, 6, 7, 8, 9, 14, 16, 19} 0x400000000000000000000000002000010000000000400000000000000000000000000000000000,
  GraphClause.hall {0, 6, 7, 8, 9, 14, 17, 19} 0x800000000000000000000000004000000000100000800000000000000000000000000000000000,
  GraphClause.hall {0, 6, 10, 11, 12, 13, 14, 20} 0x40e0000000000000000000000000000000000,
  GraphClause.hall {0, 6, 15, 16, 17, 18, 19, 20} 0x5c00000000000000000000000000000000000,
  GraphClause.hall {0, 7, 10, 11, 12, 13, 14, 20} 0x81a000000000000000000000000000000000000000,
  GraphClause.hall {0, 7, 15, 16, 17, 18, 19, 20} 0xb40000000000000000000000000000000000000000,
  GraphClause.hall {0, 10, 11, 12, 13, 14, 15, 20} 0x200001000008000040000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 10, 11, 12, 13, 14, 17, 20} 0x800004000000000100000800000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 10, 15, 16, 17, 18, 19, 20} 0x3c00000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 12, 15, 16, 17, 18, 19, 20} 0xd8000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 13, 15, 16, 17, 18, 19, 20} 0x17000000000000000000000000000000000000000000000000000000000000000000000000,
  GraphClause.hall {0, 1, 2, 3, 6, 8, 11, 12} 0x800000000060000000000000000200020000000000000,
  GraphClause.hall {0, 1, 2, 3, 6, 8, 16, 17} 0x10000000000c00000000000000000200400000000000000,
  GraphClause.hall {0, 1, 2, 3, 7, 8, 15, 17} 0x8000140000000000000000000040000002000000000000,
  GraphClause.hall {0, 1, 2, 4, 6, 8, 12, 17} 0x840000000021100000000000000000000000,
  GraphClause.hall {0, 1, 2, 4, 8, 10, 12, 17} 0x800000000000400000000000000000021100000000000000000000000,
  GraphClause.hall {0, 1, 3, 5, 11, 12, 16, 18} 0x50000200000000000000000000000000000000200000000200000000000000000000,
  GraphClause.hall {0, 1, 3, 5, 11, 13, 16, 17} 0x6000000000100000000000000000000000000000004000000000010000000000000000000,
  GraphClause.hall {0, 1, 3, 8, 11, 12, 13, 17} 0x4000000000100000000000000002800000000000000000000000010000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 6, 9, 16, 18} 0x2000000000000001400000008010000000000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 7, 9, 10, 13} 0x80000000012000000000080000080000000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 7, 9, 15, 18} 0x1000000000240000000001000000080000000000000000000000,
  GraphClause.hall {0, 1, 4, 5, 11, 13, 15, 18} 0x1000000000240000000000000000000000000000001000000800000000000000000000000,
  GraphClause.hall {0, 1, 5, 7, 8, 9, 13, 18} 0x42000210000000000020000000000000000000000000000,
  GraphClause.hall {2, 6, 8, 9, 18, 19} 0x40000000001000000000000000000003008000000000000,
  GraphClause.hall {2, 7, 10, 11, 12, 14} 0xa000000000000000000000000122000000000000,
  GraphClause.hall {2, 9, 10, 12, 13, 14} 0x280000000000000000000000000000000000188000000000000,
  GraphClause.hall {2, 9, 15, 17, 18, 19} 0x5000000000000000000000000000000000003008000000000000,
  GraphClause.hall {3, 6, 10, 11, 12, 14} 0x60000000000000022200000000000000000,
  GraphClause.hall {3, 9, 11, 12, 13, 14} 0x300000000000000000000000000000031000000000000000000,
  GraphClause.hall {4, 6, 7, 9, 16, 19} 0x2000000000000000400000000090080000000000000000000000,
  GraphClause.hall {4, 6, 8, 9, 17, 19} 0x40000000000000008000000000a0100000000000000000000000,
  GraphClause.hall {4, 7, 10, 11, 13, 14} 0x12000000000000004880000000000000000000000,
  GraphClause.hall {4, 7, 15, 16, 18, 19} 0x240000000000000090080000000000000000000000,
  GraphClause.hall {4, 8, 10, 12, 13, 14} 0x2400000000000000000005100000000000000000000000,
  GraphClause.hall {4, 10, 12, 13, 17, 20} 0x4000000000000000800000000000000000000000000000121000000000000000000000000,
  GraphClause.hall {4, 12, 15, 17, 18, 20} 0x48000000000000000000000000000000000000000121000000000000000000000000,
  GraphClause.hall {5, 6, 7, 9, 10, 14} 0x80000000002000000000888000000000000000000000000000,
  GraphClause.hall {5, 6, 7, 9, 15, 19} 0x1000000000040000000011008000000000000000000000000000,
  GraphClause.hall {5, 6, 10, 11, 13, 14} 0xa0000888000000000000000000000000000,
  GraphClause.hall {5, 6, 15, 16, 18, 19} 0x1400011008000000000000000000000000000,
  GraphClause.hall {5, 8, 11, 12, 13, 14} 0x2800000000000000a20000000000000000000000000000,
  GraphClause.hall {5, 8, 16, 17, 18, 19} 0x50000000000000014020000000000000000000000000000,
  GraphClause.hall {5, 10, 11, 13, 15, 20} 0x1000000000040000000000000000000000000000021080000000000000000000000000000,
  GraphClause.hall {5, 10, 15, 16, 18, 20} 0x1400000000000000000000000021080000000000000000000000000000]

set_option maxRecDepth 12000 in
private def case7Proof : List Step := [
  decodeSteps 15 0x52010800750e40107007f0680106008006700100105053001101040f8010300780cc0102007d0f6004a01010e20100009b089003600ff08b003b00fe0c700fd007909d00fc008b0a5003d00fb0cd00480085,
  decodeSteps 15 0xcc0117007d0ce004b01160ba0115009409f003e01140c9004c01130b3011200700b5011100930f9004501101210047008810e0039010e122010d009c08e0038010c0a2010b008c1200040010a0a400410109,
  decodeSteps 15 0xa700050126035012500560fa000a009210e003901231220122009c08e003801210a20120008c1200040011f0a40041011e0b8011d0073052011c0075068011b00800670010011a053001101190f801180078,
  decodeSteps 15 0x73013500650e50031008f08f010f013310b01240132031012a013103d0130006c03e012f006e033012e00550350006012d0d10008012c037012b0056124000c009a03d0129006c03e0128006e03700030127,
  decodeSteps 15 0x120004001440a4004101430b8014200730e40141007f0c9004d01400b5013f00931210047013e0f9013d008807d013c00890890037013b09d013a008b0a5003d013907c01380087075002a0137092002c0136,
  decodeSteps 15 0xb501530093121004701520f90151008807d015000890890037014f071014e0064045014d00c80510013014c0bc002f014b07a014a005a1370035009610e003901481220147009c08e003801460a20145008c,
  decodeSteps 15 0x890162008b045001301610f900370160031015f004f05f015e00ae03c0004015d0650024005406f0149015b10e0039015a1220159009c08e003801580a4004101570b801560073077015500830c9004d0154,
  decodeSteps 15 0xa20171008c120004001700a40041016f052016e00750e4016d007f068016c00800670010016b0530011016a0f8016900780cc0168007d0a501670085048016600a604e0016016509d003d01640510163005d,
  decodeSteps 15 0xe500190180092017f008f064017e00bb05c0022017d0600026017c05f017b0062045017a00b0065017900bd053001401780f8002400780c8013401760cd015c017510e003901741220173009c08e00380172,
  decodeSteps 15 0xb3018f007109f018e007205c018d00b005b001e018c05f002100c610e0039018a1220189009c08e003801880a20187008c120004001860a4004101850b801840073052018300750e40182007f05100180181,
  decodeSteps 15 0x510018005d0430177019d049018b019c10e0039019b122019a009c0a4004101990520198007504c0197005c060019600b1124001b01950640026019413801930098051019200bb0450013019104d001d0190,
  decodeSteps 15 0x4901ad00500a4001f01ac0f8002401ab05201aa007505301a900780e5001901a809201a7008f045001401a604801a5005b04301a400b0067001001a3068001101a20cc01a1007d0e401a0008104e0016019f,
  decodeSteps 15 0xb701bc006a03d01bb006c124000c01ba0f6004401b913801b800980e201b7009b038000e01b60b2004200680c801b4008205c002201b3060002601b203301b1005205b01b0006105f01af0062035000601ae,
  decodeSteps 15 0x10e003901cb12201ca009c08e003801c90a201c8008c05c002201c7060002601c603701c5005303c01c4005404301c300bd09f003e01c20b301c1007004d01c00072062000f01bf08b01be007b08f003b01bd,
  decodeSteps 15 0x5c002201da060002601d903301d8005203701d7005305b01d6006103e01d5006e06801d400f20d1000801d30a7002001d213601d1009112401d0009a03d000c01cf062002801ce08f01cd006c08b003b007b,
  decodeSteps 15 0x7c01e90086073003101e805f01e7005f07501e600650f8002401e506f002a01e410f003301e305b01e2005e13701e100950a4001f01e007a003500a906501b501de10b01cc01dd10e003901dc12201db009c,
  decodeSteps 15 0x89003701f807101f7006404501f600c808b001201f50bc002f01f406201f3007b1370029009607701f1008407801f0006006501ef0063135003401ee0e501ed008d0b5004701ec0c901eb00930cd004d01ea,
  decodeSteps 15 0x4c020700591200206008004e001a00bc06401df020412101f2020308e00380202077020100840780200006006501ff0063135003401fe09201fd008e0f901fc008807d01fb008904c01fa00a806f002c01f9,
  decodeSteps 15 0x640026021610f00270215065021400630bc02130097051021200bb03a021100c5033000702100450013020f05b001f020e05c020d0052048020c005b06f020b005e0490015020a06800230209075002a0208,
  decodeSteps 15 0xa702250092051001302240680020022304e0222005d1200221008004c001a00c708e0038021f0c8021e00820a4021d0073052021c00740e20048021b0f6021a009b0cc004a02190670218007d04300100217,
  decodeSteps 15 0x52023400740c9004d02330e2004802320f60231009b0cc004a0230067022f007d0430010022e05f022d0062049022c00b1075022b00ca0480015022a0fa0025022906f002a02280450227005b05b0226005e,
  decodeSteps 15 0x9f024300720f80242007810b003e02410f6004402400ce004b023f0ba023e0094135023d00d40780034023c0f90045023b05f023a00e405c00210239065002400ed0600220023710e003902360c802350082,
  decodeSteps 15 0xc80252008207702510084052025000740c9004d024f0b5024e009308b024d0079062024c007a08f003b024b0b7024a006a120004602490680248008004d000f024706700100246053001102450b302440071,
  decodeSteps 15 0xf90037026107d0260008a03e0002025f10b025e006e0e3025d006f09f003e025c0a7025b00d205b0020025a073025900e2071002d025807a003000f810e003902561220255009c08e003802540a20253008c,
  decodeSteps 15 0x8b0270007908f003b026f0b7026e006a03d026d006c1200046026c0e4026b007f068026a008002f0269004e0380000026807c000102670b2026600680a50265008709d003d02640ba004302630890262008b,
  decodeSteps 15 0x33027f005205b027e006103e0008027d065001f027c0e3027b006f0ce004900ed0c7023802790430257027810e003902771220276009c08e003802750a20274008c077027300840c9004d02720b502710093,
  decodeSteps 15 0x136028e00ce0600026028d0620028028c037028b005305f028a00620c70289007a08b0288007b08f003b028703d0286006c02f00010285124000c02840430283004e0d10282009a0670010028105c00210280,
  decodeSteps 15 0xd1029d009a09f029c0070071029b00a5078002e029a10b003e029903e0298006e03c029700b8031000402960330008005510e003902941220293009c08e003802920a4029100730520290007407c028f0086,
  decodeSteps 15 0x12202ac009c08e003802ab0a202aa008c0a502a9008507c02a8008613602a700ce060002602a6062002802a503702a4005308b02a3007b08f003b02a20b702a1006a03d02a0006c02f0001029f124000c029e,
  decodeSteps 15 0xcd027a02bb06402af02ba07702b900840a402b8007307c02b7008607802b6006006502b5006305b001f02b4135003402b306f02b2005e0e502b1008d075002a02b0073003100650b3029502ae10e003902ad,
  decodeSteps 15 0x60001e02ca05f02c90062065002402c804302c700bd062000f02c6068001102c508b02c4007b12002c300800e402c2008108f003b02c10b2004302c00b702bf006a0b5004600f00a0019e02bd0b8020502bc,
  decodeSteps 15 0xcc004c00f410e003902d812202d7009c0f802d6007605302d5007706f002a02d4078003202d305b02d2005e06402d1006005c002202d00ce004b02cf0ba02ce00940b3004502cd09f02cc007004d02cb0071,
  decodeSteps 15 0x7a02e800660a002e7008207702e60083137003502e510f02e400950bc02e3009607d002f02e207c003302e10a502e0008712102df00890e4003d02de0b5004702dd12002dc007f0c902db00930a2004002da,
  decodeSteps 15 0x12402f7009a037000c02f6052001b02f503502f400560a402f300750fa000a02f20e3003c02f103e02f0006f0a7000500920c802d902ee089003702ed09d02ec008b06f002a02eb078003202ea07102e90064,
  decodeSteps 15 0x124001b03060480305005b0d10017009a10e003903031220302009c053030100770890037030009d02ff008b04c02fe0059045001202fd08f003b02fc03102fb004f04802fa005b03d02f9006c0d1001702f8,
  decodeSteps 15 0x5c0315006106400220314068002303130e4031200810a5003d00ef053031000770890037030f09d030e008b04c030d0059073030c006507a0030030b0a4003c030a0510309005a0520308007504500130307,
  decodeSteps 15 0x71032400580b2002d00dd0f8032200760890037032109d0320008b09f031f00a70a2003e031e062031d007b05f0024031c1370029031b060031a006210f031900950bc0318009605b001e031706700270316,
  decodeSteps 15 0x7502ef033308b030403320e30311033106503230330073032f006509f032e00a70c7032d007903c032c0054064032b00630350009032a05c002203290490328005005b0327006104800150326060001e0325,
  decodeSteps 15 0xa5034200870e4003d0341068034000810430011033f0a70020033e02f033d004e136033c009107d0002033b078002e033a0640339006007a0338006606200280337073003003360c70335007a0e2004800fa,
  decodeSteps 15 0x5f035100ba065002403500640028006310e0039034e053034d00770890037034c09d034b008b0e3034a006d03e0349006e10f034800d706f002a034707c0033034605b0345005e071034400640cd03430086,
  decodeSteps 15 0x6f002a036007c0033035f05b035e005e0a5035d00870e4003d035c120035b007f068035a0081043001103590a7002003581360357009108f0356006a04e0355009f04c001a035408b003b03530620352007b,
  decodeSteps 15 0x10b0334036f0750369036e053036d00770890037036c09d036b008b0e3030e006d0480017005b0b7034f036810e003903671220366009c0f803650076053036400770890037036309d0362008b10f036100d7,
  decodeSteps 15 0xe4037e00810a2037d008c0e3037c00a309f003e037b0a00040037a0ce00490379077037800840ba03770094075037600a7078003203750b20043037407a03730066060037200f010f0027037113700350095,
  decodeSteps 15 0x67038d007d0650024038c0fa0025038b064038a0063136038900900a70388009205c002203870620028038605b038500610c70384007a08b0383007b0680020038208e003a038108f003b0380120037f0080,
  decodeSteps 15 0xa2003e039c031039b004f0a5039a008708e0399008c03c0004039808b003a0397065039600540620029007b10e003903941220393009c0f803920076121039100880b5004703900c9038f00930cc004c038e,
  decodeSteps 15 0x6703ab007d07303aa005f06003a9006210f002703a813703a700950bc03a60097071002f03a506f03a40064075002a03a3092002c03a20e503a1008f09f03a000a7051039f00de0450013039e07c0031039d,
  decodeSteps 15 0xbc002f03ba03c03b9005713703b8009607a03b700b5031000403b6077003503b50c803b40083035000600be05f039503b210e003903b112103b0008807d03af008a0b5004703ae0c903ad00930cc004c03ac,
  decodeSteps 15 0x7803c900660b703c8009f071002e00bf10e003903c607d03c5008a03e03c4006e10f03c300d702f000203c206f002a03c107c003303c007103bf00640cd03be00860a503bd008703303bc00b603a000703bb,
  decodeSteps 15 0xf9037003d810b03b303d707503c703d605303d5007707d03d4008a0e303d3006d03e03d2006e02f000203d104303d0004e068001103cf12003ce008004c03cd005907303cc006504e001a03cb07a003003ca,
  decodeSteps 15 0x3503e70056033000603e60c9004c03e504803e400c004e001603e30d1001703e205103e1005d13803e0009912403df009a04c001b03de04d001d03dd07503dc005909f03db007205b001e03da06f002a005e,
  decodeSteps 15 0xfa03f6009203d000a03f508f0036006c10e003903f312203f2009c0f803f1007605303f000770a403ef007305203ee007403a03ed00a00a0004103ec0c803eb00820ce004b03ea037000b03e906003e80053,
  decodeSteps 15 0x1220405009c0f8040400760a40403007303a040200a00a0004104010c804000082037000b03ff03503fe0056033000603fd03103fc00550e303fb006d03e03fa006e0a7000503f909d003c03f808903f7008b,
  decodeSteps 15 0x6004140053035041300560330006041205c041100520670410007d0430010040f10f0027040e02f040d004e0bc040c00970380000040b0680023040a0b2040900680e40043008110b03f4040710e00390406,
  decodeSteps 15 0x71042300a5051001d014c0cc0408042110e00390420122041f009c0f8041e00760a4041d0073052041c007403a041b00a00a00041041a0c804190082077041800840ce004b04170ba04160094037000b0415,
  decodeSteps 15 0xf8043200760a404310073052043000740a00041042f0c8042e0082077042d00840ce004b042c0ba042b00940f9042a008807d0429008904c042800a8124001b04270b30045042604d0425007113804240098,
  decodeSteps 15 0x10c003804410f80440007608f0036043f0b7043e006a1200046043d068043c0080060001e043b0a70020043a05f043900620fa0025009210c02be04370b803d904361210422043510e003904341220433009c,
  decodeSteps 15 0x680450008006f044f005e05c044e00610bc0023044d075002a044c10f044b0097060002700ca0cc0449007c0670448007e09d003d04470890446008b0a2003e04450c9004c044408e0443008c0b504420093,
  decodeSteps 15 0x5b044a045f0cc045e007c067045d007e09d003d045c089045b008b10e003f045a0a2003e04590c9004c045808e0457008c0b50456009310c003804550f80454007608f003604530b70452006a12000460451,
  decodeSteps 15 0x6f046e00ab075002a046d07a002b046c073046b0065078046a00660a4046900a90a0004104680c80467008207704660084135003404650f6004a04640e50463008d0e20462009b07c003104610cd00480086,
  decodeSteps 15 0xc8047d0082077047c00840f6004a047b135047a00d40780034047907a04780066073003000f90cc0476007c09d003d04750890474008b10e003f04731220472009c0f80036047108b003b04700c7046f0079,
  decodeSteps 15 0x122048c009c0e3048b006d03e048a006e0b70489006a03d0488006c07c0001048707d000204860cd04850086121048400890c9004d04830b504820093120004604810b8004704800a4047f00730a00041047e,
  decodeSteps 15 0x122049b009c03e049a006e03d0499006c0430498004e052001004970a4049600750a0004104950c804940082075002a0493035049200b4033000604910fa000a049003102f000550cc048e007c10e003f048d,
  decodeSteps 15 0x65002404aa03c04a900540d10297009a08f047704a702f048f04a606f049e04a503e04a4006e03d04a3006c05b04a2005e03304a100b60d1000804a0060001e049f037012b0053067049d007e10e003f049c,
  decodeSteps 15 0x10b046004b910c04a804b806704b7007e09d003d04b608904b5008b10e003f04b403e04b3006e0f804b2007610f04b100d7060002704b008f003604af03704ae005305f04ad006203d04ac006c124000c04ab,
  decodeSteps 15 0x5f002504c803a04c7005107304c6005f038000d04c50b2002d00680cc04c3007c09d003d04c208904c1008b04d04c000720f8003604bf05304be007804e001604bd0d1001704bc05104bb005d138001d0099,
  decodeSteps 15 0xa204d7008c0f8003604d605304d50078120004004d406804d30080043001104d207104d1005804504d0005b05b04cf00b9092001404ce0a7002004cd13504cc008e13604cb00910fa04ca009204e001c04c9,
  decodeSteps 15 0x12104e6008903a000b04e505c002104e403304e3005203c04e20057031000404e1035000604e002f04df00be038000000e704804c404dd06704dc007e09d003d04db08904da008b04d04d9007208e003804d8,
  decodeSteps 15 0x450014036a06704f4007e09d003d04f30b304f200700c804f1008207704f0008406f002b04ef137003504ee07104ed006410f04ec00950bc04eb0096060002704ea07d002f04e903704e8005305f04e70062,
  decodeSteps 15 0x7c000100f60a004de050307a04f5050209d003d05010890500008b04d04ff00720f8003604fe05304fd007807704fc008405104fb005a07804fa0066138001d04f9135003404f809204f7008e0d104f60099,
  decodeSteps 15 0x3305130055138051200980d10511009a03e00080510051001d050f07a050e005a04e050d005d0e3050c006f0480016050b0730030050a071050900580750508006506f002a0507078002e050602f050500c2,
  decodeSteps 15 0x6005220053035052100560fa000a052010f0027051f0a7051e00920bc051d009705b0020051c05c002300610cc051a007c04d0519007208e003805180b70517006a03d0516006c03100030515124000c0514,
  decodeSteps 15 0x450014053105b0020053006f052f005e03a052e00da0330007052d07d002c052c121052b0089037000b00e8037051b05290670528007e08e003805270a20526008c03d0525006c1200040052406805230080,
  decodeSteps 15 0xa7054000d20380000053f07c0001053e0b2053d00680cd053c00860b80042053b0ba0043053a0c7004805390c9004d05380b5053700930ce05360094120004605350f8004b05340530533007806805320080,
  decodeSteps 15 0x6f002c054f0b50047054e064054d00e105c0022054c060002600f009d003d054a0b30549007008e003805480b70547006a03d0546006c092054500d10f6004405440e20543009b0c80542008207705410084,
  decodeSteps 15 0x92055e00d10f60044055d0e2055c009b043055b004e062000f055a052001005590b8055800740c70557007a0b2004205560cd004805550ce004905540ba055300940f9004505521210551008807d0550008a,
  decodeSteps 15 0xb3056d007004d056c0072043056b004e062000f056a052001005690a405680075065056700a305b001f056605c0565006105f002100ee0670563007e0b30562007004d0561007208e003805600b7055f006a,
  decodeSteps 15 0x520010057c0a4057b00750c7057a007a065001f05790cd0048057807c057700860e3057600a302f00010575073003000c208f050405730a0052a057202f054b05710e305640570067056f007e09d003d056e,
  decodeSteps 15 0xb3058b007004d058a00720f805890076075058800a706f002a058708f0036058605b0585005e071058400640b70583006a03d0582006c078002e05810f60044058007a057f00660e2057e009b062000f057d,
  decodeSteps 15 0x78002e059a0640599006005c002205980330597005202f0596004e045059500b007c00010594092001405930cd059200861350591008e03a0007059004e001c0051067058e007e09d003d058d089058c008b,
  decodeSteps 15 0x31000405a903305a800550cd00070086043058f05a609d003d05a508905a4008b04d05a300720f805a2007605305a1007707505a000a706f002a059f08f0036059e071059d00640b7059c006a03d059b006c,
  decodeSteps 15 0x8905b8008b0f805b7007607505b600a706f002a05b508f003605b405b05b3005e03d05b2006c0a405b1007305205b0007403a05af00a0043001005ae065001f05ad02f05ac004e03c05ab005407c000105aa,
  decodeSteps 15 0x13505c7008d077003405c60c805c50083033000605c405c05c3005203105c20055037000305c10bc002305c006005bf005310f0027009709f04ba05bd10c057405bc0b805a705bb06705ba007e09d003d05b9,
  decodeSteps 15 0x3a000d059006705d5007e07c05d4008708e003805d30a205d2008c120004005d106805d00080075002a05cf07a002b05ce05105cd005a07305cc006507805cb0066049001805ca0e5003105c903505c80050,
  decodeSteps 15 0x6805e5008005b05e4005e07105e300640a7002005e213605e100910fa05e0009205f002505df07305de005f06005dd006209f001e05dc0b2002d05db0e5003105da03805d9006804d05d8007213505d7008d,
  decodeSteps 15 0x3805f4006802f000005f304305f2004e04d000f05f1052001005f009f05ef00720a405ee00750e3003c05ed10b003e006d06f05d605eb06705ea007e07c05e9008708e003805e80a205e7008c120004005e6,
  decodeSteps 15 0x670603007e0cd0602008508e003806010a20600008c0c805ff008207705fe00840f6004a05fd0e205fc009b0c7004805fb06205fa007a089003605f90ce004b05f809d05f7008b0ba05f600940b2004305f5,
  decodeSteps 15 0xcd0612008507c061100870c806100082077060f00840f6004a060e0e2060d009b0c70048060c08b060b0079122003b060a1370035060910f060800950e3060700d507300300606075003300650cc0604007c,
  decodeSteps 15 0xf6004a06210e20620009b0c70048061f062061e007a078061d00660a4061c00a9065001f061b1350034061a064061900630e50618008d136002806170730031061605f0615005f0fa002500900cc0613007c,
  decodeSteps 15 0x7106300064065001f062f078002e062e07a062d00660e3057500a30a005ec062b0f80605062a07a061406290cc0628007c0670627007e0cd0626008507c062500870c8062400820770623008405b062200ac,
  decodeSteps 15 0x8e0038063f0c9004d063e0b5063d00930b7063c006a03d063b006c092063a00d102f000106390430638004e052001006370b8063600740a4063500751210047063407d0633008906f002c063205b0631005e,
  decodeSteps 15 0x8e003a064e0a2064d008c1200040064c068064b00800430011064a0a70020064905c002306480fa06470092045064600b004c0012064505f002500ba08f062c06430670642007e0cd0641008507c06400087,
  decodeSteps 15 0x3c0009065d0ba0045065c02f065b00c303d000100e60670659007e07c065800870530657007706f002a065610f0033065505b0654005e071065300640bc0652009708b065100ab07d002f0650121064f0089,
  decodeSteps 15 0x370003066c04e0016066b0d10017066a03a0669005106006680053035066700560510666005d138066500990330007066404d001d066305b001e066206f0661005e0b30660007107d002c065f0f9065e008a,
  decodeSteps 15 0x64067b00630fa0025067a13600280090075065a06780cc0677007c0cd0676008507c06750087053067400770730673006509f067200a70e5003106710920670008f0450014066f031066e004f048066d005b,
  decodeSteps 15 0xba068a00940e20689009b0b2004306880c700480687038068600680620685007a02f000006840430683004e04d000f06820520010068109f068000720a4067f0075060001e067e065001f067d05f067c0062,
  decodeSteps 15 0x5c069900610b806980074064002200c60a505be069610c064406950a0067906940cc0693007c0670692007e0cd069100850f8069000760c8068f0082077068e008405b068d00ac0f6004a068c0ce004b068b,
  decodeSteps 15 0x5306a80077043001106a704e001606a60d1001706a505106a4005d13806a3009912406a2009a06506a100b204d001d06a005f0024069f060069e006209f069d007204c069c00ba052001b069b05b001e069a,
  decodeSteps 15 0xfa06b7009205f002506b607306b5005f04c06b400ba04e001a06b30b2002d06b203a06b10051038000d00680cc06af007c12006ae007f06806ad00810a2004006ac08e06ab008c10c003806aa0f806a90076,
  decodeSteps 15 0x6506c6006305b001f00ac04806b006c406706c3007e12006c2007f06806c100810a2004006c008e06bf008c10c003806be05306bd0077043001106bc07106bb005805b06ba00b90a7002006b913606b80091,
  decodeSteps 15 0xf6004a06d50e206d4009b052001006d30b806d200740a406d100750b2004206d003806cf006802f000006ce075002a06cd03506cc00b4033000606cb05c06ca005203106c900550a5000406c8064002206c7,
  decodeSteps 15 0x53001106e40a406e3007510c06e2007705b06e1005e065001f06e00a7002006df06406de00630fa06dd009205f002506dc060002600620cc06da007c06706d9007e03c06d800a40c806d7008207706d60084,
  decodeSteps 15 0x4e001a06f3124001b06f20d106f1009a06506f000b205b001f06ef05f002406ee06006ed006204806ec00b906406eb00c6053001706ea10c0026007706f06db06e806706e7007e06806e60081052001006e5,
  decodeSteps 15 0x6f002a070205b0701005e0a7002000920cc06ff007c12006fe007f0c806fd008207706fc00840f6004a06fb0e206fa009b02f06f9004e038000006f80b206f700680b8004206f60a406f5007305206f40074,
  decodeSteps 15 0xa4071100730520710007404e001a070f124001b070e0d1070d009a065070c00b20480017070b05b001f00b904306e9070904c070007080670707007e068070600810750705005905f070400ba0fa00250703,
  decodeSteps 15 0x5307200078043001107060cc071e007c120071d007f068071c00810c8071b0082077071a00840f6004a07190e20718009b053071700780430011071602f0715004e038000007140b2071300680b800420712,
  decodeSteps 15 0x10c072f00770c7072e007a0c9004d072d0b5072c00930a4003c072b0ce0049072a0b8072900730ba01110094090043807270e4069707260a006c507250f8070a072404c071f07230670722007e06807210081,
  decodeSteps 15 0xa0073e0084121073d008908e003a073c0a20040008c122003b073a10e0739009c0890036073809d0737008b0e4003d073609f003f07350b30734007004d0733007206807320081062000f073105300110730,
  decodeSteps 15 0x37000c00b7038074c006903e074b006f03c0004074a0a70005074903a07480057136000d0091038074600690890036074509d0744008b0e4003d07431200742007f03e0741006f0770000074007d0002073f,
  decodeSteps 15 0x9f003f075c0b3075b007004d075a0072062000f07590c70758007a0e2004807570f60756009b0b70044075503d0754006b03e0753006f03307520055071075100b30d100080750073002d074f124074e009a,
  decodeSteps 15 0x7d076b008a08e003a076a0a20769008c0a0004007680770767008406f002b076613700350765071076400640bc002f00960e3073b076202f07470761031074d07600b2075f0067122003b075e10e075d009c,
  decodeSteps 15 0x1350034077a0730779005f0e50031008d122003b077710e0776009c0890036077509d0774008b0e4003d077309f003f07720b3077100701200770007f0ce004b076f0ba076e00940f90045076d121076c0088,
  decodeSteps 15 0x9f003f07890b3078800701200787007f07c078600860ce004b07850ba078400940f9004507831210782008808e003a07810a20780008c0a00040077f077077e0084078077d0066065077c00cb05f0024077b,
  decodeSteps 15 0xa20040079804c0797005c08e0796008c04500120795121003a07940310793004f064079200af037000307910600026005307a0778078f122003b078e10e078d009c0890036078c09d078b008b0e4003d078a,
  decodeSteps 15 0x10e07a7009c089003607a609d07a5008b0e4003d07a409f003f07a304d07a2007212007a1007f06807a00081062000f079f0530011079e10c079d00770c7079c007a0a0079b0082048079a00a604900150799,
  decodeSteps 15 0xb307b6007012007b5007f02f07b4004e077000007b30c807b200830a007b100840a2004007b00ce004b07af08e07ae008c0ba07ad0094121003a07ac0f9004500880cd076307aa0c8079007a9122003b07a8,
  decodeSteps 15 0xa4003c07c50cc004c07c40a707c300d305b002007c207807c100e3071002e07c0075003200f704307ab07be03807bd0069122003b07bc10e07bb009c089003607ba09d07b9008b0e4003d07b809f003f07b7,
  decodeSteps 15 0xba07d400940e4004307d312007d2007f06807d100810a2004007d00b5004607cf08e07ce008c0c907cd0093121003a07cc0f907cb008807d07ca008903e000207c90b3004507c810b07c7006e0e307c6006f,
  decodeSteps 15 0x10b07e3006e075003207e207307e10065071002d00bf0b207df006703807de0069089003607dd09d07dc008b07c07db0087077000007da03d000107d90b707d8006b0c807d700830a007d600840ce004b07d5,
  decodeSteps 15 0x73002d07f207507f1006510b07f0006e078003200c20b207ee006703807ed00690cd07ec0085033000707eb136000d07ea03107e900550a707e8009106f07e700b603e000507e607a002b07e507807e40066,
  decodeSteps 15 0x43080100bd068001100f10a507bf07ff02f07e007fe03a07ef07fd0b207fc006703807fb006903c07fa005707a07f900b5138000e07f806f002b07f707107f600640d107f5009903307f400b603e000807f3,
  decodeSteps 15 0x9f003f08100b3080f007005c0021080e078002e080d0f60044080c064080b00600e2080a009b02f080900c207700000808060002608070b8004208060a4080500730c7080400f3065001f08030e300490802,
  decodeSteps 15 0xd10008009a0b2081e0067038081d0069122003b081c10e081b009c10c081a00760530819007806f002b081805b0817005e07108160064073002d081505f0814005f0ba004308130ce0812009409d003d0811,
  decodeSteps 15 0x9f003f082e0b3082d007005c0021082c033082b005203d082a006b078003208290640828006002f082700c20770000082606000260825037082400530c7082300f3124000c08220e30049082103e0820006f,
  decodeSteps 15 0x2f0000083d043000f004e0b2083b0067038083a0069122003b083910e0838009c10c0837007606f002b083607108350064073002d083405f0833005f075083200650ba004308310ce0830009409d003d082f,
  decodeSteps 15 0x38084c0069122003b084b10e084a009c06f002b084907108480064073002d08470ba004308460ce0845009409d003d084409f003f084304d084200720e30841006d0c700490840062083f007a077083e00f3,
  decodeSteps 15 0xcd085b008507c085a008710f003308590c9004d08580bc0857009709f085600cc060001e085507d002f08541210853008910b085200a108e003a08510a2003e008c0b7081f084f10b083c084e0b2084d0067,
  decodeSteps 15 0x4e086a00510cc0869007d0900868007e0480016086704c001a08660450865005b051001300c70a5085008630b20862006710c0861007606f002b086005b085f005e071085e0064073002d085d075085c0065,
  decodeSteps 15 0x38087900690530878007806f002b087705b0876005e07108750064073002d087405f0873005f1200872007f06808710081043001108700a70020086f136086e00910fa086d009203a000d086c0670025086b,
  decodeSteps 15 0x53088800780510887005a0780886006608e003a08850a20884008c0750032088309f003e08820730881006504d08800072138001d087f071002d087e048087d00580d1001700990e40864087b0b2087a0067,
  decodeSteps 15 0x138000e08970a0089600840f90895008a0d10894009903300080893035000908920310891005503700030056038088f006903e088e006e0330007088d136000d088c031088b00550a7000500910b208890067,
  decodeSteps 15 0xb308a6007013708a500950bc08a4009705f002108a3068002308a2062002908a112008a000800a0004000ee03a0890089e038089d006903e089c006e03c089b005702f089a00b50770000089907d00020898,
  decodeSteps 15 0x10c08b500760a408b400a908e003a08b30a208b2008c0e308b1006d06008b000a1064002608af09d003c08ae06508ad006305b001f08ac05c08ab00610a508aa008506708a900ec10f002708a809f003f08a7,
  decodeSteps 15 0xa5003f08c40e2004208c30cd08c2008507c08c100870f608c0009b0a008bf00ac037000308be033000708bd0b7004408bc03d08bb006b02f000100c310b088a08b90cd089f08b8122003b08b710e08b6009c,
  decodeSteps 15 0x45001208d303108d2004f04808d1005b0d1001708d013808cf009912408ce009a03c000e08cd052001b08cc04d001d08cb06508ca005403a08c900570b308c8007109f08c700720b808c6007405b001f08c5,
  decodeSteps 15 0xe508e200d6073003108e107508e00065078003200fa0f8080008de07a087c08dd12108ba08dc0b208db006703808da0069122003b08d910e08d8009c05308d7007805108d6005a0a408d500a904c08d400df,
  decodeSteps 15 0x10b08f1006d03e08f0006f077000008ef07d000208ee0c808ed00830f908ec008a0ce004b08eb0ba08ea00940e4004308e90b3004508e809f08e700700a5003f08e60cd08e5008507c08e400870e2004808e3,
  decodeSteps 15 0x430900004e04d000f08ff09f08fe00720a5003f08fd0cd08fc008507a002b08fb03a088e00b50b208f9006703808f800690c708f70079122004108f610e08f5009c089003608f409d08f3008b0e3003c08f2,
  decodeSteps 15 0x9f090f00720a5003f090e0cd090d00850e20048090c0f6090b009b0b70044090a03d04a3006b038090800690620907007b1220041090610e0905009c0890036090409d0903008b0e3003c090203e0901006f,
  decodeSteps 15 0x37091e0053121000b008802f08fa091c06f0909091b0c7091a00790620919007b1220041091810e0917009c0890036091609d0915008b0e3003c091403e0913006f0430912004e04d000f09110b309100071,
  decodeSteps 15 0x770000092d07c0001092c0c8092b00830a5092a008709f003f09290cc004a092804d092700720900926007c0670925007d10f092400cc135092300cd04e001c0922060002709210f90037092003a091f0051,
  decodeSteps 15 0x53093c00780e20048093b0c9004d093a0b5093900930f60938009b0b70046093703d0936006b09d003c09350ce004909340890933008b0ba093200940e400430931068093000810430011092f02f092e004e,
  decodeSteps 15 0x137094b00d50650029094a03c0949005406409480063138000e09470600026094603709450053124000c00980b209430067038094200690c7094100790a2004009401220041093f10e093e009c10c093d0076,
  decodeSteps 15 0xb80042095a0520959007404c001a0958135001c09570490956005c0e50019008d0e309440954038095300690620952007b1220041095110c095000760c9004d094f0b5094e00930b70046094d03d094c006b,
  decodeSteps 15 0xb2096900670620968007b1220041096710e0966009c0a50965008507c0964008609f003f09630b30962007004d09610072043000f096002f095f004e03d0001095e0b7095d006b0f60044095c0e2095b009b,
  decodeSteps 15 0x53097800780a50977008507c0976008609f003f09750b30974007004d09730072043000f097202f0971004e03d000109700b7096f006b0f60044096e051096d005d078096c00c9138001d096b071002e087e,
  decodeSteps 15 0x4800150987078003209860710985005807a0984006606f002b0983073002d098202f098100c2077000000f50f8091d097f0cd0955097e04e096a097d062097c007b0a20040097b1220041097a10e0979009c,
  decodeSteps 15 0xb209960067038099500690c709940079052099300750890036099203100040991138000e0990033098f0055124098e00980d1098d009903e0008098c04c001b098b075098a00590490989005c10b0988006e,
  decodeSteps 15 0xf909a5008a03c000900e903c099709a303809a2006906209a1007b089003609a009d099f008b0e4003d099e068099d0081065099c005403a099b0057136000d099a137002909990a7099800910bc051d0096,
  decodeSteps 15 0xb5004609b40cc004a09b30ce004b09b20c909b100930ba09b000940e4004309af10c004d09ae05309ad007706809ac0081045001409ab05b002009aa06f09a9005e03509a800d9033000609a707d002c09a6,
  decodeSteps 15 0x3809c300690a2004009c20b809c100730e2004209c00f609bf009b089003609be09209bd00d00cd09bc008507c09bb00870a709ba00d3077000009b903d000109b80b709b7006b0c809b600830b3004409b5,
  decodeSteps 15 0xb309d200710cc09d1007d0b7004409d00c8004a09cf0ba004509ce0ce09cd00940e3004909cc10b09cb006d03e09ca006f031000509c90c9004c09c804e09c700db048001609c604c001a00eb0b209c40067,
  decodeSteps 15 0x45001309e104809e0005b049001500ea0b209de00670c709dd007906209dc007b0a2004009db0b809da007305209d900750e2004209d80f609d7009b0a709d600d304309d5004e04d000f09d4067001009d3,
  decodeSteps 15 0x7709f0008310b09ef00a102f000007f00a509a409ed02f09c509ec0f909df09eb0c709ea007906209e9007b05209e80075089003609e704309e6004e04d000f09e5067001009e409009e3007e05109e200aa,
  decodeSteps 15 0x5209ff00750e2004209fe0f609fd009b07a09fc00a906f002b09fb05b09fa005e07109f90064073002d09f807509f7006504d000f09f6067001009f509f09f400720cc09f3007d060001e09f20c8004a09f1,
  decodeSteps 15 0x5f0a0e005f05c00210a0d0330a0c005202f0a0b004e0450a0a00b007700000a0909200140a080c80a0700830e50a06008f03500060a05049001900500b20a0300670380a0200690620a01007b0b80a000073,
  decodeSteps 15 0x2f0a1d004e0370a1c005307700000a1b03100030a1a0330a1900550c8000600830430a040a170b20a1600670380a1500690520a1400750530a13007807a0a1200a906f002b0a110710a100064073002d0a0f,
  decodeSteps 15 0x7a0a2c006606f002b00c20a409800a2a0f809ee0a290b30a180a280380a2700690620a26007b07a0a2500a906f002b0a2405b0a23005e09f0a22007004d0a2100710350a20009e043000f0a1f060001e0a1e,
  decodeSteps 15 0x780a3b00b807500320a3a0730a390065071002d0a3806f0a37006407a002b00bf0b20a3500670380a3400690770a33008402f00000a3203100040a310710a3000b3073002d0a2f0750a2e006507800320a2d,
  decodeSteps 15 0x5b001e0a4a0ce00490a4906f0a48005e0ba0a47009407a002b0a460f900450a450780a44006607d0a43008a092002c0a421350034008e03c0a360a400b20a3f00670380a3e00690770a3d008402f00000a3c,
  decodeSteps 15 0x124000c0a5903c0a580057138000e009810b0a410a560380a5500690c70a5400790620a53007b0770a52008402f00000a510430a50004e04d000f0a4f0b30a4e007109f0a4d00720e30a4c006d0600a4b00a1,
  decodeSteps 15 0x4d000f0a680b30a67007109f0a6600720cd0a65008505b0a6400ac060001e0a630e200480a620370a61005305f0a6000620f60a5f009b05c00210a5e0b700440a5d0330a5c005203d0a5b006b03a00070a5a,
  decodeSteps 15 0x1210a77008903100030a7603a000b0a750330a74005503c0a7300570d100080a72138000e00990a00a2b0a700a50a570a6f0380a6e00690c70a6d00790620a6c007b0770a6b008402f00000a6a0430a69004e,
  decodeSteps 15 0x680a8600800370a8500a20ba00430a840ce0a8300940e300490a8203e0a81006f09d003d0a800890a7f008b0f800360a7e0530a7d007804300110a7c02f0a7b004e07700000a7a07d00020a790a00a780084,
  decodeSteps 15 0xc70a9500790e40a94007f0370a9300a20ba00430a920ce0a9100940e300490a9003e0a8f006f0cd0a8e008503100030a8d0330a8c005503a00070a740b20a8a00670380a8900690c70a8800790e40a87007f,
  decodeSteps 15 0xa00a980aa40b20aa300670380aa200690e40aa1007f0680aa000800ba00430a9f0ce0a9e00940c80a9d00820770a9c008402f00000a9b0f8004b0a9a0430a99004e053001100780b20a9700670380a960069,
  decodeSteps 15 0x4c0ab3005c0cc0ab2007c0fa000a0ab108b00120ab00620aaf007b1360aae009003a000d0aad06400280aac04e0aab00510780aaa006004800160aa9071002e005808b08df0aa71200a710aa60a50a8b0aa5,
  decodeSteps 15 0x1240ac200980d10ac1009903e00080ac0037000c0abf0600abe005310b0abd006e05b001e0abc0a2003e00c40380aba00690b70ab9006a03d0ab8006c0450ab7009d09000130ab604900180ab50350ab40050,
  decodeSteps 15 0x4e001a0ad1124001b0ad00510acf005d138001d00980510abb0acd0b20acc00670380acb006903d0aca006c0ba00430ac909d003d0ac810e003f0ac703c0ac600c103100040ac5138000e0ac40330ac30055,
  decodeSteps 15 0xb800420ae00520adf00740490ade005c05100180add0e500190adc04e0adb005d135001c008d0b20ad900670b70ad8006a0b30ad7007004d0ad600720f600440ad50e20ad4009b0b800420ad30520ad20074,
  decodeSteps 15 0xb800420aef0a40aee007312200410aed124000c0aec1380aeb00981210aea00d803a000b0ae903c000e005704c0ada0ae70b20ae600670b70ae5006a0b30ae4007004d0ae300720f600440ae20e20ae1009b,
  decodeSteps 15 0x8b0afe00a20fa000a0afd04c00120afc0490afb005c1360afa009003a000d0af90e500190af804e0adb00510b20af600670380af500690b70af4006a03d0af3006c0b30af200700f600440af10e20af0009b,
  decodeSteps 15 0x490019005c1200ae80b0c0370af70b0b0b20b0a00670380b0900690b70b08006a03d0b07006c0450b06009d0b30b05007004d0b0400720f600440b030e20b02009b0b800420b010520b0000740350aff0056,
  decodeSteps 15 0xf600440b1c0e20b1b009b0b800420b1a0520b1900740c80b1800820770b17008402f00000b160f8004b0b150430b14004e0530b130078062000f0b1209200140b1108b0b10007b0e50b0f008f04c00120b0e,
  decodeSteps 15 0x73002d0b2b078002e0b2a0370b2900b703c0b2800b8124000c0a5809f0ace0b260a00b0d0b250b20b2400670380b2300690b70b22006a0450b21009d0ba00430b200ce0b1f00940b30b1e007004d0b1d0072,
  decodeSteps 15 0x730b3a00b70fa000a0b390e500310b380920b37008f1360b36009003a000d0b3507d002c0b3403c0b3300570f90009008a0b20b3100670380b3000690b70b2f006a03d0b2e006c07c0b2d008702f00010b2c,
  decodeSteps 15 0x430b49004e0c80b4800820b50b4700e512000460b460f8004b0b450530b440078068001100800380b42006903d0b41006c07c0b40008702f00010b3f06f0b3e00640310b3d00b303700030b3c0350b3b0056,
  decodeSteps 15 0x10b004c0b5803a0b57005103e0b56006e0d10b5500990330008088d0a50b270b530710b320b520a00b430b510b20b5000670b70b4f006a03d0b4e006c0ba00430b4d0ce0b4c009407c0b4b008702f00010b4a,
  decodeSteps 15 0x380b6700690b70b66006a0450b65009d1200b64007f0b500460b630c90b620093071002d0b6107a00300b600480b5f00580510b5e005a09000130b5d0cc0b5c007c03c0b5b00a4138000e0b5a04e00160b59,
  decodeSteps 15 0x5f0b76005f0c70b7500ad0e200480b7410c004d0b730f80b7200760530b7100770f60b70009b04300110b6f09200140b6e06500240b6d0b300440b6c04d0b6b00711350b6a008e04e001c00b20b20b680067,
  decodeSteps 15 0x10f00330b8509f003f0b840b30b8300700bc0b8200970370b8100b703100030b800f900450b7f07d0b7e008a071002f00b30b70b7c006a0450b7b009d1200b7a007f0680b7900810b500460b780c90b770093,
  decodeSteps 15 0x5f0b9400620b300210b930f8002400e00730b690b910cd0b7d0b9003d0b8f006c12200410b8e10e0b8d009c0750b8c00650c70b8b00ad0ce00490b8a0ba0b8900940a50b88008507c0b87008602f00010b86,
  decodeSteps 15 0xc90ba3009312200410ba210b0ba1006d0650ba000a305b001f0b9f0cc004c0b9e05c0b9d00610900b9c007c0670b9b007d05100130b9a0bc00230b9904e0b98005d10f0b97009704c001a0b9606000270b95,
  decodeSteps 15 0x7a00300bb20510bb1005a09000130bb00cc0baf007c0670bae007e04300100bad0c8004a0bac02f0bab004e077000000830e30b920ba90b70ba8006a0450ba7009d1200ba6007f0680ba500810b500460ba4,
  decodeSteps 15 0x10b0bc1006d0e50bc000d604900190bbf0cc004c0bbe04c0bbd005c0900bbc007c05100130bbb04e001a005d0b20bb900670380bb800690450bb7009d0b80bb600730520bb500750e200420bb40f60bb3009b,
  decodeSteps 15 0x4c0bd0005c0fa000a0bcf04e001a0bce03a0bcd0051136000d00900e30bba0bcb0b20bca00670b70bc9006a0450bc8009d1200bc7007f0b500460bc60c90bc500930b80bc400730520bc300750e200420bc2,
  decodeSteps 15 0x5b0bdf00610c80bde008303500060bdd060001e0bdc0f80bdb009e065002400dc0380bd900690b70bd8006a03d0bd7006c1200bd6007f0c70bd500ad071002e0bd40480bd3005804900150bd20350bd10050,
  decodeSteps 15 0xb70bee006a0b80bed00730e200420bec0f60beb009b0b300440bea09f0be9007005f0be8005f0c70be700ad0ce00490be61370be500cf0640be4006007a0be3006605c00220be207700350be10330be00052,
  decodeSteps 15 0xc90bfd00930b80bfc00730520bfb00750e200420bfa0750bf9006510b0bf8006d03e0bf7006f07800320bf60cc004c0bf50670bf4007d07d0bf300fa02f00020bf20430010004e0780bda0bf00b20bef0067,
  decodeSteps 15 0xa50c0c008507c0c0b0086071002d0c0a0e500310c091350c08008d0310c0700b303c00040c06078003400b80a40baa0c040730bcc0c030e30bf10c020b20c0100670b70c00006a1200bff007f0b500460bfe,
  decodeSteps 15 0x6500240c1b03c0a5800540b20c1900670380c1800690b70c17006a1200c16007f0680c1500810b500460c140c90c1300930770c12008402f00000c110430c10004e05300110c0f10c0c0e00770cd004d0c0d,
  decodeSteps 15 0x8f0aa80c2a0e40b540c290a00c050c280730c1a0c270380c26006903d0c25006c0680c2400810770c23008402f00000c220430c21004e05300110c200f80c1f007805f0c1e005f0370c1d00b7124000c0c1c,
  decodeSteps 1 0x8a07280c2b].flatten

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case7InputsValid :
    checkInputs case7Supports case7Inputs = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 20000000 in
private theorem case7Verified :
    verify 12 (case7Inputs.map GraphClause.interpret) case7Proof 3116 = true := by decide +kernel

def profiles : Fin 8 → Fin 21 → Finset (Fin 7) :=
  ![case0Supports, case1Supports, case2Supports, case3Supports, case4Supports, case5Supports, case6Supports, case7Supports]

theorem normalized_impossible (p : Fin 8) (G : SimpleGraph (Fin 21))
    (tri : G.CliqueFree 3)
    (dis : ∀ i j, G.Adj i j → Disjoint (profiles p i) (profiles p j))
    (hall : ∀ J : Finset (Fin 21), Gᶜ.IsClique J → J.card ≤ (J.biUnion (profiles p)).card) : False := by
  fin_cases p
  · exact graph_unsat G case0Supports tri dis hall 12 case0Inputs
      case0Proof 3216 case0InputsValid case0Verified
  · exact graph_unsat G case1Supports tri dis hall 10 case1Inputs
      case1Proof 747 case1InputsValid case1Verified
  · exact graph_unsat G case2Supports tri dis hall 9 case2Inputs
      case2Proof 478 case2InputsValid case2Verified
  · exact graph_unsat G case3Supports tri dis hall 8 case3Inputs
      case3Proof 153 case3InputsValid case3Verified
  · exact graph_unsat G case4Supports tri dis hall 7 case4Inputs
      case4Proof 73 case4InputsValid case4Verified
  · exact graph_unsat G case5Supports tri dis hall 7 case5Inputs
      case5Proof 69 case5InputsValid case5Verified
  · exact graph_unsat G case6Supports tri dis hall 8 case6Inputs
      case6Proof 160 case6InputsValid case6Verified
  · exact graph_unsat G case7Supports tri dis hall 12 case7Inputs
      case7Proof 3116 case7InputsValid case7Verified

end OMA.Ramsey38.Excess99

namespace OMA.Ramsey38.RootedH2

open Finset SimpleGraph

def allPairs : Fin 21 → Finset (Fin 7) :=
  ![{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

def tripleSets : Fin 35 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}, {0, 1, 5}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}, {0, 1, 6}, {0, 2, 6}, {1, 2, 6}, {0, 3, 6}, {1, 3, 6}, {2, 3, 6}, {0, 4, 6}, {1, 4, 6}, {2, 4, 6}, {3, 4, 6}, {0, 5, 6}, {1, 5, 6}, {2, 5, 6}, {3, 5, 6}, {4, 5, 6}]

def tripleOrQuad : Fin 70 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {2, 3, 4}, {0, 1, 5}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}, {0, 1, 6}, {0, 2, 6}, {1, 2, 6}, {0, 3, 6}, {1, 3, 6}, {2, 3, 6}, {0, 4, 6}, {1, 4, 6}, {2, 4, 6}, {3, 4, 6}, {0, 5, 6}, {1, 5, 6}, {2, 5, 6}, {3, 5, 6}, {4, 5, 6}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}, {0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}, {0, 1, 4, 5}, {0, 2, 4, 5}, {1, 2, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}, {0, 1, 2, 6}, {0, 1, 3, 6}, {0, 2, 3, 6}, {1, 2, 3, 6}, {0, 1, 4, 6}, {0, 2, 4, 6}, {1, 2, 4, 6}, {0, 3, 4, 6}, {1, 3, 4, 6}, {2, 3, 4, 6}, {0, 1, 5, 6}, {0, 2, 5, 6}, {1, 2, 5, 6}, {0, 3, 5, 6}, {1, 3, 5, 6}, {2, 3, 5, 6}, {0, 4, 5, 6}, {1, 4, 5, 6}, {2, 4, 5, 6}, {3, 4, 5, 6}]

def pairsOne : Fin 20 → Finset (Fin 7) :=
  ![{0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

def pairsTwo : Fin 2 → Fin 19 → Finset (Fin 7) :=
  ![![{1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}], ![{0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]]
def pairsThree : Fin 5 → Fin 18 → Finset (Fin 7) :=
  ![![{1, 2}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}], ![{0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}], ![{0, 2}, {0, 3}, {1, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}], ![{1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}], ![{0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]]
def missingOne : Finset (Finset (Fin 7)) := {{0,1}}
def missingTwo : Fin 2 → Finset (Finset (Fin 7)) :=
  ![{{0, 1}, {0, 2}}, {{0, 1}, {2, 3}}]
def missingThree : Fin 5 → Finset (Finset (Fin 7)) :=
  ![{{0, 1}, {0, 2}, {0, 3}}, {{0, 1}, {0, 2}, {1, 2}}, {{0, 1}, {1, 2}, {2, 3}}, {{0, 1}, {0, 2}, {3, 4}}, {{0, 1}, {2, 3}, {4, 5}}]

def base : Fin 21 → Finset (Fin 7) := Fin.cases Finset.univ pairsOne
def two (k : Fin 2) (T : Finset (Fin 7)) : Fin 21 → Finset (Fin 7) :=
  Fin.cases Finset.univ (Fin.cases T (pairsTwo k))
def three (k : Fin 5) (T U : Finset (Fin 7)) : Fin 21 → Finset (Fin 7) :=
  Fin.cases Finset.univ (Fin.cases T (Fin.cases U (pairsThree k)))

def threeMissingMove : Fin 21 → Fin 21 → Fin 5 × (Fin 7 → Fin 7) :=
  ![
  ![(0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6])],
  ![(0, ![0,1,2,3,4,5,6]), (0, ![0,1,2,3,4,5,6]), (1, ![0, 1, 2, 3, 4, 5, 6]), (0, ![0, 1, 2, 3, 4, 5, 6]), (2, ![1, 2, 0, 3, 4, 5, 6]), (2, ![1, 0, 2, 3, 4, 5, 6]), (0, ![0, 1, 2, 4, 3, 5, 6]), (2, ![1, 2, 0, 4, 3, 5, 6]), (2, ![1, 0, 2, 4, 3, 5, 6]), (3, ![0, 1, 2, 3, 4, 5, 6]), (0, ![0, 1, 2, 4, 5, 3, 6]), (2, ![1, 2, 0, 4, 5, 3, 6]), (2, ![1, 0, 2, 4, 5, 3, 6]), (3, ![0, 1, 2, 3, 5, 4, 6]), (3, ![0, 1, 2, 5, 3, 4, 6]), (0, ![0, 1, 2, 4, 5, 6, 3]), (2, ![1, 2, 0, 4, 5, 6, 3]), (2, ![1, 0, 2, 4, 5, 6, 3]), (3, ![0, 1, 2, 3, 5, 6, 4]), (3, ![0, 1, 2, 5, 3, 6, 4]), (3, ![0, 1, 2, 5, 6, 3, 4])],
  ![(0, ![0,1,2,3,4,5,6]), (1, ![0, 1, 2, 3, 4, 5, 6]), (0, ![0,1,2,3,4,5,6]), (2, ![1, 2, 3, 0, 4, 5, 6]), (0, ![1, 0, 2, 3, 4, 5, 6]), (2, ![0, 1, 2, 3, 4, 5, 6]), (2, ![1, 2, 3, 4, 0, 5, 6]), (0, ![1, 0, 2, 4, 3, 5, 6]), (2, ![0, 1, 2, 4, 3, 5, 6]), (3, ![1, 0, 2, 3, 4, 5, 6]), (2, ![1, 2, 3, 4, 5, 0, 6]), (0, ![1, 0, 2, 4, 5, 3, 6]), (2, ![0, 1, 2, 4, 5, 3, 6]), (3, ![1, 0, 2, 3, 5, 4, 6]), (3, ![1, 0, 2, 5, 3, 4, 6]), (2, ![1, 2, 3, 4, 5, 6, 0]), (0, ![1, 0, 2, 4, 5, 6, 3]), (2, ![0, 1, 2, 4, 5, 6, 3]), (3, ![1, 0, 2, 3, 5, 6, 4]), (3, ![1, 0, 2, 5, 3, 6, 4]), (3, ![1, 0, 2, 5, 6, 3, 4])],
  ![(0, ![0,1,2,3,4,5,6]), (0, ![0, 1, 2, 3, 4, 5, 6]), (2, ![1, 2, 3, 0, 4, 5, 6]), (0, ![0,1,2,3,4,5,6]), (1, ![0, 1, 3, 2, 4, 5, 6]), (2, ![1, 0, 3, 2, 4, 5, 6]), (0, ![0, 1, 4, 2, 3, 5, 6]), (2, ![1, 2, 4, 0, 3, 5, 6]), (3, ![0, 1, 3, 2, 4, 5, 6]), (2, ![1, 0, 4, 2, 3, 5, 6]), (0, ![0, 1, 4, 2, 5, 3, 6]), (2, ![1, 2, 4, 0, 5, 3, 6]), (3, ![0, 1, 3, 2, 5, 4, 6]), (2, ![1, 0, 4, 2, 5, 3, 6]), (3, ![0, 1, 5, 2, 3, 4, 6]), (0, ![0, 1, 4, 2, 5, 6, 3]), (2, ![1, 2, 4, 0, 5, 6, 3]), (3, ![0, 1, 3, 2, 5, 6, 4]), (2, ![1, 0, 4, 2, 5, 6, 3]), (3, ![0, 1, 5, 2, 3, 6, 4]), (3, ![0, 1, 5, 2, 6, 3, 4])],
  ![(0, ![0,1,2,3,4,5,6]), (2, ![1, 2, 0, 3, 4, 5, 6]), (0, ![1, 0, 2, 3, 4, 5, 6]), (1, ![0, 1, 3, 2, 4, 5, 6]), (0, ![0,1,2,3,4,5,6]), (2, ![0, 1, 3, 2, 4, 5, 6]), (2, ![1, 2, 4, 3, 0, 5, 6]), (0, ![1, 0, 4, 2, 3, 5, 6]), (3, ![1, 0, 3, 2, 4, 5, 6]), (2, ![0, 1, 4, 2, 3, 5, 6]), (2, ![1, 2, 4, 3, 5, 0, 6]), (0, ![1, 0, 4, 2, 5, 3, 6]), (3, ![1, 0, 3, 2, 5, 4, 6]), (2, ![0, 1, 4, 2, 5, 3, 6]), (3, ![1, 0, 5, 2, 3, 4, 6]), (2, ![1, 2, 4, 3, 5, 6, 0]), (0, ![1, 0, 4, 2, 5, 6, 3]), (3, ![1, 0, 3, 2, 5, 6, 4]), (2, ![0, 1, 4, 2, 5, 6, 3]), (3, ![1, 0, 5, 2, 3, 6, 4]), (3, ![1, 0, 5, 2, 6, 3, 4])],
  ![(0, ![0,1,2,3,4,5,6]), (2, ![1, 0, 2, 3, 4, 5, 6]), (2, ![0, 1, 2, 3, 4, 5, 6]), (2, ![1, 0, 3, 2, 4, 5, 6]), (2, ![0, 1, 3, 2, 4, 5, 6]), (0, ![0,1,2,3,4,5,6]), (3, ![0, 1, 3, 4, 2, 5, 6]), (3, ![1, 0, 3, 4, 2, 5, 6]), (3, ![3, 4, 0, 1, 2, 5, 6]), (3, ![3, 4, 1, 0, 2, 5, 6]), (3, ![0, 1, 3, 4, 5, 2, 6]), (3, ![1, 0, 3, 4, 5, 2, 6]), (3, ![3, 4, 0, 1, 5, 2, 6]), (3, ![3, 4, 1, 0, 5, 2, 6]), (4, ![0, 1, 2, 3, 4, 5, 6]), (3, ![0, 1, 3, 4, 5, 6, 2]), (3, ![1, 0, 3, 4, 5, 6, 2]), (3, ![3, 4, 0, 1, 5, 6, 2]), (3, ![3, 4, 1, 0, 5, 6, 2]), (4, ![0, 1, 2, 3, 4, 6, 5]), (4, ![0, 1, 2, 3, 6, 4, 5])],
  ![(0, ![0,1,2,3,4,5,6]), (0, ![0, 1, 2, 4, 3, 5, 6]), (2, ![1, 2, 3, 4, 0, 5, 6]), (0, ![0, 1, 4, 2, 3, 5, 6]), (2, ![1, 2, 4, 3, 0, 5, 6]), (3, ![0, 1, 3, 4, 2, 5, 6]), (0, ![0,1,2,3,4,5,6]), (1, ![0, 1, 3, 4, 2, 5, 6]), (2, ![1, 0, 3, 4, 2, 5, 6]), (2, ![1, 0, 4, 3, 2, 5, 6]), (0, ![0, 1, 4, 5, 2, 3, 6]), (2, ![1, 2, 4, 5, 0, 3, 6]), (3, ![0, 1, 3, 5, 2, 4, 6]), (3, ![0, 1, 5, 3, 2, 4, 6]), (2, ![1, 0, 4, 5, 2, 3, 6]), (0, ![0, 1, 4, 5, 2, 6, 3]), (2, ![1, 2, 4, 5, 0, 6, 3]), (3, ![0, 1, 3, 5, 2, 6, 4]), (3, ![0, 1, 5, 3, 2, 6, 4]), (2, ![1, 0, 4, 5, 2, 6, 3]), (3, ![0, 1, 5, 6, 2, 3, 4])],
  ![(0, ![0,1,2,3,4,5,6]), (2, ![1, 2, 0, 4, 3, 5, 6]), (0, ![1, 0, 2, 4, 3, 5, 6]), (2, ![1, 2, 4, 0, 3, 5, 6]), (0, ![1, 0, 4, 2, 3, 5, 6]), (3, ![1, 0, 3, 4, 2, 5, 6]), (1, ![0, 1, 3, 4, 2, 5, 6]), (0, ![0,1,2,3,4,5,6]), (2, ![0, 1, 3, 4, 2, 5, 6]), (2, ![0, 1, 4, 3, 2, 5, 6]), (2, ![1, 2, 4, 5, 3, 0, 6]), (0, ![1, 0, 4, 5, 2, 3, 6]), (3, ![1, 0, 3, 5, 2, 4, 6]), (3, ![1, 0, 5, 3, 2, 4, 6]), (2, ![0, 1, 4, 5, 2, 3, 6]), (2, ![1, 2, 4, 5, 3, 6, 0]), (0, ![1, 0, 4, 5, 2, 6, 3]), (3, ![1, 0, 3, 5, 2, 6, 4]), (3, ![1, 0, 5, 3, 2, 6, 4]), (2, ![0, 1, 4, 5, 2, 6, 3]), (3, ![1, 0, 5, 6, 2, 3, 4])],
  ![(0, ![0,1,2,3,4,5,6]), (2, ![1, 0, 2, 4, 3, 5, 6]), (2, ![0, 1, 2, 4, 3, 5, 6]), (3, ![0, 1, 3, 2, 4, 5, 6]), (3, ![1, 0, 3, 2, 4, 5, 6]), (3, ![3, 4, 0, 1, 2, 5, 6]), (2, ![1, 0, 3, 4, 2, 5, 6]), (2, ![0, 1, 3, 4, 2, 5, 6]), (0, ![0,1,2,3,4,5,6]), (3, ![3, 4, 1, 2, 0, 5, 6]), (3, ![0, 1, 3, 5, 4, 2, 6]), (3, ![1, 0, 3, 5, 4, 2, 6]), (3, ![3, 4, 0, 5, 1, 2, 6]), (4, ![0, 1, 2, 4, 3, 5, 6]), (3, ![3, 4, 1, 5, 0, 2, 6]), (3, ![0, 1, 3, 5, 4, 6, 2]), (3, ![1, 0, 3, 5, 4, 6, 2]), (3, ![3, 4, 0, 5, 1, 6, 2]), (4, ![0, 1, 2, 4, 3, 6, 5]), (3, ![3, 4, 1, 5, 0, 6, 2]), (4, ![0, 1, 2, 6, 3, 4, 5])],
  ![(0, ![0,1,2,3,4,5,6]), (3, ![0, 1, 2, 3, 4, 5, 6]), (3, ![1, 0, 2, 3, 4, 5, 6]), (2, ![1, 0, 4, 2, 3, 5, 6]), (2, ![0, 1, 4, 2, 3, 5, 6]), (3, ![3, 4, 1, 0, 2, 5, 6]), (2, ![1, 0, 4, 3, 2, 5, 6]), (2, ![0, 1, 4, 3, 2, 5, 6]), (3, ![3, 4, 1, 2, 0, 5, 6]), (0, ![0,1,2,3,4,5,6]), (3, ![0, 1, 5, 3, 4, 2, 6]), (3, ![1, 0, 5, 3, 4, 2, 6]), (4, ![0, 1, 2, 4, 5, 3, 6]), (3, ![3, 4, 5, 0, 1, 2, 6]), (3, ![3, 4, 5, 1, 0, 2, 6]), (3, ![0, 1, 5, 3, 4, 6, 2]), (3, ![1, 0, 5, 3, 4, 6, 2]), (4, ![0, 1, 2, 4, 5, 6, 3]), (3, ![3, 4, 5, 0, 1, 6, 2]), (3, ![3, 4, 5, 1, 0, 6, 2]), (4, ![0, 1, 6, 2, 3, 4, 5])],
  ![(0, ![0,1,2,3,4,5,6]), (0, ![0, 1, 2, 4, 5, 3, 6]), (2, ![1, 2, 3, 4, 5, 0, 6]), (0, ![0, 1, 4, 2, 5, 3, 6]), (2, ![1, 2, 4, 3, 5, 0, 6]), (3, ![0, 1, 3, 4, 5, 2, 6]), (0, ![0, 1, 4, 5, 2, 3, 6]), (2, ![1, 2, 4, 5, 3, 0, 6]), (3, ![0, 1, 3, 5, 4, 2, 6]), (3, ![0, 1, 5, 3, 4, 2, 6]), (0, ![0,1,2,3,4,5,6]), (1, ![0, 1, 3, 4, 5, 2, 6]), (2, ![1, 0, 3, 4, 5, 2, 6]), (2, ![1, 0, 4, 3, 5, 2, 6]), (2, ![1, 0, 4, 5, 3, 2, 6]), (0, ![0, 1, 4, 5, 6, 2, 3]), (2, ![1, 2, 4, 5, 6, 0, 3]), (3, ![0, 1, 3, 5, 6, 2, 4]), (3, ![0, 1, 5, 3, 6, 2, 4]), (3, ![0, 1, 5, 6, 3, 2, 4]), (2, ![1, 0, 4, 5, 6, 2, 3])],
  ![(0, ![0,1,2,3,4,5,6]), (2, ![1, 2, 0, 4, 5, 3, 6]), (0, ![1, 0, 2, 4, 5, 3, 6]), (2, ![1, 2, 4, 0, 5, 3, 6]), (0, ![1, 0, 4, 2, 5, 3, 6]), (3, ![1, 0, 3, 4, 5, 2, 6]), (2, ![1, 2, 4, 5, 0, 3, 6]), (0, ![1, 0, 4, 5, 2, 3, 6]), (3, ![1, 0, 3, 5, 4, 2, 6]), (3, ![1, 0, 5, 3, 4, 2, 6]), (1, ![0, 1, 3, 4, 5, 2, 6]), (0, ![0,1,2,3,4,5,6]), (2, ![0, 1, 3, 4, 5, 2, 6]), (2, ![0, 1, 4, 3, 5, 2, 6]), (2, ![0, 1, 4, 5, 3, 2, 6]), (2, ![1, 2, 4, 5, 6, 3, 0]), (0, ![1, 0, 4, 5, 6, 2, 3]), (3, ![1, 0, 3, 5, 6, 2, 4]), (3, ![1, 0, 5, 3, 6, 2, 4]), (3, ![1, 0, 5, 6, 3, 2, 4]), (2, ![0, 1, 4, 5, 6, 2, 3])],
  ![(0, ![0,1,2,3,4,5,6]), (2, ![1, 0, 2, 4, 5, 3, 6]), (2, ![0, 1, 2, 4, 5, 3, 6]), (3, ![0, 1, 3, 2, 5, 4, 6]), (3, ![1, 0, 3, 2, 5, 4, 6]), (3, ![3, 4, 0, 1, 5, 2, 6]), (3, ![0, 1, 3, 5, 2, 4, 6]), (3, ![1, 0, 3, 5, 2, 4, 6]), (3, ![3, 4, 0, 5, 1, 2, 6]), (4, ![0, 1, 2, 4, 5, 3, 6]), (2, ![1, 0, 3, 4, 5, 2, 6]), (2, ![0, 1, 3, 4, 5, 2, 6]), (0, ![0,1,2,3,4,5,6]), (3, ![3, 4, 1, 2, 5, 0, 6]), (3, ![3, 4, 1, 5, 2, 0, 6]), (3, ![0, 1, 3, 5, 6, 4, 2]), (3, ![1, 0, 3, 5, 6, 4, 2]), (3, ![3, 4, 0, 5, 6, 1, 2]), (4, ![0, 1, 2, 4, 6, 3, 5]), (4, ![0, 1, 2, 6, 4, 3, 5]), (3, ![3, 4, 1, 5, 6, 0, 2])],
  ![(0, ![0,1,2,3,4,5,6]), (3, ![0, 1, 2, 3, 5, 4, 6]), (3, ![1, 0, 2, 3, 5, 4, 6]), (2, ![1, 0, 4, 2, 5, 3, 6]), (2, ![0, 1, 4, 2, 5, 3, 6]), (3, ![3, 4, 1, 0, 5, 2, 6]), (3, ![0, 1, 5, 3, 2, 4, 6]), (3, ![1, 0, 5, 3, 2, 4, 6]), (4, ![0, 1, 2, 4, 3, 5, 6]), (3, ![3, 4, 5, 0, 1, 2, 6]), (2, ![1, 0, 4, 3, 5, 2, 6]), (2, ![0, 1, 4, 3, 5, 2, 6]), (3, ![3, 4, 1, 2, 5, 0, 6]), (0, ![0,1,2,3,4,5,6]), (3, ![3, 4, 5, 1, 2, 0, 6]), (3, ![0, 1, 5, 3, 6, 4, 2]), (3, ![1, 0, 5, 3, 6, 4, 2]), (4, ![0, 1, 2, 4, 6, 5, 3]), (3, ![3, 4, 5, 0, 6, 1, 2]), (4, ![0, 1, 6, 2, 4, 3, 5]), (3, ![3, 4, 5, 1, 6, 0, 2])],
  ![(0, ![0,1,2,3,4,5,6]), (3, ![0, 1, 2, 5, 3, 4, 6]), (3, ![1, 0, 2, 5, 3, 4, 6]), (3, ![0, 1, 5, 2, 3, 4, 6]), (3, ![1, 0, 5, 2, 3, 4, 6]), (4, ![0, 1, 2, 3, 4, 5, 6]), (2, ![1, 0, 4, 5, 2, 3, 6]), (2, ![0, 1, 4, 5, 2, 3, 6]), (3, ![3, 4, 1, 5, 0, 2, 6]), (3, ![3, 4, 5, 1, 0, 2, 6]), (2, ![1, 0, 4, 5, 3, 2, 6]), (2, ![0, 1, 4, 5, 3, 2, 6]), (3, ![3, 4, 1, 5, 2, 0, 6]), (3, ![3, 4, 5, 1, 2, 0, 6]), (0, ![0,1,2,3,4,5,6]), (3, ![0, 1, 5, 6, 3, 4, 2]), (3, ![1, 0, 5, 6, 3, 4, 2]), (4, ![0, 1, 2, 6, 4, 5, 3]), (4, ![0, 1, 6, 2, 4, 5, 3]), (3, ![3, 4, 5, 6, 0, 1, 2]), (3, ![3, 4, 5, 6, 1, 0, 2])],
  ![(0, ![0,1,2,3,4,5,6]), (0, ![0, 1, 2, 4, 5, 6, 3]), (2, ![1, 2, 3, 4, 5, 6, 0]), (0, ![0, 1, 4, 2, 5, 6, 3]), (2, ![1, 2, 4, 3, 5, 6, 0]), (3, ![0, 1, 3, 4, 5, 6, 2]), (0, ![0, 1, 4, 5, 2, 6, 3]), (2, ![1, 2, 4, 5, 3, 6, 0]), (3, ![0, 1, 3, 5, 4, 6, 2]), (3, ![0, 1, 5, 3, 4, 6, 2]), (0, ![0, 1, 4, 5, 6, 2, 3]), (2, ![1, 2, 4, 5, 6, 3, 0]), (3, ![0, 1, 3, 5, 6, 4, 2]), (3, ![0, 1, 5, 3, 6, 4, 2]), (3, ![0, 1, 5, 6, 3, 4, 2]), (0, ![0,1,2,3,4,5,6]), (1, ![0, 1, 3, 4, 5, 6, 2]), (2, ![1, 0, 3, 4, 5, 6, 2]), (2, ![1, 0, 4, 3, 5, 6, 2]), (2, ![1, 0, 4, 5, 3, 6, 2]), (2, ![1, 0, 4, 5, 6, 3, 2])],
  ![(0, ![0,1,2,3,4,5,6]), (2, ![1, 2, 0, 4, 5, 6, 3]), (0, ![1, 0, 2, 4, 5, 6, 3]), (2, ![1, 2, 4, 0, 5, 6, 3]), (0, ![1, 0, 4, 2, 5, 6, 3]), (3, ![1, 0, 3, 4, 5, 6, 2]), (2, ![1, 2, 4, 5, 0, 6, 3]), (0, ![1, 0, 4, 5, 2, 6, 3]), (3, ![1, 0, 3, 5, 4, 6, 2]), (3, ![1, 0, 5, 3, 4, 6, 2]), (2, ![1, 2, 4, 5, 6, 0, 3]), (0, ![1, 0, 4, 5, 6, 2, 3]), (3, ![1, 0, 3, 5, 6, 4, 2]), (3, ![1, 0, 5, 3, 6, 4, 2]), (3, ![1, 0, 5, 6, 3, 4, 2]), (1, ![0, 1, 3, 4, 5, 6, 2]), (0, ![0,1,2,3,4,5,6]), (2, ![0, 1, 3, 4, 5, 6, 2]), (2, ![0, 1, 4, 3, 5, 6, 2]), (2, ![0, 1, 4, 5, 3, 6, 2]), (2, ![0, 1, 4, 5, 6, 3, 2])],
  ![(0, ![0,1,2,3,4,5,6]), (2, ![1, 0, 2, 4, 5, 6, 3]), (2, ![0, 1, 2, 4, 5, 6, 3]), (3, ![0, 1, 3, 2, 5, 6, 4]), (3, ![1, 0, 3, 2, 5, 6, 4]), (3, ![3, 4, 0, 1, 5, 6, 2]), (3, ![0, 1, 3, 5, 2, 6, 4]), (3, ![1, 0, 3, 5, 2, 6, 4]), (3, ![3, 4, 0, 5, 1, 6, 2]), (4, ![0, 1, 2, 4, 5, 6, 3]), (3, ![0, 1, 3, 5, 6, 2, 4]), (3, ![1, 0, 3, 5, 6, 2, 4]), (3, ![3, 4, 0, 5, 6, 1, 2]), (4, ![0, 1, 2, 4, 6, 5, 3]), (4, ![0, 1, 2, 6, 4, 5, 3]), (2, ![1, 0, 3, 4, 5, 6, 2]), (2, ![0, 1, 3, 4, 5, 6, 2]), (0, ![0,1,2,3,4,5,6]), (3, ![3, 4, 1, 2, 5, 6, 0]), (3, ![3, 4, 1, 5, 2, 6, 0]), (3, ![3, 4, 1, 5, 6, 2, 0])],
  ![(0, ![0,1,2,3,4,5,6]), (3, ![0, 1, 2, 3, 5, 6, 4]), (3, ![1, 0, 2, 3, 5, 6, 4]), (2, ![1, 0, 4, 2, 5, 6, 3]), (2, ![0, 1, 4, 2, 5, 6, 3]), (3, ![3, 4, 1, 0, 5, 6, 2]), (3, ![0, 1, 5, 3, 2, 6, 4]), (3, ![1, 0, 5, 3, 2, 6, 4]), (4, ![0, 1, 2, 4, 3, 6, 5]), (3, ![3, 4, 5, 0, 1, 6, 2]), (3, ![0, 1, 5, 3, 6, 2, 4]), (3, ![1, 0, 5, 3, 6, 2, 4]), (4, ![0, 1, 2, 4, 6, 3, 5]), (3, ![3, 4, 5, 0, 6, 1, 2]), (4, ![0, 1, 6, 2, 4, 5, 3]), (2, ![1, 0, 4, 3, 5, 6, 2]), (2, ![0, 1, 4, 3, 5, 6, 2]), (3, ![3, 4, 1, 2, 5, 6, 0]), (0, ![0,1,2,3,4,5,6]), (3, ![3, 4, 5, 1, 2, 6, 0]), (3, ![3, 4, 5, 1, 6, 2, 0])],
  ![(0, ![0,1,2,3,4,5,6]), (3, ![0, 1, 2, 5, 3, 6, 4]), (3, ![1, 0, 2, 5, 3, 6, 4]), (3, ![0, 1, 5, 2, 3, 6, 4]), (3, ![1, 0, 5, 2, 3, 6, 4]), (4, ![0, 1, 2, 3, 4, 6, 5]), (2, ![1, 0, 4, 5, 2, 6, 3]), (2, ![0, 1, 4, 5, 2, 6, 3]), (3, ![3, 4, 1, 5, 0, 6, 2]), (3, ![3, 4, 5, 1, 0, 6, 2]), (3, ![0, 1, 5, 6, 3, 2, 4]), (3, ![1, 0, 5, 6, 3, 2, 4]), (4, ![0, 1, 2, 6, 4, 3, 5]), (4, ![0, 1, 6, 2, 4, 3, 5]), (3, ![3, 4, 5, 6, 0, 1, 2]), (2, ![1, 0, 4, 5, 3, 6, 2]), (2, ![0, 1, 4, 5, 3, 6, 2]), (3, ![3, 4, 1, 5, 2, 6, 0]), (3, ![3, 4, 5, 1, 2, 6, 0]), (0, ![0,1,2,3,4,5,6]), (3, ![3, 4, 5, 6, 1, 2, 0])],
  ![(0, ![0,1,2,3,4,5,6]), (3, ![0, 1, 2, 5, 6, 3, 4]), (3, ![1, 0, 2, 5, 6, 3, 4]), (3, ![0, 1, 5, 2, 6, 3, 4]), (3, ![1, 0, 5, 2, 6, 3, 4]), (4, ![0, 1, 2, 3, 6, 4, 5]), (3, ![0, 1, 5, 6, 2, 3, 4]), (3, ![1, 0, 5, 6, 2, 3, 4]), (4, ![0, 1, 2, 6, 3, 4, 5]), (4, ![0, 1, 6, 2, 3, 4, 5]), (2, ![1, 0, 4, 5, 6, 2, 3]), (2, ![0, 1, 4, 5, 6, 2, 3]), (3, ![3, 4, 1, 5, 6, 0, 2]), (3, ![3, 4, 5, 1, 6, 0, 2]), (3, ![3, 4, 5, 6, 1, 0, 2]), (2, ![1, 0, 4, 5, 6, 3, 2]), (2, ![0, 1, 4, 5, 6, 3, 2]), (3, ![3, 4, 1, 5, 6, 2, 0]), (3, ![3, 4, 5, 1, 6, 2, 0]), (3, ![3, 4, 5, 6, 1, 2, 0]), (0, ![0,1,2,3,4,5,6])]
]

private inductive Entry where
  | capacity (label : Fin 7)
  | deficient (witness : Nat)
  | representative (p : Fin 8) (labels : Fin 7 → Fin 7) (rows : Fin 21 → Fin 21)

private def baseTable : Entry := .representative 0 ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
private def tableTwo : Fin 2 → Fin 70 → Entry :=
  ![![.representative 1 ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4, .capacity 3, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3], ![.representative 2 ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], .representative 2 ![0, 1, 3, 2, 4, 5, 6] ![0, 1, 4, 5, 2, 3, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 16, 18, 17, 19, 20], .representative 2 ![2, 3, 0, 1, 4, 5, 6] ![0, 1, 2, 4, 3, 5, 8, 9, 6, 7, 12, 13, 10, 11, 14, 17, 18, 15, 16, 19, 20], .representative 2 ![3, 2, 0, 1, 4, 5, 6] ![0, 1, 3, 5, 2, 4, 8, 9, 7, 6, 12, 13, 11, 10, 14, 17, 18, 16, 15, 19, 20], .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .representative 7 ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4]]
private def tableThree : Fin 5 → Fin 35 → Fin 35 → Entry :=
  ![
  ![
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 3, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 3, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 3, .capacity 1, .capacity 2, .capacity 1, .capacity 3, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 3, .capacity 5, .capacity 1, .capacity 2, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .capacity 4, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 1, .capacity 4, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 4, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 5, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 4],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 6, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 4],
    ![.capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 5, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 4],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4]
  ],
  ![
    ![.deficient 62, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3, .capacity 3],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4]
  ],
  ![
    ![.capacity 0, .capacity 0, .capacity 0, .representative 3 ![2, 0, 1, 3, 4, 5, 6] ![0, 1, 2, 3, 5, 4, 7, 8, 6, 9, 11, 12, 10, 13, 14, 16, 17, 15, 18, 19, 20], .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 6, .capacity 6, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 3, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 3, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.representative 3 ![2, 0, 1, 3, 4, 5, 6] ![0, 2, 1, 3, 5, 4, 7, 8, 6, 9, 11, 12, 10, 13, 14, 16, 17, 15, 18, 19, 20], .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 3, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 3, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 6, .capacity 6, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 6, .capacity 6, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 3, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4],
    ![.capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4]
  ],
  ![
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .representative 4 ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 5],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .representative 5 ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 6, .capacity 1, .capacity 6, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 5],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .representative 5 ![0, 1, 2, 4, 3, 5, 6] ![0, 2, 1, 3, 7, 8, 9, 4, 5, 6, 10, 11, 12, 14, 13, 15, 16, 17, 19, 18, 20], .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 3, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 5],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 3, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 3, .capacity 1, .capacity 2, .capacity 5, .capacity 1, .capacity 2, .capacity 3, .capacity 1, .capacity 2, .capacity 1, .capacity 3, .capacity 1, .capacity 2, .capacity 6, .capacity 1, .capacity 2, .capacity 3, .capacity 5, .capacity 1, .capacity 2, .capacity 3, .capacity 5],
    ![.capacity 1, .capacity 1, .representative 5 ![0, 1, 2, 4, 3, 5, 6] ![0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11, 12, 14, 13, 15, 16, 17, 19, 18, 20], .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 2, .representative 5 ![0, 1, 2, 3, 4, 5, 6] ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 4],
    ![.representative 4 ![0, 1, 2, 3, 4, 5, 6] ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 5, .capacity 1, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 5],
    ![.capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 5],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 5],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 5],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 5],
    ![.capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 5, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 4],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 6, .capacity 1, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 6, .capacity 1, .capacity 6, .capacity 6, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 5],
    ![.capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 6, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 5],
    ![.capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 5],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 6, .capacity 1, .capacity 6, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 5],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 3, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 5],
    ![.capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 6, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 4],
    ![.capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5],
    ![.capacity 1, .capacity 1, .capacity 5, .capacity 1, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 5],
    ![.capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5],
    ![.capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 5],
    ![.capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4]
  ],
  ![
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 2, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 2, .capacity 0, .capacity 1, .capacity 2, .representative 6 ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 2, .capacity 0, .capacity 1, .capacity 2, .capacity 6, .capacity 0, .capacity 1, .capacity 2, .capacity 6, .capacity 6],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 3, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 3, .capacity 0, .capacity 1, .representative 6 ![0, 1, 3, 2, 4, 5, 6] ![0, 1, 2, 5, 6, 3, 4, 7, 8, 10, 9, 11, 12, 14, 13, 15, 16, 18, 17, 19, 20], .capacity 3, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 3, .capacity 0, .capacity 1, .capacity 6, .capacity 3, .capacity 0, .capacity 1, .capacity 6, .capacity 3, .capacity 6],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 3, .capacity 2, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 3, .capacity 2, .capacity 0, .representative 6 ![2, 3, 0, 1, 4, 5, 6] ![0, 1, 2, 3, 5, 4, 6, 9, 10, 7, 8, 13, 14, 11, 12, 17, 18, 15, 16, 19, 20], .capacity 2, .capacity 3, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 3, .capacity 2, .capacity 0, .capacity 6, .capacity 2, .capacity 3, .capacity 0, .capacity 6, .capacity 2, .capacity 3, .capacity 6],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 3, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 3, .capacity 1, .capacity 2, .representative 6 ![2, 3, 4, 5, 0, 1, 6] ![0, 2, 1, 7, 11, 8, 12, 9, 13, 3, 4, 10, 14, 5, 6, 19, 20, 15, 16, 17, 18], .capacity 1, .capacity 2, .capacity 3, .capacity 1, .capacity 2, .capacity 1, .capacity 3, .capacity 1, .capacity 2, .capacity 6, .capacity 1, .capacity 2, .capacity 3, .capacity 6, .capacity 1, .capacity 2, .capacity 3, .capacity 6],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 4, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .representative 6 ![0, 1, 4, 5, 2, 3, 6] ![0, 1, 2, 7, 8, 11, 12, 3, 4, 9, 13, 5, 6, 10, 14, 15, 16, 19, 20, 17, 18], .capacity 0, .capacity 1, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 6, .capacity 0, .capacity 1, .capacity 4, .capacity 4, .capacity 0, .capacity 1, .capacity 6, .capacity 6, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 4, .capacity 2, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .deficient 650, .capacity 2, .capacity 0, .capacity 4, .capacity 2, .capacity 4, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 6, .capacity 2, .capacity 0, .capacity 4, .capacity 2, .capacity 4, .capacity 0, .capacity 6, .capacity 2, .capacity 6, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .deficient 786, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 4, .capacity 1, .capacity 2, .capacity 4, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 3, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 0, .deficient 1186, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 4, .capacity 4, .capacity 3, .capacity 0, .capacity 6, .capacity 6, .capacity 3, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .deficient 1346, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 4, .capacity 1, .capacity 4, .capacity 3, .capacity 6, .capacity 1, .capacity 6, .capacity 3, .capacity 4],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .representative 6 ![0, 1, 4, 5, 3, 2, 6] ![0, 2, 1, 11, 12, 7, 8, 3, 4, 13, 9, 5, 6, 14, 10, 15, 16, 20, 19, 17, 18], .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 3, .capacity 6, .capacity 6, .capacity 2, .capacity 3, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .representative 6 ![0, 1, 4, 5, 3, 2, 6] ![0, 1, 2, 11, 12, 7, 8, 3, 4, 13, 9, 5, 6, 14, 10, 15, 16, 20, 19, 17, 18], .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 5, .capacity 0, .capacity 1, .capacity 5, .capacity 5, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 6, .capacity 0, .capacity 1, .capacity 6, .capacity 6, .capacity 0, .capacity 1, .capacity 5, .capacity 5, .capacity 5],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .deficient 10250, .capacity 2, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 5, .capacity 2, .capacity 0, .capacity 5, .capacity 2, .capacity 5, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 6, .capacity 2, .capacity 0, .capacity 6, .capacity 2, .capacity 6, .capacity 0, .capacity 5, .capacity 2, .capacity 5, .capacity 5],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .deficient 12306, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 5, .capacity 1, .capacity 2, .capacity 5, .capacity 5],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 3, .capacity 0, .capacity 0, .deficient 18466, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 5, .capacity 5, .capacity 3, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 6, .capacity 6, .capacity 3, .capacity 0, .capacity 5, .capacity 5, .capacity 3, .capacity 5],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .deficient 20546, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .capacity 5, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 6, .capacity 1, .capacity 6, .capacity 3, .capacity 5, .capacity 1, .capacity 5, .capacity 3, .capacity 5],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .representative 6 ![0, 1, 4, 5, 2, 3, 6] ![0, 2, 1, 7, 8, 11, 12, 3, 4, 9, 13, 5, 6, 10, 14, 15, 16, 19, 20, 17, 18], .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 3, .capacity 5, .capacity 5, .capacity 2, .capacity 3, .capacity 5],
    ![.capacity 0, .capacity 0, .capacity 0, .representative 6 ![2, 3, 4, 5, 0, 1, 6] ![0, 1, 2, 7, 11, 8, 12, 9, 13, 3, 4, 10, 14, 5, 6, 19, 20, 15, 16, 17, 18], .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 6, .capacity 6, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 5, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 1, .capacity 1, .representative 6 ![2, 3, 0, 1, 4, 5, 6] ![0, 2, 1, 3, 5, 4, 6, 9, 10, 7, 8, 13, 14, 11, 12, 17, 18, 15, 16, 19, 20], .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 4],
    ![.capacity 2, .representative 6 ![0, 1, 3, 2, 4, 5, 6] ![0, 2, 1, 5, 6, 3, 4, 7, 8, 10, 9, 11, 12, 14, 13, 15, 16, 18, 17, 19, 20], .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 4],
    ![.representative 6 ![0, 1, 2, 3, 4, 5, 6] ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 6, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 6, .capacity 0, .capacity 1, .capacity 6, .capacity 6, .capacity 0, .capacity 0, .capacity 1, .capacity 0, .capacity 1, .capacity 6, .capacity 0, .capacity 1, .capacity 6, .capacity 6, .capacity 0, .capacity 1, .capacity 6, .capacity 6, .capacity 6],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 6, .capacity 2, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 6, .capacity 2, .capacity 0, .capacity 6, .capacity 2, .capacity 6, .capacity 0, .capacity 0, .capacity 2, .capacity 0, .capacity 6, .capacity 2, .capacity 0, .capacity 6, .capacity 2, .capacity 6, .capacity 0, .capacity 6, .capacity 2, .capacity 6, .capacity 6],
    ![.capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 1, .capacity 2, .capacity 1, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 6, .capacity 1, .capacity 2, .capacity 6, .capacity 6],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 3, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 6, .capacity 6, .capacity 3, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 3, .capacity 3, .capacity 0, .capacity 6, .capacity 6, .capacity 3, .capacity 0, .capacity 6, .capacity 6, .capacity 3, .capacity 6],
    ![.capacity 1, .capacity 1, .capacity 3, .capacity 1, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 6, .capacity 1, .capacity 6, .capacity 3, .capacity 1, .capacity 6, .capacity 1, .capacity 3, .capacity 1, .capacity 3, .capacity 6, .capacity 1, .capacity 6, .capacity 3, .capacity 6, .capacity 1, .capacity 6, .capacity 3, .capacity 6],
    ![.capacity 2, .capacity 3, .capacity 2, .capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 3, .capacity 6, .capacity 2, .capacity 2, .capacity 3, .capacity 3, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 3, .capacity 6, .capacity 6, .capacity 2, .capacity 3, .capacity 6],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 0, .capacity 4, .capacity 0, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 6, .capacity 6, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 6, .capacity 6, .capacity 0, .capacity 4, .capacity 4, .capacity 4, .capacity 0, .capacity 6, .capacity 6, .capacity 6, .capacity 4],
    ![.capacity 1, .capacity 1, .capacity 6, .capacity 1, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 4, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 4, .capacity 1, .capacity 4, .capacity 4, .capacity 6, .capacity 1, .capacity 6, .capacity 6, .capacity 4],
    ![.capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 4, .capacity 2, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 4, .capacity 4, .capacity 2, .capacity 4, .capacity 6, .capacity 6, .capacity 2, .capacity 6, .capacity 4],
    ![.capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 3, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 4, .capacity 4, .capacity 4, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 4],
    ![.capacity 0, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 6, .capacity 6, .capacity 0, .capacity 0, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 0, .capacity 5, .capacity 5, .capacity 5, .capacity 0, .capacity 0, .capacity 6, .capacity 0, .capacity 6, .capacity 6, .capacity 0, .capacity 6, .capacity 6, .capacity 6, .capacity 0, .capacity 5, .capacity 5, .capacity 5, .capacity 5],
    ![.capacity 1, .capacity 1, .capacity 6, .capacity 1, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 1, .capacity 6, .capacity 6, .capacity 1, .capacity 6, .capacity 6, .capacity 5, .capacity 1, .capacity 5, .capacity 5, .capacity 5],
    ![.capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 5, .capacity 2, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 6, .capacity 2, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 6, .capacity 6, .capacity 2, .capacity 6, .capacity 5, .capacity 5, .capacity 2, .capacity 5, .capacity 5],
    ![.capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 3, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 3, .capacity 3, .capacity 6, .capacity 6, .capacity 6, .capacity 3, .capacity 5, .capacity 5, .capacity 5, .capacity 3, .capacity 5],
    ![.capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 6, .capacity 4, .capacity 4, .capacity 4, .capacity 4, .capacity 5, .capacity 5, .capacity 5, .capacity 5, .capacity 4]
  ]
]

theorem relabel
    (G : SimpleGraph (Fin 21)) (P Q : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (f : Fin 7 ↪ Fin 7) (g : Fin 21 ↪ Fin 21)
    (matching : ∀ i, ((P (g i)).map f) = Q i)
    (closed : ∀ (K : SimpleGraph (Fin 21)), K.CliqueFree 3 →
      (∀ i j, K.Adj i j → Disjoint (Q i) (Q j)) →
      (∀ I : Finset (Fin 21), Kᶜ.IsClique I → I.card ≤ (I.biUnion Q).card) → False) : False := by
  classical
  apply closed (G.comap g) (CliqueFree.comap (SimpleGraph.Embedding.comap g G).isContained tri)
  · intro i j edge
    rw [← matching i, ← matching j]
    exact (Finset.disjoint_map _).mpr (dis _ _ edge)
  · intro I free
    have independent : Gᶜ.IsClique (I.map g) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (free hi hj (fun eq => ne (congrArg g eq))).2⟩
    have covered : ((I.map g).biUnion P).map f = I.biUnion Q := by
      ext x
      simp only [mem_map, mem_biUnion, ← matching]
      constructor
      · rintro ⟨y, ⟨_, ⟨i, hi, rfl⟩, hy⟩, rfl⟩
        exact ⟨i, hi, y, hy, rfl⟩
      · rintro ⟨i, hi, y, hy, rfl⟩
        exact ⟨y, ⟨g i, ⟨i, hi, rfl⟩, hy⟩, rfl⟩
    have c := hall _ independent
    rw [card_map, ← card_map f, covered] at c
    exact c


private def rowsFromMask (m : Nat) : Finset (Fin 21) :=
  Finset.univ.filter (fun i => m.testBit i.val)

private def valid (P : Fin 21 → Finset (Fin 7)) : Entry → Prop
  | .capacity a => 7 < (Finset.univ.filter (fun i => a ∈ P i)).card
  | .deficient m =>
      let I := rowsFromMask m
      (I.biUnion P).card < I.card ∧
        ∀ i j : I, i.val < j.val → ¬Disjoint (P i) (P j)
  | .representative p f g =>
      Function.Injective f ∧ Function.Injective g ∧
      ∀ i, ((P (g i)).image f) = OMA.Ramsey38.Excess99.profiles p i

private instance (P : Fin 21 → Finset (Fin 7)) (en : Entry) : Decidable (valid P en) := by
  cases en <;> unfold valid Function.Injective <;> infer_instance

private theorem label_capacity (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (a : Fin 7) : (Finset.univ.filter (fun i => a ∈ P i)).card ≤ 7 := by
  classical
  let I := Finset.univ.filter (fun i => a ∈ P i)
  have free : Gᶜ.IsClique I := by
    intro i hi j hj ne
    exact ⟨ne, fun e => Finset.disjoint_left.mp (dis i j e) (mem_filter.mp hi).2
      (mem_filter.mp hj).2⟩
  exact (hall I free).trans (by simpa using card_le_univ (I.biUnion P))

private theorem valid_impossible
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (en : Entry) (ok : valid P en) : False := by
  classical
  cases en with
  | capacity a => exact (Nat.not_le_of_gt ok) (label_capacity G P dis hall a)
  | deficient m =>
      change ((rowsFromMask m).biUnion P).card < (rowsFromMask m).card ∧
        ∀ i j : rowsFromMask m, i.val < j.val → ¬Disjoint (P i) (P j) at ok
      obtain ⟨small, apart⟩ := ok
      have free : Gᶜ.IsClique (rowsFromMask m) := by
        intro i hi j hj ne
        refine ⟨ne, ?_⟩
        rcases lt_or_gt_of_ne ne with h | h
        · exact fun e => apart ⟨i, hi⟩ ⟨j, hj⟩ h (dis i j e)
        · exact fun e => apart ⟨j, hj⟩ ⟨i, hi⟩ h (dis j i e.symm)
      exact (Nat.not_le_of_gt small) (hall _ free)
  | representative p f g =>
      obtain ⟨hf, hg, hs⟩ := ok
      let fe : Fin 7 ↪ Fin 7 := ⟨f, hf⟩
      let ge : Fin 21 ↪ Fin 21 := ⟨g, hg⟩
      apply relabel G P (OMA.Ramsey38.Excess99.profiles p) tri dis hall fe ge
      · intro i
        rw [Finset.map_eq_image]
        exact hs i
      · exact OMA.Ramsey38.Excess99.normalized_impossible p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem base_valid : valid base baseTable := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem two_valid (k : Fin 2) (i : Fin 70) :
    valid (two k (tripleOrQuad i)) (tableTwo k i) := by
  fin_cases k <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
private theorem three_valid (k : Fin 5) (i : Fin 35) :
    ∀ j : Fin 35, valid (three k (tripleSets i) (tripleSets j)) (tableThree k i j) := by
  fin_cases k <;> fin_cases i <;> decide +kernel

theorem base_impossible (G : SimpleGraph (Fin 21)) (tri : G.CliqueFree 3)
    (dis : ∀ i j, G.Adj i j → Disjoint (base i) (base j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion base).card) : False :=
  valid_impossible G _ tri dis hall _ base_valid

private theorem tripleOrQuad_mem :
    ∀ T : Finset (Fin 7), (T.card = 3 ∨ T.card = 4) → ∃ i, tripleOrQuad i = T := by
  decide +kernel

private theorem triple_mem :
    ∀ T : Finset (Fin 7), T.card = 3 → ∃ i, tripleSets i = T := by
  decide +kernel

private theorem allPairs_mem :
    ∀ T : Finset (Fin 7), T.card = 2 → ∃ i, allPairs i = T := by
  decide +kernel

theorem two_impossible (k : Fin 2) (T : Finset (Fin 7)) (h : T.card = 3 ∨ T.card = 4)
    (G : SimpleGraph (Fin 21)) (tri : G.CliqueFree 3)
    (dis : ∀ i j, G.Adj i j → Disjoint (two k T i) (two k T j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (two k T)).card) : False := by
  obtain ⟨i, eq⟩ := tripleOrQuad_mem T h
  subst T
  exact valid_impossible G _ tri dis hall _ (two_valid k i)

theorem three_impossible (k : Fin 5) (T U : Finset (Fin 7)) (hT : T.card = 3) (hU : U.card = 3)
    (G : SimpleGraph (Fin 21)) (tri : G.CliqueFree 3)
    (dis : ∀ i j, G.Adj i j → Disjoint (three k T U i) (three k T U j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (three k T U)).card) : False := by
  obtain ⟨i, eq⟩ := triple_mem T hT
  obtain ⟨j, eq'⟩ := triple_mem U hU
  subst T
  subst U
  exact valid_impossible G _ tri dis hall _ (three_valid k i j)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
private theorem threeMove_sound (i : Fin 21) :
    ∀ j : Fin 21, allPairs i ≠ {0,1} → allPairs j ≠ {0,1} → allPairs i ≠ allPairs j →
      Function.Injective (threeMissingMove i j).2 ∧
        ({( {0,1} : Finset (Fin 7)), allPairs i, allPairs j} :
          Finset (Finset (Fin 7))).image (fun S => S.image (threeMissingMove i j).2) =
          missingThree (threeMissingMove i j).1 := by
  fin_cases i <;> decide +kernel

theorem normalize_three_at_zero (Q R : Finset (Fin 7)) (hq : Q.card = 2) (hr : R.card = 2)
    (qne : Q ≠ {0,1}) (rne : R ≠ {0,1}) (ne : Q ≠ R) :
    ∃ k : Fin 5, ∃ σ : Equiv.Perm (Fin 7),
      ({({0,1} : Finset (Fin 7)), Q, R} : Finset (Finset (Fin 7))).image
        (fun S => S.map σ.toEmbedding) = missingThree k := by
  classical
  obtain ⟨i, rfl⟩ := allPairs_mem Q hq
  obtain ⟨j, rfl⟩ := allPairs_mem R hr
  obtain ⟨hi, he⟩ := threeMove_sound i j qne rne ne
  let f := (threeMissingMove i j).2
  let σ := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨(threeMissingMove i j).1, σ, ?_⟩
  simp_rw [Finset.map_eq_image]
  exact he

end OMA.Ramsey38.RootedH2

namespace OMA.Ramsey38.RootedH2

open Finset SimpleGraph OMA.Ramsey38.Profile
open scoped BigOperators

private theorem basePairs_ok :
    Function.Injective pairsOne ∧ (∀ i, pairsOne i ∈ pairUniverse \ missingOne) := by
  decide +kernel

private theorem twoPairs_ok (k : Fin 2) :
    Function.Injective (pairsTwo k) ∧ (∀ i, pairsTwo k i ∈ pairUniverse \ missingTwo k) := by
  fin_cases k <;> decide +kernel

private theorem threePairs_ok (k : Fin 5) :
    Function.Injective (pairsThree k) ∧ (∀ i, pairsThree k i ∈ pairUniverse \ missingThree k) := by
  fin_cases k <;> decide +kernel

private def consRows {n : Nat} (T : Finset (Fin 7))
    (P : Fin n → Finset (Fin 7)) (i : Fin (n + 1)) : Finset (Fin 7) := Fin.cases T P i

private theorem pairRows_cons {n : Nat} (T : Finset (Fin 7)) (size : T.card ≠ 2)
    (P : Fin n → Finset (Fin 7)) (S : Finset (Finset (Fin 7)))
    (members : ∀ i, (P i).card = 2 → P i ∈ S)
    (inj : ∀ i j, (P i).card = 2 → (P j).card = 2 → P i = P j → i = j) :
    (∀ i : Fin (n + 1), (consRows T P i).card = 2 → consRows T P i ∈ S) ∧
    (∀ i j : Fin (n + 1), (consRows T P i).card = 2 → (consRows T P j).card = 2 →
      consRows T P i = consRows T P j → i = j) := by
  constructor
  · intro i hi
    cases i using Fin.cases with
    | zero => exact (size hi).elim
    | succ i => exact members i hi
  · intro i j hi hj eq
    cases i using Fin.cases with
    | zero => exact (size hi).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (size hj).elim
      | succ j => exact congrArg Fin.succ (inj i j hi hj eq)

private theorem base_data :
    (∀ i, i ∈ pairRows base → base i ∈ pairUniverse \ missingOne) ∧
    Set.InjOn base ↑(pairRows base) ∧
    ∀ i : Fin 21, (base i).card ≠ 2 → i = 0 := by
  obtain ⟨inj, mem⟩ := basePairs_ok
  have data := pairRows_cons (Finset.univ : Finset (Fin 7)) (by simp)
    pairsOne _ (fun i _ => mem i) (fun _ _ _ _ e => inj e)
  refine ⟨fun i h => data.1 i ((pairRows_mem _ _).mp h),
    fun i hi j hj eq => data.2 i j ((pairRows_mem _ _).mp hi) ((pairRows_mem _ _).mp hj) eq, ?_⟩
  exact Fin.cases (fun _ => rfl)
    (fun i h => (h ((pairUniverse_mem _).mp (mem_sdiff.mp (mem i)).1)).elim)

private theorem two_data (k : Fin 2) (T : Finset (Fin 7)) (ht : T.card ≠ 2) :
    (∀ i, i ∈ pairRows (two k T) → two k T i ∈ pairUniverse \ missingTwo k) ∧
    Set.InjOn (two k T) ↑(pairRows (two k T)) ∧
    ∀ i : Fin 21, (two k T i).card ≠ 2 → i = 0 ∨ i = 1 := by
  obtain ⟨inj, mem⟩ := twoPairs_ok k
  have d0 := pairRows_cons T ht (pairsTwo k) _ (fun i _ => mem i) (fun _ _ _ _ e => inj e)
  have d1 := pairRows_cons (Finset.univ : Finset (Fin 7)) (by simp) _ _ d0.1 d0.2
  refine ⟨fun i h => d1.1 i ((pairRows_mem _ _).mp h),
    fun i hi j hj eq => d1.2 i j ((pairRows_mem _ _).mp hi) ((pairRows_mem _ _).mp hj) eq, ?_⟩
  exact Fin.cases (fun _ => Or.inl rfl) (Fin.cases (fun _ => Or.inr rfl)
    (fun i h => (h ((pairUniverse_mem _).mp (mem_sdiff.mp (mem i)).1)).elim))

private theorem three_data (k : Fin 5) (T U : Finset (Fin 7))
    (ht : T.card ≠ 2) (hu : U.card ≠ 2) :
    (∀ i, i ∈ pairRows (three k T U) → three k T U i ∈ pairUniverse \ missingThree k) ∧
    Set.InjOn (three k T U) ↑(pairRows (three k T U)) ∧
    ∀ i : Fin 21, (three k T U i).card ≠ 2 → i = 0 ∨ i = 1 ∨ i = 2 := by
  obtain ⟨inj, mem⟩ := threePairs_ok k
  have d0 := pairRows_cons U hu (pairsThree k) _ (fun i _ => mem i) (fun _ _ _ _ e => inj e)
  have d1 := pairRows_cons T ht _ _ d0.1 d0.2
  have d2 := pairRows_cons (Finset.univ : Finset (Fin 7)) (by simp) _ _ d1.1 d1.2
  refine ⟨fun i h => d2.1 i ((pairRows_mem _ _).mp h),
    fun i hi j hj eq => d2.2 i j ((pairRows_mem _ _).mp hi) ((pairRows_mem _ _).mp hj) eq, ?_⟩
  exact Fin.cases (fun _ => Or.inl rfl) (Fin.cases (fun _ => Or.inr (Or.inl rfl))
    (Fin.cases (fun _ => Or.inr (Or.inr rfl))
    (fun i h => (h ((pairUniverse_mem _).mp (mem_sdiff.mp (mem i)).1)).elim)))

private theorem normalize_missing_two (Q R : Finset (Fin 7)) (hq : Q.card = 2)
    (hr : R.card = 2) (ne : Q ≠ R) :
    ∃ k : Fin 2, ∃ σ : Equiv.Perm (Fin 7),
      ({Q,R} : Finset (Finset (Fin 7))).image (fun S => S.map σ.toEmbedding) =
        missingTwo k := by
  obtain ⟨b,σ,eq⟩ := normalize_two Q R hq hr ne
  cases b
  · exact ⟨0,σ,eq⟩
  · exact ⟨1,σ,eq⟩

private theorem normalize_missing_three (Q R S : Finset (Fin 7))
    (hq : Q.card = 2) (hr : R.card = 2) (hs : S.card = 2)
    (qr : Q ≠ R) (qs : Q ≠ S) (rs : R ≠ S) :
    ∃ k : Fin 5, ∃ σ : Equiv.Perm (Fin 7),
      ({Q,R,S} : Finset (Finset (Fin 7))).image (fun X => X.map σ.toEmbedding) =
        missingThree k := by
  classical
  obtain ⟨τ,qe⟩ := normalize_one Q hq
  let R' := R.map τ.toEmbedding
  let S' := S.map τ.toEmbedding
  have qr' : R' ≠ {0,1} := fun e =>
    qr ((Finset.map_injective _ (qe.trans e.symm)))
  have qs' : S' ≠ {0,1} := fun e =>
    qs ((Finset.map_injective _ (qe.trans e.symm)))
  have rs' : R' ≠ S' := fun e => rs (Finset.map_injective _ e)
  obtain ⟨k,φ,eq⟩ := normalize_three_at_zero R' S' (by simp [R',hr]) (by simp [S',hs]) qr' qs' rs'
  have eq1 : ({Q,R,S} : Finset (Finset (Fin 7))).image (fun X => X.map τ.toEmbedding) =
      {{0,1}, R', S'} := by simp [qe, R', S']
  refine ⟨k,τ.trans φ, ?_⟩
  rw [← eq, ← eq1, image_image]
  apply image_congr
  intro X _
  simp [Finset.map_map]

private theorem full_cases (P : Fin 21 → Finset (Fin 7)) (v : Fin 21) (hv : P v = univ)
    (hmin : ∀ i, 2 ≤ (P i).card) (hcap : (∑ i, (P i).card) ≤ 49) :
    (∀ i ≠ v, (P i).card = 2) ∨
    (∃ x : Fin 21, x ≠ v ∧ ((P x).card = 3 ∨ (P x).card = 4) ∧
      ∀ i, i ≠ v → i ≠ x → (P i).card = 2) ∨
    (∃ x y : Fin 21, x ≠ v ∧ y ≠ v ∧ x ≠ y ∧
      (P x).card = 3 ∧ (P y).card = 3 ∧ ∀ i, i ≠ v → i ≠ x → i ≠ y → (P i).card = 2) := by
  classical
  let w (i : Fin 21) := if i = v then 0 else (P i).card - 2
  let E := (univ : Finset (Fin 21)).filter (fun i => 0 < w i)
  have wv : w v = 0 := by simp [w]
  have sizev : (P v).card = 7 := by simp [hv]
  have hw (i : Fin 21) (ni : i ≠ v) : (P i).card = 2 + w i := by
    have mn := hmin i
    simp [w, ni]
    omega
  have total : (∑ i, w i) ≤ 2 := by
    have eq : (∑ i, (P i).card) = (∑ i : Fin 21, (if i = v then 7 else 2 : Nat)) + ∑ i, w i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : i = v
      · simp [e, wv, sizev]
      · simpa only [if_neg e] using hw i e
    have c : (∑ i : Fin 21, (if i = v then 7 else 2 : Nat)) = 47 := by
      rw [Fin.sum_univ_succAbove (fun i : Fin 21 => (if i = v then 7 else 2 : Nat)) v]
      simp [Fin.succAbove_ne]
    omega
  have hw' (i : Fin 21) : (if 0 < w i then w i else 0) = w i := by split <;> omega
  have totalE : (∑ i ∈ E, w i) ≤ 2 := by
    rw [show E = univ.filter (fun i => 0 < w i) from rfl, sum_filter]
    simpa only [hw'] using total
  have eMem (i : Fin 21) : i ∈ E ↔ 0 < w i := by simp [E]
  have sizeE : E.card ≤ 2 := by
    calc
      E.card = ∑ _ ∈ E, (1 : Nat) := by simp
      _ ≤ ∑ i ∈ E, w i := sum_le_sum (fun i h => (eMem i).mp h)
      _ ≤ 2 := totalE
  have nv (i : Fin 21) (hi : i ∈ E) : i ≠ v := fun e => by
    have pos := (eMem i).mp hi
    rw [e,wv] at pos
    omega
  have pair (i : Fin 21) (ne : i ≠ v) (ni : i ∉ E) : (P i).card = 2 := by
    have h := mt (eMem i).mpr ni
    rw [hw i ne]
    omega
  rcases (show E.card = 0 ∨ E.card = 1 ∨ E.card = 2 by omega) with e | e | e
  · left
    intro i ne
    exact pair i ne (by simp [card_eq_zero.mp e])
  · right; left
    obtain ⟨x, eE⟩ := card_eq_one.mp e
    have xid : x ∈ E := by simp [eE]
    have xn := nv x xid
    have xp := (eMem x).mp xid
    rw [eE, sum_singleton] at totalE
    exact ⟨x, xn, by rw [hw x xn]; omega, fun i iv ix => pair i iv (by simp [eE,ix])⟩
  · right; right
    obtain ⟨x,y,ne,eE⟩ := card_eq_two.mp e
    have xE : x ∈ E := by simp [eE]
    have yE : y ∈ E := by simp [eE]
    have xn := nv x xE
    have yn := nv y yE
    have xp := (eMem x).mp xE
    have yp := (eMem y).mp yE
    rw [eE, sum_insert (by simpa using ne), sum_singleton] at totalE
    exact ⟨x,y,xn,yn,ne, by rw [hw x xn]; omega, by rw [hw y yn]; omega,
      fun i iv ix iy => pair i iv (by simp [eE,ix,iy])⟩

private theorem missing_base (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (cnt : (pairRows P).card = 20) :
    ∃ σ : Equiv.Perm (Fin 7),
      let V := fun i => (P i).map σ.toEmbedding
      (pairRows V).image V = pairUniverse \ missingOne := by
  obtain ⟨M, hM, cM, eM⟩ := missing_data G P dis hall (by omega)
  obtain ⟨m,rfl⟩ := card_eq_one.mp (show M.card = 1 by omega)
  have hm : m.card = 2 := (pairUniverse_mem _).mp (hM (mem_singleton_self _))
  obtain ⟨σ,e⟩ := normalize_one m hm
  exact ⟨σ, by simpa [e,missingOne] using remap_pairs P σ {m} eM⟩

private theorem missing_pair (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (cnt : (pairRows P).card = 19) :
    ∃ k : Fin 2, ∃ σ : Equiv.Perm (Fin 7),
      let V := fun i => (P i).map σ.toEmbedding
      (pairRows V).image V = pairUniverse \ missingTwo k := by
  obtain ⟨M, hM, cM, eM⟩ := missing_data G P dis hall (by omega)
  obtain ⟨m,n,ne,rfl⟩ := card_eq_two.mp (show M.card = 2 by omega)
  have hm : m.card = 2 := (pairUniverse_mem _).mp (hM (by simp))
  have hn : n.card = 2 := (pairUniverse_mem _).mp (hM (by simp))
  obtain ⟨k,σ,e⟩ := normalize_missing_two m n hm hn ne
  exact ⟨k,σ,by simpa only [e] using remap_pairs P σ {m,n} eM⟩

private theorem missing_triple (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (cnt : (pairRows P).card = 18) :
    ∃ k : Fin 5, ∃ σ : Equiv.Perm (Fin 7),
      let V := fun i => (P i).map σ.toEmbedding
      (pairRows V).image V = pairUniverse \ missingThree k := by
  obtain ⟨M, hM, cM, eM⟩ := missing_data G P dis hall (by omega)
  obtain ⟨m,n,r,mn,mr,nr,rfl⟩ := card_eq_three.mp (show M.card = 3 by omega)
  have hm : m.card = 2 := (pairUniverse_mem _).mp (hM (by simp))
  have hn : n.card = 2 := (pairUniverse_mem _).mp (hM (by simp))
  have hr : r.card = 2 := (pairUniverse_mem _).mp (hM (by simp))
  obtain ⟨k,σ,e⟩ := normalize_missing_three m n r hm hn hr mn mr nr
  exact ⟨k,σ,by simpa only [e] using remap_pairs P σ {m,n,r} eM⟩

set_option maxHeartbeats 2000000 in
/-- Exclude a Hall-feasible rooted profile on 21 vertices when all supports
contain at least two labels and one support contains every label. -/
theorem impossible (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (hmin : ∀ i, 2 ≤ (P i).card)
    (hcap : (∑ i, (P i).card) ≤ 49)
    (v : Fin 21) (hv : P v = univ)
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) : False := by
  classical
  have hsz : (P v).card = 7 := by simp [hv]
  rcases full_cases P v hv hmin hcap with rest | ⟨x,xv,xs,rest⟩ | ⟨x,y,xv,yv,xy,xs,ys,rest⟩
  · have pr : pairRows P = (univ : Finset (Fin 21)).erase v := by
      ext i
      by_cases h : i = v
      · simp [pairRows_mem, h, hsz]
      · simp [pairRows_mem, h, rest i h]
    obtain ⟨σ,hσ⟩ := missing_base G P dis hall (by simp [pr])
    let V := fun i => (P i).map σ.toEmbedding
    have v0 : V v = univ := by simp [V,hv]
    obtain ⟨qp,qi,qe⟩ := base_data
    have extra (i : Fin 21) (hi : i ∉ pairRows base) : i = 0 :=
      qe i (fun eq => hi ((pairRows_mem _ _).mpr eq))
    obtain ⟨g,hg⟩ := match_rows V base _ hσ qp qi (fun _ => v)
      (fun i hi => by rw [extra i hi]; exact v0)
      (fun i j hi hj _ => (extra i hi).trans (extra j hj).symm)
    exact relabel G P _ tri dis hall σ.toEmbedding g hg base_impossible
  · have pr : pairRows P = ((univ : Finset (Fin 21)).erase v).erase x := by
      ext i
      by_cases h : i = v
      · subst i; simp [pairRows_mem, hsz]
      · by_cases hx : i = x
        · subst i; rcases xs with xs | xs <;> simp [pairRows_mem, xs]
        · simp [pairRows_mem,h,hx,rest i h hx]
    obtain ⟨k,σ,hσ⟩ := missing_pair G P dis hall (by simp [pr, xv])
    let V := fun i => (P i).map σ.toEmbedding
    let T := V x
    have tSize : T.card = 3 ∨ T.card = 4 := by simpa [T,V] using xs
    have v0 : V v = univ := by simp [V,hv]
    let Q := two k T
    obtain ⟨qp,qi,qe⟩ := two_data k T (by rcases tSize with t | t <;> simp [t])
    have extra (i : Fin 21) (hi : i ∉ pairRows Q) : i = 0 ∨ i = 1 :=
      qe i (fun eq => hi ((pairRows_mem _ _).mpr eq))
    let g0 (i : Fin 21) := if i = 0 then v else x
    have agree (i : Fin 21) (hi : i ∉ pairRows Q) : V (g0 i) = Q i := by
      rcases extra i hi with rfl | rfl
      · change V (g0 0) = (univ : Finset (Fin 7))
        simpa [g0] using v0
      · rw [show g0 1 = x by simp [g0], show (1 : Fin 21) = (0 : Fin 20).succ by decide]
        exact rfl
    have inj (i j : Fin 21) (hi : i ∉ pairRows Q) (hj : j ∉ pairRows Q) (e : g0 i = g0 j) : i = j := by
      rcases extra i hi with rfl | rfl <;> rcases extra j hj with rfl | rfl <;> simp_all [g0,xv.symm]
    obtain ⟨g,hg⟩ := match_rows V Q _ hσ qp qi g0 agree inj
    exact relabel G P _ tri dis hall σ.toEmbedding g hg (two_impossible k T tSize)
  · have pr : pairRows P = (((univ : Finset (Fin 21)).erase v).erase x).erase y := by
      ext i
      by_cases h : i = v
      · subst i; simp [pairRows_mem, hsz]
      · by_cases hx : i = x
        · subst i; simp [pairRows_mem, xs]
        · by_cases hy : i = y
          · subst i; simp [pairRows_mem, ys]
          · simp [pairRows_mem,h,hx,hy,rest i h hx hy]
    obtain ⟨k,σ,hσ⟩ := missing_triple G P dis hall (by simp [pr, xv,yv,xy.symm])
    let V := fun i => (P i).map σ.toEmbedding
    let T := V x
    let U := V y
    have ht : T.card = 3 := by simp [T,V,xs]
    have hu : U.card = 3 := by simp [U,V,ys]
    have v0 : V v = univ := by simp [V,hv]
    let Q := three k T U
    obtain ⟨qp,qi,qe⟩ := three_data k T U (by simp [ht]) (by simp [hu])
    have extra (i : Fin 21) (hi : i ∉ pairRows Q) : i = 0 ∨ i = 1 ∨ i = 2 :=
      qe i (fun eq => hi ((pairRows_mem _ _).mpr eq))
    let g0 (i : Fin 21) := if i = 0 then v else if i = 1 then x else y
    have e0 : g0 0 = v := by simp [g0]
    have e1 : g0 1 = x := by simp [g0]
    have e2 : g0 2 = y := by simp [g0]
    have agree (i : Fin 21) (hi : i ∉ pairRows Q) : V (g0 i) = Q i := by
      rcases extra i hi with rfl | rfl | rfl
      · rw [e0]
        exact v0
      · rw [e1, show (1 : Fin 21) = (0 : Fin 20).succ by decide]
        exact rfl
      · rw [e2, show (2 : Fin 21) = ((0 : Fin 19).succ).succ by decide]
        exact rfl
    have inj (i j : Fin 21) (hi : i ∉ pairRows Q) (hj : j ∉ pairRows Q) (e : g0 i = g0 j) : i = j := by
      rcases extra i hi with rfl | rfl | rfl <;> rcases extra j hj with rfl | rfl | rfl
      all_goals simp_all [g0, xv, yv, xy]
    obtain ⟨g,hg⟩ := match_rows V Q _ hσ qp qi g0 agree inj
    exact relabel G P _ tri dis hall σ.toEmbedding g hg (three_impossible k T U ht hu)

end OMA.Ramsey38.RootedH2

namespace OMA.Ramsey38.RootedH2

open Finset SimpleGraph
open scoped BigOperators Classical

private def rootAdj (F : SimpleGraph (Fin 20)) (i j : Fin 21) : Prop :=
  Fin.cases (fun _ => False) (fun x => Fin.cases False (F.Adj x)) i j

private def withRoot (F : SimpleGraph (Fin 20)) : SimpleGraph (Fin 21) where
  Adj := rootAdj F
  symm := ⟨by
    intro i j h
    refine Fin.cases (motive := fun i => ∀ j, rootAdj F i j → rootAdj F j i)
      (fun _ h => h.elim) (fun _ => Fin.cases False.elim (fun _ e => e.symm)) i j h⟩
  loopless := ⟨by
    intro i
    cases i using Fin.cases with
    | zero => exact fun h => h
    | succ i => exact F.loopless.irrefl i⟩

private theorem withRoot_triangle (F : SimpleGraph (Fin 20)) (tri : F.CliqueFree 3) :
    (withRoot F).CliqueFree 3 := by
  intro I hI
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hI
  revert xy xz yz
  refine Fin.cases ?_ (fun x => ?_) x
  · exact fun e => e.elim
  · refine Fin.cases ?_ (fun y => ?_) y
    · exact fun e => e.elim
    · refine Fin.cases ?_ (fun z => ?_) z
      · exact fun _ e => e.elim
      · exact fun xy xz yz => tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)

private theorem sum_supports (A : Fin 20 → Finset (Fin 7))
    (capacity : ∀ y, (Finset.univ.filter (fun i => y ∈ A i)).card ≤ 6) :
    (∑ i, (A i).card) ≤ 42 := by
  classical
  let r := fun (i : Fin 20) (y : Fin 7) => y ∈ A i
  have top (i : Fin 20) : (Finset.univ.bipartiteAbove r i) = A i := by
    ext y
    simp [r, Finset.bipartiteAbove]
  have counts := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Fin 20))) (t := (Finset.univ : Finset (Fin 7))) r
  simp_rw [top] at counts
  rw [counts]
  calc
    _ ≤ ∑ _ : Fin 7, (6 : Nat) := Finset.sum_le_sum (fun y _ => capacity y)
    _ = 42 := by simp

/-- The rooted all-nonsingleton branch of the degree-seven Ramsey reduction. -/
theorem pairs (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (hmin : ∀ i, 2 ≤ (A i).card)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (capacity : ∀ y, (Finset.univ.filter (fun i => y ∈ A i)).card ≤ 6)
    (_degreeCap : ∀ i, F.degree i + (A i).card ≤ 7) :
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card := by
  classical
  let P : Fin 21 → Finset (Fin 7) := Fin.cases Finset.univ A
  have sizes : ∀ i, 2 ≤ (P i).card := Fin.cases (by simp [P]) hmin
  have total : (∑ i, (P i).card) ≤ 49 := by
    rw [Fin.sum_univ_succ]
    have p0 : (P 0).card = 7 := by simp [P]
    have ps (i : Fin 20) : P i.succ = A i := rfl
    have cap := sum_supports A capacity
    simp only [p0, ps]
    omega
  have dis : ∀ i j, (withRoot F).Adj i j → Disjoint (P i) (P j) :=
    Fin.cases (fun _ e => e.elim) (fun i => Fin.cases False.elim (apart i))
  by_contra noWitness
  exfalso
  apply impossible (withRoot F) P (withRoot_triangle F tri) sizes total 0 rfl dis
  intro I free
  let J := Finset.univ.filter (fun i : Fin 20 => i.succ ∈ I)
  have memJ (i : Fin 20) : i ∈ J ↔ i.succ ∈ I := by simp [J]
  have jFree : Fᶜ.IsClique J := by
    intro i hi j hj ne
    exact ⟨ne, (free ((memJ i).mp hi) ((memJ j).mp hj)
      (fun e => ne (Fin.succ_inj.mp e))).2⟩
  let s : Fin 20 ↪ Fin 21 := ⟨Fin.succ, fun _ _ e => Fin.succ_inj.mp e⟩
  have ms (i : Fin 20) : i.succ ∈ J.map s ↔ i.succ ∈ I := by
    change s i ∈ J.map s ↔ _
    rw [Finset.mem_map']
    exact memJ i
  have zeroNotMem : (0 : Fin 21) ∉ J.map s := by
    intro h
    obtain ⟨i, _, eq⟩ := mem_map.mp h
    exact Fin.succ_ne_zero i eq
  have unionEq : (J.map s).biUnion P = J.biUnion A := by
    ext q
    simp only [mem_biUnion, mem_map]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hq⟩
      exact ⟨i, hi, hq⟩
    · rintro ⟨i, hi, hq⟩
      exact ⟨s i, ⟨i, hi, rfl⟩, hq⟩
  by_cases hz : (0 : Fin 21) ∈ I
  · have eq : I = insert 0 (J.map s) := by
      ext i
      refine Fin.cases (by simp [hz]) (fun j => ?_) i
      simpa only [mem_insert, Fin.succ_ne_zero, false_or] using (ms j).symm
    have jSmall : J.card ≤ 6 := by
      by_contra! tooMany
      exact (noSeven.mono (show 7 ≤ J.card by omega)) J ⟨jFree, rfl⟩
    rw [eq, card_insert_of_notMem zeroNotMem, card_map, biUnion_insert]
    have p0 : P 0 = Finset.univ := rfl
    have full : (Finset.univ : Finset (Fin 7)) ∪ (J.map s).biUnion P = Finset.univ := by
      ext a
      simp
    rw [p0, full, Finset.card_univ, Fintype.card_fin]
    omega
  · have eq : I = J.map s := by
      ext i
      exact Fin.cases (iff_of_false hz zeroNotMem) (fun j => (ms j).symm) i
    rw [eq, card_map, unionEq]
    exact Nat.le_of_not_gt (fun h => noWitness ⟨J, jFree, by simpa [eq, card_map, unionEq] using h⟩)

end OMA.Ramsey38.RootedH2

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R4.H2 :=
  OMA.Ramsey38.RootedH2.pairs
