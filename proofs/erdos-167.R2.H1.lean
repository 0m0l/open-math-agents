import OMAReductions.R_erdos_167_R2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

namespace OMA.Erdos167Wke

open Finset

variable {V : Type} [DecidableEq V]

private def Ends (p : V × V) : Finset V := {p.1, p.2}

private def Certificate (G : SimpleGraph V) (S : Finset V)
    (M : Finset (V × V)) (Q : Finset V) : Prop :=
    (∀ p ∈ M, Ends p ⊆ S ∧ G.Adj p.1 p.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (Ends p) (Ends q)) ∧
    Q ⊆ S ∧ Q.card ≤ M.card ∧
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      x ∈ Q ∨ y ∈ Q ∨ (x,y) ∈ M ∨ (y,x) ∈ M


private def Good (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ (M : Finset (V × V)) (Q : Finset V), Certificate G S M Q

private theorem good_empty (G : SimpleGraph V) : Good G ∅ := by
  refine ⟨∅, ∅, ?_, ?_, by simp, by simp, ?_⟩ <;> simp

private theorem append_certificate {G : SimpleGraph V} {S T : Finset V} (hT : T ⊆ S)
    {M' : Finset (V × V)} {Q' : Finset V}
    (hM' : ∀ p ∈ M', Ends p ⊆ S \ T ∧ G.Adj p.1 p.2)
    (disj' : ∀ p ∈ M', ∀ q ∈ M', p ≠ q → Disjoint (Ends p) (Ends q))
    (hQ' : Q' ⊆ S \ T)
    (cov' : ∀ x ∈ S \ T, ∀ y ∈ S \ T, G.Adj x y →
      x ∈ Q' ∨ y ∈ Q' ∨ (x,y) ∈ M' ∨ (y,x) ∈ M')
    (M : Finset (V × V)) (Q : Finset V)
    (hM : ∀ p ∈ M, Ends p ⊆ S ∧ G.Adj p.1 p.2)
    (disj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (Ends p) (Ends q))
    (ends_disj : ∀ {p q : V × V}, p ∈ M → q ∈ M' → Disjoint (Ends p) (Ends q))
    (hQ : Q ⊆ T) (card : Q.card + Q'.card ≤ M.card + M'.card)
    (cov : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → x ∈ T ∨ y ∈ T →
      x ∈ Q ∨ y ∈ Q ∨ x ∈ Q' ∨ y ∈ Q' ∨ (x,y) ∈ M ∨ (y,x) ∈ M) : Good G S := by
  have md : Disjoint M M' := by
    refine Finset.disjoint_left.mpr fun p hp hp' => ?_
    have h := Finset.disjoint_left.mp (ends_disj hp hp')
    exact h (show p.1 ∈ Ends p by simp [Ends]) (by simp [Ends])
  refine ⟨M ∪ M', Q ∪ Q', ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hM p hp
    · exact ⟨(hM' p hp).1.trans sdiff_subset, (hM' p hp).2⟩
  · intro p hp q hq ne
    rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
    · exact disj p hp q hq ne
    · exact ends_disj hp hq
    · exact (ends_disj hq hp).symm
    · exact disj' p hp q hq ne
  · exact union_subset (hQ.trans hT) (hQ'.trans sdiff_subset)
  · rw [card_union_of_disjoint md]
    exact (card_union_le Q Q').trans card
  · intro x hx y hy hadj
    by_cases inside : x ∈ T ∨ y ∈ T
    · rcases cov x hx y hy hadj inside with h | h | h | h | h | h
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inr (Or.inl (mem_union_left _ h))
      · exact Or.inl (mem_union_right _ h)
      · exact Or.inr (Or.inl (mem_union_right _ h))
      · exact Or.inr (Or.inr (Or.inl (mem_union_left _ h)))
      · exact Or.inr (Or.inr (Or.inr (mem_union_left _ h)))
    · have inside := not_or.mp inside
      rcases cov' x (mem_sdiff.mpr ⟨hx, inside.1⟩) y (mem_sdiff.mpr ⟨hy, inside.2⟩)
          hadj with h | h | h | h
      · exact Or.inl (mem_union_right _ h)
      · exact Or.inr (Or.inl (mem_union_right _ h))
      · exact Or.inr (Or.inr (Or.inl (mem_union_right _ h)))
      · exact Or.inr (Or.inr (Or.inr (mem_union_right _ h)))


private theorem good_glue {G : SimpleGraph V} {S T : Finset V} (hT : T ⊆ S)
    (rest : Good G (S \ T))
    (M : Finset (V × V)) (Q : Finset V)
    (hM : ∀ p ∈ M, Ends p ⊆ T ∧ G.Adj p.1 p.2)
    (disj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (Ends p) (Ends q))
    (hQ : Q ⊆ T) (card : Q.card ≤ M.card)
    (cov : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → x ∈ T ∨ y ∈ T →
      x ∈ Q ∨ y ∈ Q ∨ (x,y) ∈ M ∨ (y,x) ∈ M) : Good G S := by
  obtain ⟨M', Q', hM', disj', hQ', card', cov'⟩ := rest
  have ends_disj {p q : V × V} (hp : p ∈ M) (hq : q ∈ M') :
      Disjoint (Ends p) (Ends q) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact (mem_sdiff.mp ((hM' q hq).1 hy)).2 ((hM p hp).1 hx)
  apply append_certificate hT hM' disj' hQ' cov' M Q
    (fun p hp => ⟨(hM p hp).1.trans hT, (hM p hp).2⟩) disj ends_disj hQ
    (Nat.add_le_add card card')
  intro x hx y hy adj touch
  rcases cov x hx y hy adj touch with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private def nbr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : Finset V :=
  S.filter (G.Adj x)


omit [DecidableEq V] in
private theorem nbr_spec (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    {x y : V} : y ∈ nbr G S x ↔ y ∈ S ∧ G.Adj x y :=
  mem_filter

omit [DecidableEq V] in
private theorem nbr_mono (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V}
    (h : T ⊆ S) (x : V) : nbr G T x ⊆ nbr G S x :=
  filter_subset_filter _ h

private theorem sdiff_lt_of_common {S T : Finset V} {x : V}
    (hx : x ∈ S) (ht : x ∈ T) : (S \ T).card < S.card := by
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h => (mem_sdiff.mp (h ▸ hx)).2 ht⟩

private theorem remove_covered {G : SimpleGraph V} {S T : Finset V}
    (hT : T ⊆ S) (rest : Good G (S \ T))
    (M : Finset (V × V)) (Q : Finset V)
    (hM : ∀ p ∈ M, Ends p ⊆ T ∧ G.Adj p.1 p.2)
    (disj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (Ends p) (Ends q))
    (hQ : Q ⊆ T) (card : Q.card ≤ M.card)
    (one : ∀ x ∈ T, ∀ y ∈ S, G.Adj x y →
      x ∈ Q ∨ y ∈ Q ∨ (x,y) ∈ M ∨ (y,x) ∈ M) : Good G S := by
  apply good_glue hT rest M Q hM disj hQ card
  intro x hx y hy ha entry
  rcases entry with inX | inY
  · exact one x inX y hy ha
  · rcases one y inY x hx ha.symm with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))

private theorem remove_isolated {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a : V} (ha : a ∈ S) (none : nbr G S a = ∅)
    (rest : Good G (S \ {a})) : Good G S := by
  refine remove_covered (singleton_subset_iff.mpr ha) rest ∅ ∅
    (by simp) (by simp) (by simp) (by simp) ?_
  intro x hx y hy hadj
  obtain rfl : x = a := mem_singleton.mp hx
  have hn := (nbr_spec G).mpr ⟨hy, hadj⟩
  simp [none] at hn

private theorem remove_leaf {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (only : nbr G S a = {b}) (rest : Good G (S \ {a,b})) : Good G S := by
  have hbn : b ∈ nbr G S a := by rw [only]; exact mem_singleton_self _
  have hab : G.Adj a b := ((nbr_spec G).mp hbn).2
  refine remove_covered (by simp [insert_subset_iff, ha, hb]) rest {(a,b)} {b}
    ?_ (by simp) (by simp) (by simp) ?_
  · intro p hp
    obtain rfl : p = (a,b) := mem_singleton.mp hp
    exact ⟨le_rfl, hab⟩
  · intro x hx y hy hadj
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · have h := (nbr_spec G).mpr ⟨hy, hadj⟩
      right
      left
      simpa [only] using h
    · exact Or.inl (mem_singleton_self _)

private theorem from_neighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (witness : Good G (G.neighborFinset v)) :
    ∃ (M : Finset (V × V)) (Q : Finset V),
      (∀ p ∈ M, G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint ({p.1,p.2} : Finset V) {q.1,q.2}) ∧
      (∀ x ∈ Q, G.Adj v x) ∧ Q.card ≤ M.card ∧
      ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y →
        x ∈ Q ∨ y ∈ Q ∨ (x,y) ∈ M ∨ (y,x) ∈ M := by
  classical
  obtain ⟨M, Q, hM, disj, hQ, card, cov⟩ := witness
  refine ⟨M,Q,?_,disj,?_,card,?_⟩
  · intro p hp
    obtain ⟨ends, hadj⟩ := hM p hp
    have fst := ends (show p.1 ∈ Ends p by simp [Ends])
    have snd := ends (show p.2 ∈ Ends p by simp [Ends])
    exact ⟨by simpa using fst, by simpa using snd, hadj⟩
  · intro x hx
    simpa using hQ hx
  · intro x y hx hy hadj
    exact cov x (by simpa using hx) y (by simpa using hy) hadj

private theorem nbr_link_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    (nbr G (G.neighborFinset v) w).card = (G.commonNeighbors v w).ncard := by
  have eq : ((nbr G (G.neighborFinset v) w : Finset V) : Set V) =
      G.commonNeighbors v w := by
    ext x
    simp [nbr_spec, SimpleGraph.mem_commonNeighbors]
  rw [← eq, Set.ncard_coe_finset]


private theorem adj_in_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a b c y : V} (only : nbr G S a = {b,c})
    (hy : y ∈ S) (adj : G.Adj a y) : y = b ∨ y = c := by
  have hn := (nbr_spec G).mpr ⟨hy, adj⟩
  simpa [only] using hn

private theorem edge_of_nbr_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a b c : V} (only : nbr G S a = {b,c}) :
    G.Adj a b ∧ G.Adj a c := by
  have hb : b ∈ nbr G S a := by rw [only]; exact mem_insert_self _ _
  have hc : c ∈ nbr G S a := by rw [only]; simp
  exact ⟨((nbr_spec G).mp hb).2, ((nbr_spec G).mp hc).2⟩

private theorem remove_triangle {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {u a b : V} (hu : u ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (an : nbr G S a = {u,b}) (bn : nbr G S b = {a,u})
    (rest : Good G (S \ {u,a,b})) : Good G S := by
  refine remove_covered (by simp [insert_subset_iff, hu, ha, hb]) rest {(a,b)} {u}
    ?_ (by simp) (by simp) (by simp) ?_
  · intro p hp
    obtain rfl : p = (a,b) := mem_singleton.mp hp
    exact ⟨by simp [Ends], (edge_of_nbr_pair an).2⟩
  · intro x hx y hy adj
    rcases (show x = u ∨ x = a ∨ x = b by simpa using hx) with rfl | rfl | rfl
    · simp
    · rcases adj_in_pair an hy adj with rfl | rfl <;> simp
    · rcases adj_in_pair bn hy adj with rfl | rfl <;> simp

private theorem pair_matching_disjoint {p q : V × V} (h : Disjoint (Ends p) (Ends q)) :
    ∀ x ∈ ({p,q} : Finset (V × V)), ∀ y ∈ ({p,q} : Finset (V × V)),
      x ≠ y → Disjoint (Ends x) (Ends y) := by
  intro x hx y hy ne
  have hx' : x = p ∨ x = q := by simpa using hx
  have hy' : y = p ∨ y = q := by simpa using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact (ne rfl).elim
  · exact h
  · exact h.symm
  · exact (ne rfl).elim

private theorem remove_four_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {u v a b : V} (hu : u ∈ S) (hv : v ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (h : Disjoint ({u,v} : Finset V) {a,b}) (edge : G.Adj u v)
    (an : nbr G S a = {u,b}) (bn : nbr G S b = {a,v})
    (rest : Good G (S \ {u,v,a,b})) : Good G S := by
  have hne : (u,v) ≠ (a,b) := fun eq => by
    have := Finset.disjoint_left.mp h (show u ∈ ({u,v} : Finset V) by simp)
    have ua : u = a := congrArg Prod.fst eq
    exact this (by simp [ua])
  refine remove_covered (by simp [insert_subset_iff, hu, hv, ha, hb]) rest
    {(u,v),(a,b)} {u,v} ?_ (pair_matching_disjoint h)
    (by simp [insert_subset_iff]) ?_ ?_
  · intro p hp
    rcases (show p = (u,v) ∨ p = (a,b) by simpa using hp) with rfl | rfl
    · exact ⟨by simp [Ends, insert_subset_iff], edge⟩
    · exact ⟨by simp [Ends, insert_subset_iff], (edge_of_nbr_pair an).2⟩
  · rw [Finset.card_pair hne]
    simpa using Finset.card_insert_le u ({v} : Finset V)
  · intro x hx y hy adj
    rcases (show x = u ∨ x = v ∨ x = a ∨ x = b by simpa using hx) with rfl | rfl | rfl | rfl
    · simp
    · simp
    · rcases adj_in_pair an hy adj with rfl | rfl <;> simp
    · rcases adj_in_pair bn hy adj with rfl | rfl <;> simp

private theorem remove_twins {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {u v a b : V} (hu : u ∈ S) (hv : v ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (huv : u ≠ v) (hu_b : u ≠ b) (ha_v : a ≠ v) (hab : a ≠ b)
    (an : nbr G S a = {u,v}) (bn : nbr G S b = {u,v})
    (rest : Good G (S \ {u,v,a,b})) : Good G S := by
  have hne : (u,a) ≠ (v,b) := fun eq => huv (congrArg Prod.fst eq)
  have disj : Disjoint (Ends (u,a)) (Ends (v,b)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    simp only [Ends, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with eq | eq
    · exact huv eq
    · exact hu_b eq
    · exact ha_v eq
    · exact hab eq
  refine remove_covered (by simp [insert_subset_iff, hu, hv, ha, hb]) rest
    {(u,a),(v,b)} {u,v} ?_ (pair_matching_disjoint disj) (by simp [insert_subset_iff]) ?_ ?_
  · intro p hp
    rcases (show p = (u,a) ∨ p = (v,b) by simpa using hp) with rfl | rfl
    · exact ⟨by simp [Ends, insert_subset_iff], (edge_of_nbr_pair an).1.symm⟩
    · exact ⟨by simp [Ends, insert_subset_iff], (edge_of_nbr_pair bn).2.symm⟩
  · simp [Finset.card_pair huv, Finset.card_pair hne]
  · intro x hx y hy adj
    rcases (show x = u ∨ x = v ∨ x = a ∨ x = b by simpa using hx) with rfl | rfl | rfl | rfl
    · simp
    · simp
    · rcases adj_in_pair an hy adj with rfl | rfl <;> simp
    · rcases adj_in_pair bn hy adj with rfl | rfl <;> simp

-- The witness lift for a two-vertex subdivision follows Appendix C.1 of
-- https://arxiv.org/abs/2611.11128. The deletion and template arguments below
-- apply to links with at most four vertices of degree at least three.
private def shortcut (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ x ≠ y ∧
    ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  symm := ⟨by
    intro x y he
    rcases he with he | ⟨neq, he | he⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨neq.symm, Or.inr ⟨he.2, he.1⟩⟩
    · exact Or.inr ⟨neq.symm, Or.inl ⟨he.2, he.1⟩⟩⟩
  loopless := ⟨by
    intro x ha
    rcases ha with ha | ha
    · exact G.loopless.irrefl x ha
    · exact ha.1 rfl⟩

private theorem restore_shortcut {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {u v a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hu : u ∈ S \ {a,b}) (hv : v ∈ S \ {a,b})
    (hn : u ≠ v) (not_adj : ¬ G.Adj u v)
    (an : nbr G S a = {u,b}) (bn : nbr G S b = {a,v})
    (rest : Good (shortcut G u v) (S \ {a,b})) : Good G S := by
  obtain ⟨M, Q, medge, disjoint, qsub, card, cover⟩ := rest
  have au := (edge_of_nbr_pair an).1
  have ab := (edge_of_nbr_pair an).2
  have bv := (edge_of_nbr_pair bn).2
  have hsu : u ∈ S := (mem_sdiff.mp hu).1
  have hsv : v ∈ S := (mem_sdiff.mp hv).1
  have av : a ≠ v := fun eq => (mem_sdiff.mp hv).2 (by simp [← eq])
  have ub : u ≠ b := fun eq => (mem_sdiff.mp hu).2 (by simp [eq])
  have scope : ({a,b} : Finset V) ⊆ S := by simp [insert_subset_iff, ha, hb]
  have via {x y : V} (adj : G.Adj x y) :
      (x,y) ≠ (u,v) ∧ (x,y) ≠ (v,u) := by
    constructor <;> intro eq
    · injection eq with hx hy
      exact not_adj (by simpa only [hx, hy] using adj)
    · injection eq with hx hy
      exact not_adj (by simpa only [hx, hy] using adj.symm)
  have matched_real {p : V × V} (hp : p ∈ M)
      (hp1 : p ≠ (u,v)) (hp2 : p ≠ (v,u)) : G.Adj p.1 p.2 := by
    rcases (medge p hp).2 with edge | ⟨_, same | same⟩
    · exact edge
    · exact (hp1 (Prod.ext same.1 same.2)).elim
    · exact (hp2 (Prod.ext same.1 same.2)).elim
  have cover_touch {x y : V} (hx : x ∈ S) (hy : y ∈ S) (adj : G.Adj x y)
      (touch : x ∈ ({a,b} : Finset V) ∨ y ∈ ({a,b} : Finset V)) :
      (x = a ∧ (y = u ∨ y = b)) ∨ (x = b ∧ (y = a ∨ y = v)) ∨
      (y = a ∧ (x = u ∨ x = b)) ∨ (y = b ∧ (x = a ∨ x = v)) := by
    simp only [mem_insert, mem_singleton] at touch
    rcases touch with (rfl | rfl) | (rfl | rfl)
    · exact Or.inl ⟨rfl, adj_in_pair an hy adj⟩
    · exact Or.inr (Or.inl ⟨rfl, adj_in_pair bn hy adj⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, adj_in_pair an hx adj.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, adj_in_pair bn hx adj.symm⟩))
  by_cases fake : (u,v) ∈ M ∨ (v,u) ∈ M
  · have one : ∃ p ∈ M, Ends p = {u,v} ∧ (p = (u,v) ∨ p = (v,u)) := by
      rcases fake with h | h
      · exact ⟨(u,v), h, rfl, Or.inl rfl⟩
      · exact ⟨(v,u), h, by simp [Ends, pair_comm], Or.inr rfl⟩
    obtain ⟨p, hp, pend, pair⟩ := one
    have old_disjoint {q : V × V} (hq : q ∈ M.erase p) :
        Disjoint (Ends q) ({u,v} : Finset V) := by
      rw [← pend]
      exact disjoint q (mem_of_mem_erase hq) p hp (ne_of_mem_erase hq)
    have no_u {q : V × V} (hq : q ∈ M.erase p) : u ∉ Ends q := by
      intro hu
      exact Finset.disjoint_left.mp (old_disjoint hq) hu (by simp)
    have no_v {q : V × V} (hq : q ∈ M.erase p) : v ∉ Ends q := by
      intro hv
      exact Finset.disjoint_left.mp (old_disjoint hq) hv (by simp)
    have rest_edges (q : V × V) (hq : q ∈ M.erase p) :
        Ends q ⊆ S \ {a,b} ∧ G.Adj q.1 q.2 :=
      ⟨(medge q (mem_of_mem_erase hq)).1, matched_real (mem_of_mem_erase hq)
        (fun eq => no_u hq (by simp [eq, Ends])) (fun eq => no_u hq (by simp [eq, Ends]))⟩
    have rest_cover (x : V) (hx : x ∈ S \ {a,b}) (y : V) (hy : y ∈ S \ {a,b})
        (adj : G.Adj x y) :
        x ∈ Q ∨ y ∈ Q ∨ (x,y) ∈ M.erase p ∨ (y,x) ∈ M.erase p := by
      have ne1 : (x,y) ≠ p := by
        rcases pair with rfl | rfl
        · exact (via adj).1
        · exact (via adj).2
      have ne2 : (y,x) ≠ p := by
        rcases pair with rfl | rfl
        · exact (via adj.symm).1
        · exact (via adj.symm).2
      rcases cover x hx y hy (Or.inl adj) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (mem_erase.mpr ⟨ne1, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (mem_erase.mpr ⟨ne2, h⟩)))
    have ud : Disjoint (Ends (u,a)) (Ends (b,v)) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      simp only [Ends, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with eq | eq
      · exact ub eq
      · exact hn eq
      · exact (G.ne_of_adj ab) eq
      · exact av eq
    apply append_certificate scope rest_edges
      (fun x hx y hy ne => disjoint x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) ne)
      qsub rest_cover {(u,a),(b,v)} {a} ?_ (pair_matching_disjoint ud) ?_ (by simp) ?_ ?_
    · intro q hq
      rcases (show q = (u,a) ∨ q = (b,v) by simpa using hq) with rfl | rfl
      · exact ⟨by simp [Ends, insert_subset_iff, hsu, ha], au.symm⟩
      · exact ⟨by simp [Ends, insert_subset_iff, hsv, hb], bv⟩
    · intro q q' hq hq'
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have outside := (mem_sdiff.mp ((rest_edges q' hq').1 hy)).2
      rcases (show q = (u,a) ∨ q = (b,v) by simpa using hq) with rfl | rfl <;>
        simp only [Ends, mem_insert, mem_singleton] at hx
      · rcases hx with rfl | rfl
        · exact no_u hq' hy
        · exact outside (by simp)
      · rcases hx with rfl | rfl
        · exact outside (by simp)
        · exact no_v hq' hy
    · have hne : (u,a) ≠ (b,v) := fun eq => ub (congrArg Prod.fst eq)
      rw [Finset.card_pair hne, Finset.card_singleton, Finset.card_erase_of_mem hp]
      omega
    · intro x hx y hy adj touch
      rcases cover_touch hx hy adj touch with ⟨rfl, eq | eq⟩ | ⟨rfl, eq | eq⟩ |
        ⟨rfl, eq | eq⟩ | ⟨rfl, eq | eq⟩ <;> subst_vars <;> simp
  · have old : (u,v) ∉ M ∧ (v,u) ∉ M := not_or.mp fake
    have hasQ : u ∈ Q ∨ v ∈ Q := by
      have hv := cover u hu v hv (Or.inr ⟨hn, Or.inl ⟨rfl,rfl⟩⟩)
      simp [old.1, old.2] at hv
      exact hv
    let c := if u ∈ Q then b else a
    have csmall : c ∈ ({a,b} : Finset V) := by dsimp [c]; split <;> simp
    apply append_certificate scope
      (fun p hp => ⟨(medge p hp).1,
        matched_real hp (by rintro rfl; exact old.1 hp) (by rintro rfl; exact old.2 hp)⟩)
      disjoint qsub (fun x hx y hy adj => cover x hx y hy (Or.inl adj)) {(a,b)} {c}
      ?_ (by simp) ?_ (singleton_subset_iff.mpr csmall) (by simpa using card) ?_
    · intro p hp
      obtain rfl : p = (a,b) := mem_singleton.mp hp
      exact ⟨by simp [Ends, insert_subset_iff, ha, hb], ab⟩
    · intro p q hp hq
      obtain rfl : p = (a,b) := mem_singleton.mp hp
      exact Finset.disjoint_left.mpr (fun x hx hy =>
        (mem_sdiff.mp ((medge q hq).1 hy)).2 hx)
    · intro x hx y hy adj touch
      by_cases uq : u ∈ Q
      · rcases cover_touch hx hy adj touch with ⟨rfl, eq | eq⟩ | ⟨rfl, eq | eq⟩ |
          ⟨rfl, eq | eq⟩ | ⟨rfl, eq | eq⟩ <;> subst_vars <;> simp [c, uq]
      · have vq := hasQ.resolve_left uq
        rcases cover_touch hx hy adj touch with ⟨rfl, eq | eq⟩ | ⟨rfl, eq | eq⟩ |
          ⟨rfl, eq | eq⟩ | ⟨rfl, eq | eq⟩ <;> subst_vars <;> simp [c, uq, vq]

private def branches (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.filter fun x => 3 ≤ (nbr G S x).card

omit [DecidableEq V] in
private theorem branches_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (inc : T ⊆ S) : branches G T ⊆ branches G S := by
  intro x hx
  obtain ⟨hx, hd⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨inc hx, hd.trans (card_le_card (nbr_mono G inc x))⟩

private instance {G : SimpleGraph V} [DecidableRel G.Adj] (u v : V) :
    DecidableRel (shortcut G u v).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∨ x ≠ y ∧
    ((x = u ∧ y = v) ∨ (x = v ∧ y = u))))

private theorem branches_shortcut {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {u v a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (uv : u ≠ v) (an : nbr G S a = {u,b}) (bn : nbr G S b = {a,v}) :
    branches (shortcut G u v) (S \ {a,b}) ⊆ branches G S := by
  intro x hx
  obtain ⟨hxs, hdeg⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨sdiff_subset hxs, hdeg.trans ?_⟩
  let f := fun y => if G.Adj x y then y else if x = u then a else b
  apply card_le_card_of_injOn f
  · intro y hy
    obtain ⟨hs, adj⟩ := (nbr_spec _).mp hy
    change f y ∈ nbr G S x
    by_cases h : G.Adj x y
    · simpa only [f, if_pos h] using (nbr_spec G).mpr ⟨sdiff_subset hs, h⟩
    · rcases adj with edge | ⟨_, eq | eq⟩
      · exact (h edge).elim
      · simpa only [f, if_neg h, if_pos eq.1] using
          (nbr_spec G).mpr ⟨ha, eq.1 ▸ (edge_of_nbr_pair an).1.symm⟩
      · have not_u : x ≠ u := fun h => uv (h.symm.trans eq.1)
        have edge : G.Adj x b := eq.1 ▸ (edge_of_nbr_pair bn).2.symm
        simpa only [f, if_neg h, if_neg not_u] using (nbr_spec G).mpr ⟨hb, edge⟩
  · intro y hy z hz eq
    have hy' := (nbr_spec _).mp (Finset.mem_coe.mp hy)
    have hz' := (nbr_spec _).mp (Finset.mem_coe.mp hz)
    by_cases hY : G.Adj x y <;> by_cases hZ : G.Adj x z
    · simpa only [f, if_pos hY, if_pos hZ] using eq
    · have eq : y = (if x = u then a else b) := by simpa only [f, if_pos hY, if_neg hZ] using eq
      exact False.elim ((mem_sdiff.mp hy'.1).2 (by rw [eq]; split <;> simp))
    · have eq : (if x = u then a else b) = z := by simpa only [f, if_neg hY, if_pos hZ] using eq
      exact False.elim ((mem_sdiff.mp hz'.1).2 (by rw [← eq]; split <;> simp))
    · rcases hy'.2 with edge | ⟨_, ye | ye⟩
      · exact (hY edge).elim
      · rcases hz'.2 with edge | ⟨_, ze | ze⟩
        · exact (hZ edge).elim
        · exact ye.2.trans ze.2.symm
        · exact (uv (ye.1.symm.trans ze.1)).elim
      · rcases hz'.2 with edge | ⟨_, ze | ze⟩
        · exact (hZ edge).elim
        · exact (uv (ze.1.symm.trans ye.1)).elim
        · exact ye.2.trans ze.2.symm

private theorem degree_two_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a b : V} (hb : b ∈ S) (adj : G.Adj a b)
    (degree : (nbr G S a).card = 2) :
    ∃ u ∈ S, u ≠ b ∧ u ≠ a ∧ nbr G S a = {u,b} := by
  obtain ⟨x, y, ne, eq⟩ := card_eq_two.mp degree
  have bxy : b = x ∨ b = y := by simpa [eq] using (nbr_spec G).mpr ⟨hb, adj⟩
  rcases bxy with rfl | rfl
  · have hy : y ∈ nbr G S a := by rw [eq]; simp
    obtain ⟨hs, h⟩ := (nbr_spec G).mp hy
    exact ⟨y, hs, ne.symm, (G.ne_of_adj h).symm, by rw [eq, pair_comm]⟩
  · have hx : x ∈ nbr G S a := by rw [eq]; simp
    obtain ⟨hs, h⟩ := (nbr_spec G).mp hx
    exact ⟨x, hs, ne, (G.ne_of_adj h).symm, eq⟩

private theorem core_of_obstruction {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (size : S.card = n) (bound : (branches G S).card ≤ 4)
    (small : ∀ (T : Finset V), T.card < n → ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (branches H T).card ≤ 4 → Good H T)
    (bad : ¬ Good G S) :
    (∀ x ∈ S, 2 ≤ (nbr G S x).card) ∧
    (∀ a ∈ S, ∀ b ∈ S, (nbr G S a).card = 2 → (nbr G S b).card = 2 → ¬G.Adj a b) ∧
    (∀ a ∈ S, ∀ b ∈ S, (nbr G S a).card = 2 → nbr G S a = nbr G S b → a = b) := by
  have inherit {T : Finset V} (sub : T ⊆ S) (lt : T.card < S.card) : Good G T :=
    small T (size ▸ lt) G ((card_le_card (branches_mono sub)).trans bound)
  have degree (a) (ha : a ∈ S) : 2 ≤ (nbr G S a).card := by
    by_contra h
    have cases : (nbr G S a).card = 0 ∨ (nbr G S a).card = 1 := by omega
    rcases cases with zero | one
    · exact bad (remove_isolated ha (card_eq_zero.mp zero)
        (inherit sdiff_subset (sdiff_lt_of_common ha (mem_singleton_self _))))
    · obtain ⟨b, eq⟩ := card_eq_one.mp one
      have nb : b ∈ nbr G S a := by rw [eq]; simp
      exact bad (remove_leaf ha ((nbr_spec G).mp nb).1 eq
        (inherit sdiff_subset (sdiff_lt_of_common ha (mem_insert_self _ _))))
  have independent (a) (ha : a ∈ S) (b) (hb : b ∈ S) (da : (nbr G S a).card = 2)
      (db : (nbr G S b).card = 2) : ¬G.Adj a b := by
    intro adj
    obtain ⟨u, hu, ub, ua, an⟩ := degree_two_pair hb adj da
    obtain ⟨v, hv, va, vb, bn⟩ := degree_two_pair ha adj.symm db
    rw [pair_comm] at bn
    by_cases uv : u = v
    · subst v
      exact bad (remove_triangle hu ha hb an bn
        (inherit sdiff_subset (sdiff_lt_of_common hu (mem_insert_self _ _))))
    · by_cases edge : G.Adj u v
      · have no : Disjoint ({u,v} : Finset V) {a,b} := by
          refine Finset.disjoint_left.mpr ?_
          intro x hx hy
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with eq | eq
          · exact ua eq
          · exact ub eq
          · exact va eq
          · exact vb eq
        exact bad (remove_four_cycle hu hv ha hb no edge an bn
          (inherit sdiff_subset (sdiff_lt_of_common hu (mem_insert_self _ _))))
      · have smaller : (S \ {a,b}).card < n := size ▸ sdiff_lt_of_common ha (mem_insert_self _ _)
        have rest := small (S \ {a,b}) smaller (shortcut G u v)
          ((card_le_card (branches_shortcut ha hb uv an bn)).trans bound)
        exact bad (restore_shortcut ha hb (mem_sdiff.mpr ⟨hu, by simp [ua, ub]⟩)
          (mem_sdiff.mpr ⟨hv, by simp [va, vb]⟩) uv edge an bn rest)
  refine ⟨degree, independent, ?_⟩
  intro a ha b hb da eq
  by_contra ab
  obtain ⟨u, v, uv, an⟩ := card_eq_two.mp da
  have bn : nbr G S b = {u,v} := eq.symm.trans an
  have un : u ∈ nbr G S a := by rw [an]; simp
  have vn : v ∈ nbr G S a := by rw [an]; simp
  have ub := (G.ne_of_adj (edge_of_nbr_pair bn).1).symm
  have av := G.ne_of_adj (edge_of_nbr_pair an).2
  exact bad (remove_twins ((nbr_spec G).mp un).1 ((nbr_spec G).mp vn).1 ha hb
    uv ub av ab an bn (inherit sdiff_subset
      (sdiff_lt_of_common ((nbr_spec G).mp un).1 (mem_insert_self _ _))))

private theorem pull_certificate {W : Type} [DecidableEq W] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset V}
    (f : V → W) (inj : Set.InjOn f (↑S : Set V))
    (map_edge : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj (f x) (f y))
    (unmap_edge : ∀ {i j : W}, H.Adj i j →
      ∃ x ∈ S, ∃ y ∈ S, f x = i ∧ f y = j ∧ G.Adj x y)
    (witness : Good H univ) : Good G S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨default, hdefault⟩
  · exact good_empty G
  let inv := fun y : W =>
    if h : ∃ x ∈ S, f x = y then h.choose else default
  have inv_spec {y : W} (h : ∃ x ∈ S, f x = y) : inv y ∈ S ∧ f (inv y) = y := by
    simpa only [inv, dif_pos h] using h.choose_spec
  have left_inv {x : V} (hx : x ∈ S) : inv (f x) = x := by
    obtain ⟨mem, eq⟩ := inv_spec ⟨x, hx, rfl⟩
    exact inj mem hx eq
  let invPair := fun q : W × W => (inv q.1, inv q.2)
  obtain ⟨M, Q, hM, disj, _, card, cov⟩ := witness
  have inv_edge {q : W × W} (hq : q ∈ M) :
      inv q.1 ∈ S ∧ inv q.2 ∈ S ∧
        f (inv q.1) = q.1 ∧ f (inv q.2) = q.2 ∧ G.Adj (inv q.1) (inv q.2) := by
    obtain ⟨x, hx, y, hy, fx, fy, edge⟩ := unmap_edge (hM q hq).2
    have fst : inv q.1 = x := by rw [← fx, left_inv hx]
    have snd : inv q.2 = y := by rw [← fy, left_inv hy]
    exact ⟨fst ▸ hx, snd ▸ hy, by rw [fst, fx], by rw [snd, fy], by rw [fst,snd]; exact edge⟩
  let Q' := S.filter fun x => f x ∈ Q
  refine ⟨M.image invPair, Q', ?_, ?_, filter_subset _ _, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨hq1, hq2, _, _, edge⟩ := inv_edge hq
    exact ⟨by simp [Ends, insert_subset_iff, invPair, hq1, hq2], edge⟩
  · intro p hp p' hp' ne
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hp'
    have hne : q ≠ q' := fun eq => ne (congrArg invPair eq)
    obtain ⟨_, _, hq1, hq2, _⟩ := inv_edge hq
    obtain ⟨_, _, hq'1, hq'2, _⟩ := inv_edge hq'
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have h1 : f x ∈ Ends q := by
      simp only [Ends, invPair, mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl hq1
      · exact Or.inr hq2
    have h2 : f x ∈ Ends q' := by
      simp only [Ends, invPair, mem_insert, mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl
      · exact Or.inl hq'1
      · exact Or.inr hq'2
    exact Finset.disjoint_left.mp (disj q hq q' hq' hne) h1 h2
  · have inj_pair : Set.InjOn invPair (↑M : Set (W × W)) := by
      intro q hq q' hq' eq
      obtain ⟨_, _, hq1, hq2, _⟩ := inv_edge hq
      obtain ⟨_, _, hq'1, hq'2, _⟩ := inv_edge hq'
      apply Prod.ext
      · rw [← hq1, ← hq'1]
        exact congrArg f (congrArg Prod.fst eq)
      · rw [← hq2, ← hq'2]
        exact congrArg f (congrArg Prod.snd eq)
    have qcard : Q'.card ≤ Q.card := by
      apply card_le_card_of_injOn f
      · intro x hx
        exact (mem_filter.mp hx).2
      · exact inj.mono (by intro x hx; exact (mem_filter.mp hx).1)
    rw [card_image_of_injOn inj_pair]
    exact qcard.trans card
  · intro x hx y hy edge
    rcases cov _ (mem_univ _) _ (mem_univ _) (map_edge x hx y hy edge) with h | h | h | h
    · exact Or.inl (mem_filter.mpr ⟨hx, h⟩)
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hy, h⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_image.mpr
        ⟨(f x, f y), h, by simp [invPair, left_inv hx, left_inv hy]⟩)))
    · exact Or.inr (Or.inr (Or.inr (mem_image.mpr
        ⟨(f y, f x), h, by simp [invPair, left_inv hx, left_inv hy]⟩)))

private def mappedGraph {W : Type} (G : SimpleGraph V) (S : Finset V) (f : V → W)
    (inj : Set.InjOn f (↑S : Set V)) : SimpleGraph W where
  Adj i j := ∃ x ∈ S, ∃ y ∈ S, f x = i ∧ f y = j ∧ G.Adj x y
  symm := ⟨by
    rintro i j ⟨x,hx,y,hy,fx,fy,edge⟩
    exact ⟨y,hy,x,hx,fy,fx,edge.symm⟩⟩
  loopless := ⟨by
    rintro i ⟨x,hx,y,hy,fx,fy,edge⟩
    exact (G.ne_of_adj edge) (inj hx hy (fx.trans fy.symm))⟩

private theorem pull_mapped {W : Type} [DecidableEq W] [Fintype W]
    {G : SimpleGraph V} {S : Finset V} (f : V → W) (inj : Set.InjOn f (↑S : Set V))
    (witness : Good (mappedGraph G S f inj) univ) : Good G S :=
  pull_certificate (H := mappedGraph G S f inj) f inj (fun x hx y hy adj => ⟨x,hx,y,hy,rfl,rfl,adj⟩) (fun h => h) witness

-- Each pair of the four distinguished vertices has four permitted configurations.
-- The third vertex is reserved for the optional two-edge path.
private def branchPairs : Array (Fin 10 × Fin 10) :=
  #[(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

private def templateEdge (i : ℕ) : Fin 10 × Fin 10 :=
  let (u,v) := branchPairs[i / 3]!
  let a : Fin 10 := Fin.ofNat 10 (4 + (i / 3))
  match i % 3 with
  | 0 => (u,v)
  | 1 => (u,a)
  | _ => (a,v)

private def templateMask (digit : ℕ) : ℕ :=
  match digit with
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | _ => 7

private def templateList (id : ℕ) : List (Fin 10 × Fin 10) :=
  ((List.range 18).filter fun i =>
    (templateMask (id / 4 ^ (i / 3) % 4)).testBit (i % 3)).map templateEdge

private def templateEdges (id : ℕ) : Finset (Fin 10 × Fin 10) := (templateList id).toFinset

private def templateGraph (id : ℕ) : SimpleGraph (Fin 10) where
  Adj x y := x ≠ y ∧ ((x,y) ∈ templateEdges id ∨ (y,x) ∈ templateEdges id)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def packetCover (p : ℕ) : Finset (Fin 10) :=
  ((List.finRange 10).filter fun v => p.testBit v.val).toFinset

private def packetList (p : ℕ) : List (Fin 10 × Fin 10) :=
  ((List.range 18).filter fun i => p.testBit (10 + i)).map templateEdge

private def packetMatching (p : ℕ) : Finset (Fin 10 × Fin 10) := (packetList p).toFinset

private def validPacket (id p : ℕ) : Prop :=
  let M := packetMatching p
  let Q := packetCover p
  (∀ e ∈ M, e.1 ≠ e.2 ∧ e ∈ templateEdges id) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (Ends e) (Ends f)) ∧
  Q.card ≤ M.card ∧
  ∀ e ∈ templateEdges id, e.1 ∈ Q ∨ e.2 ∈ Q ∨ e ∈ M

private def packetCheck (id p : ℕ) : Bool :=
  let M := packetList p
  let E := templateList id
  let Q := packetCover p
  (M.all fun e => decide (e.1 ≠ e.2) && E.contains e) &&
  (M.all fun e => M.all fun f => e == f ||
    @decide (Disjoint (Ends e) (Ends f)) (Finset.decidableDisjoint _ _)) &&
  decide (Q.card ≤ (packetMatching p).card) &&
  (E.all fun e => p.testBit e.1.val || p.testBit e.2.val || M.contains e)

private theorem cover_membership {p : ℕ} {a : Fin 10} :
    a ∈ packetCover p ↔ p.testBit a.val = true := by
  simp [packetCover]

private theorem valid_of_checks {id p : ℕ} (h : packetCheck id p = true) :
    validPacket id p := by
  simp only [packetCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨on, disj⟩, card⟩, cov⟩ := h
  refine ⟨?_, ?_, card, ?_⟩
  · intro e he
    simpa [templateEdges] using on e (List.mem_toFinset.mp he)
  · intro e he f hf ne
    exact (disj e (List.mem_toFinset.mp he) f (List.mem_toFinset.mp hf)).resolve_left ne
  · intro e he
    simpa only [cover_membership, packetMatching, List.mem_toFinset, or_assoc] using
      cov e (List.mem_toFinset.mp he)

private theorem good_template_of_packet {id p : ℕ} (h : validPacket id p) :
    Good (templateGraph id) univ := by
  change _ ∧ _ ∧ _ ∧ _ at h
  obtain ⟨on, disj, card, cov⟩ := h
  refine ⟨packetMatching p, packetCover p, ?_, disj, subset_univ _, card, ?_⟩
  · intro e he
    have h := on e he
    exact ⟨subset_univ _, h.1, Or.inl h.2⟩
  · intro x _ y _ hadj
    rcases hadj.2 with he | he
    · rcases cov (x,y) he with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases cov (y,x) he with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))



-- Each certificate packs a ten-bit vertex cover and an eighteen-bit edge matching.
-- The checker verifies every proposed certificate against its configuration.
private def CheckedPackets (start : Nat) :=
  { packets : Array Nat //
    (List.range 64).all (fun i => packetCheck (start + i) packets[i]!) = true }


private def packets0 : CheckedPackets 0 := ⟨#[
  0, 1536, 4112, 1040, 8704, 1028, 12816, 12801,
  32800, 34336, 37377, 37377, 8224, 34305, 37377, 37377,
  66048, 1032, 70160, 70145, 8200, 1025, 12801, 12801,
  98848, 34305, 103169, 103169, 98817, 34305, 103169, 103169,
  262208, 263744, 266753, 266753, 270912, 263681, 275201, 275201,
  295425, 296705, 299777, 299777, 295425, 296705, 299777, 299777,
  65600, 263681, 266753, 266753, 270849, 263681, 275201, 275201,
  295425, 296705, 299777, 299777, 295425, 296705, 299777, 299777], by decide +kernel⟩
private def packets1 : CheckedPackets 64 := ⟨#[
  524800, 1028, 526864, 526850, 524292, 1028, 12308, 12306,
  541216, 33828, 526384, 34850, 541188, 33828, 540692, 36869,
  590592, 590338, 590352, 589842, 590340, 590337, 589844, 589841,
  590368, 98338, 102917, 102917, 98340, 589857, 102917, 102917,
  787008, 786945, 789072, 789058, 786945, 786945, 789009, 789009,
  803424, 803361, 299525, 299525, 803396, 803361, 299525, 299525,
  590400, 786945, 789009, 789009, 786945, 786945, 789009, 789009,
  803361, 803361, 299525, 299525, 803361, 803361, 299525, 299525], by decide +kernel⟩
private def packets2 : CheckedPackets 128 := ⟨#[
  2097280, 2098816, 2099714, 2099714, 1057408, 2098308, 12432, 2101377,
  1065476, 33952, 1083568, 1083554, 1065476, 1081473, 2117793, 2117793,
  2163328, 2163202, 2167440, 2167425, 1114628, 2098305, 2167425, 2167425,
  1147552, 1147521, 103041, 103041, 1147521, 1147521, 103041, 103041,
  2359488, 2361024, 2364033, 2364033, 1319616, 2360961, 2364033, 2364033,
  1344129, 1344129, 2380449, 2380449, 1344129, 1344129, 2380449, 2380449,
  2162880, 2360961, 2364033, 2364033, 1319553, 2360961, 2364033, 2364033,
  1344129, 1344129, 2380449, 2380449, 1344129, 1344129, 2380449, 2380449], by decide +kernel⟩
private def packets3 : CheckedPackets 192 := ⟨#[
  524416, 2098690, 2099714, 2099714, 1057284, 2098308, 1056788, 2099206,
  1065476, 2098210, 1083554, 1083554, 1065476, 2113542, 2117780, 2117765,
  590464, 2163202, 2167314, 2167314, 1114628, 589953, 2167299, 2167299,
  1147428, 1147397, 102533, 102533, 1147428, 1147397, 102533, 102533,
  786624, 2360898, 2361922, 2361922, 1319492, 1319429, 2363907, 2363907,
  1327684, 1344005, 2380421, 2380421, 1327684, 1344005, 2380421, 2380421,
  590016, 2360835, 2363907, 2363907, 1319429, 1319429, 2363907, 2363907,
  1344005, 1344005, 2380421, 2380421, 1344005, 1344005, 2380421, 2380421], by decide +kernel⟩
private def packets4 : CheckedPackets 256 := ⟨#[
  4194816, 1032, 4196880, 4196866, 4203264, 4203010, 4203024, 4202514,
  4227616, 4227585, 4229680, 4229666, 4203040, 4227585, 4229649, 4229649,
  4194312, 1032, 69656, 69650, 4203016, 4203009, 4202520, 4202513,
  4227585, 4227585, 4229649, 4229649, 4227585, 4227585, 4229649, 4229649,
  4325952, 263240, 4196432, 264258, 4203072, 270402, 274953, 274953,
  4358752, 4358721, 299529, 299529, 4358721, 4358721, 299529, 299529,
  4325896, 263240, 4325400, 266249, 270408, 4202561, 274953, 274953,
  4358721, 4358721, 299529, 299529, 4358721, 4358721, 299529, 299529], by decide +kernel⟩
private def packets5 : CheckedPackets 320 := ⟨#[
  524296, 524290, 526850, 526850, 4203012, 4203010, 4202516, 4202514,
  4211204, 4227106, 4229666, 4229666, 4211204, 4202530, 4229635, 4229635,
  590344, 590338, 589848, 589842, 4202508, 4202506, 4202499, 4202499,
  589864, 98338, 102915, 102915, 540684, 4227077, 102915, 102915,
  655880, 786498, 789058, 789058, 4202564, 270402, 274947, 274947,
  802920, 296451, 299523, 299523, 4358244, 296451, 299523, 299523,
  655880, 589890, 788995, 788995, 655372, 786441, 274947, 274947,
  802920, 296451, 299523, 299523, 802892, 296451, 299523, 299523], by decide +kernel⟩
private def packets6 : CheckedPackets 384 := ⟨#[
  6292096, 6291970, 6294274, 6294274, 4203136, 4202626, 6294022, 6294022,
  6308512, 6308386, 6294050, 6294050, 6308484, 6308358, 6307988, 4229265,
  2163202, 2163202, 2167314, 2167314, 4202632, 6291585, 2167299, 2167299,
  1147048, 1147042, 4229265, 4229265, 6308001, 6308001, 4229265, 4229265,
  6423232, 2360898, 2361922, 2361922, 1319112, 2360835, 2363907, 2363907,
  6308064, 4358337, 1346179, 1346179, 6308036, 4358337, 1346179, 1346179,
  6423176, 6423050, 2363907, 2363907, 1319112, 2360835, 2363907, 2363907,
  4358337, 4358337, 1346179, 1346179, 4358337, 4358337, 1346179, 1346179], by decide +kernel⟩
private def packets7 : CheckedPackets 448 := ⟨#[
  6291970, 6291970, 6294274, 6294274, 6291588, 4202626, 6294022, 6294022,
  6308484, 6308386, 6294050, 6294050, 6308484, 6308358, 6307988, 4229251,
  2163202, 2163202, 2167314, 2167314, 1056780, 2162694, 2167299, 2167299,
  1147042, 1147042, 102531, 102531, 6307980, 6307973, 102531, 102531,
  6423106, 2360898, 2361922, 2361922, 6422724, 2360835, 2363907, 2363907,
  6308036, 1343619, 1346179, 1346179, 6308036, 1343619, 1346179, 1346179,
  6423050, 6423050, 2363907, 2363907, 6422668, 2360835, 2363907, 2363907,
  1343619, 1343619, 1346179, 1346179, 1343619, 1343619, 1346179, 1346179], by decide +kernel⟩
private def packets8 : CheckedPackets 512 := ⟨#[
  16777472, 16779008, 16779778, 16779778, 16786176, 16785922, 16790288, 16790273,
  16810272, 16811808, 16814849, 16814849, 16785696, 16811777, 16814849, 16814849,
  8454912, 16778504, 69904, 16781569, 8397320, 16778497, 16790273, 16790273,
  8487712, 16811777, 16814849, 16814849, 8487681, 16811777, 16814849, 16814849,
  8520200, 263488, 8653136, 8653122, 8659776, 8659713, 275201, 275201,
  8684289, 8684289, 16945985, 16945985, 8684289, 8684289, 16945985, 16945985,
  8520200, 8651009, 16912705, 16912705, 8659713, 8659713, 275201, 275201,
  8684289, 8684289, 16945985, 16945985, 8684289, 8684289, 16945985, 16945985], by decide +kernel⟩
private def packets9 : CheckedPackets 576 := ⟨#[
  17302272, 17302018, 17304336, 17304322, 16785922, 16785922, 16790034, 16790034,
  17318688, 16811554, 16812578, 16812578, 17318660, 17318406, 16814595, 16814595,
  590592, 590082, 17304074, 17304074, 590084, 17301761, 16790019, 16790019,
  17318184, 16811523, 16814595, 16814595, 8487204, 16811523, 16814595, 16814595,
  17433408, 17433154, 17304130, 17304130, 8659268, 8659266, 788753, 788753,
  803168, 803105, 8686339, 8686339, 803140, 803105, 8686339, 8686339,
  17433352, 17433098, 17432856, 788753, 17432897, 17432897, 788753, 788753,
  17432872, 803105, 8686339, 8686339, 803105, 803105, 8686339, 8686339], by decide +kernel⟩
private def packets10 : CheckedPackets 640 := ⟨#[
  18874882, 18876288, 18877186, 18877186, 17834880, 17834626, 18876934, 18876934,
  17842948, 18875938, 17861282, 17861282, 17842948, 18891270, 17861251, 17861251,
  10552192, 10552066, 18876938, 18876938, 17834376, 18875907, 18878979, 18878979,
  1147296, 17858945, 17861251, 17861251, 17858945, 17858945, 17861251, 17861251,
  10617480, 18875970, 10750786, 10750786, 1319360, 10748289, 10750723, 10750723,
  10764768, 17990081, 16945601, 16945601, 10764740, 17990081, 16945601, 16945601,
  10617480, 19005962, 10750723, 10750723, 10748289, 10748289, 10750723, 10750723,
  17990081, 17990081, 16945601, 16945601, 17990081, 17990081, 16945601, 16945601], by decide +kernel⟩
private def packets11 : CheckedPackets 704 := ⟨#[
  18874882, 18876162, 18877186, 18877186, 17834756, 17834626, 18876934, 18876934,
  17842948, 18875938, 17861282, 17861282, 17842948, 18891270, 17861251, 17861251,
  10552066, 10552066, 18876938, 18876938, 10551684, 18875907, 18878979, 18878979,
  1147172, 10551586, 17861251, 17861251, 1147172, 17858821, 17861251, 17861251,
  19006018, 18875970, 10750786, 10750786, 1319236, 1319173, 10750723, 10750723,
  10764740, 10764677, 2380165, 2380165, 10764740, 10764677, 2380165, 2380165,
  19005962, 19005962, 10750723, 10750723, 17957132, 1319173, 10750723, 10750723,
  10764677, 10764677, 2380165, 2380165, 10764677, 10764677, 2380165, 2380165], by decide +kernel⟩
private def packets12 : CheckedPackets 768 := ⟨#[
  4194560, 16778754, 16779778, 16779778, 4203264, 16785922, 16790034, 16790034,
  4227360, 16811554, 16812578, 16812578, 4202784, 16811523, 16814595, 16814595,
  8454664, 16778504, 8454168, 16779274, 8397320, 4202753, 16790019, 16790019,
  8487464, 8487433, 16814595, 16814595, 8487433, 8487433, 16814595, 16814595,
  8520200, 16778306, 8653122, 8653122, 8659528, 8659465, 274697, 274697,
  8553000, 8684041, 16945929, 16945929, 8684041, 8684041, 16945929, 16945929,
  8520200, 16908298, 16912664, 16912649, 8659528, 8659465, 274697, 274697,
  8553000, 8684041, 16945929, 16945929, 8684041, 8684041, 16945929, 16945929], by decide +kernel⟩
private def packets13 : CheckedPackets 832 := ⟨#[
  17302018, 17302018, 17304322, 17304322, 16785922, 16785922, 16790034, 16790034,
  17318434, 16811554, 16812578, 16812578, 17318406, 17318406, 16814595, 16814595,
  17301768, 590082, 17304074, 17304074, 8396812, 16785418, 16790019, 16790019,
  17318184, 16811523, 16814595, 16814595, 17318156, 16811523, 16814595, 16814595,
  17433352, 17433154, 17304130, 17304130, 8659266, 8659266, 274691, 274691,
  17432872, 8683779, 8686339, 8686339, 8683779, 8683779, 8686339, 8686339,
  17433352, 17433098, 17432856, 788739, 17432844, 17432841, 274691, 274691,
  17432872, 8683779, 8686339, 8686339, 8683779, 8683779, 8686339, 8686339], by decide +kernel⟩
private def packets14 : CheckedPackets 896 := ⟨#[
  18874882, 18876162, 18877186, 18877186, 17834626, 17834626, 18876934, 18876934,
  18891298, 18875938, 17861282, 17861282, 18891270, 18891270, 17861251, 17861251,
  10552066, 10552066, 18876938, 18876938, 17834376, 18875907, 18878979, 18878979,
  10551586, 10551586, 17861251, 17861251, 17842444, 8487049, 17861251, 17861251,
  10617480, 18875970, 10750786, 10750786, 17957132, 10748163, 10750723, 10750723,
  17990056, 17990025, 16945545, 16945545, 17990025, 17990025, 16945545, 16945545,
  10617480, 19005962, 10750723, 10750723, 17957132, 10748163, 10750723, 10750723,
  17990056, 17990025, 16945545, 16945545, 17990025, 17990025, 16945545, 16945545], by decide +kernel⟩
private def packets15 : CheckedPackets 960 := ⟨#[
  18874882, 18876162, 18877186, 18877186, 17834626, 17834626, 18876934, 18876934,
  18891298, 18875938, 17861282, 17861282, 18891270, 18891270, 17861251, 17861251,
  10552066, 10552066, 18876938, 18876938, 17834252, 18875907, 18878979, 18878979,
  10551586, 10551586, 17861251, 17861251, 17842444, 17858691, 17861251, 17861251,
  19006018, 18875970, 10750786, 10750786, 17957132, 10748163, 10750723, 10750723,
  10764642, 10764642, 1345923, 1345923, 10764614, 10764614, 1345923, 1345923,
  19005962, 19005962, 10750723, 10750723, 17957132, 10748163, 10750723, 10750723,
  17989932, 10764579, 1345923, 1345923, 17989932, 10764579, 1345923, 1345923], by decide +kernel⟩
private def packets16 : CheckedPackets 1024 := ⟨#[
  33554944, 33556224, 33559056, 33555984, 8200, 33555972, 33559041, 33559041,
  33571360, 33556000, 33575472, 33575457, 33571332, 33555492, 33575457, 33575457,
  33554440, 33555976, 33559041, 33559041, 8200, 33555969, 33559041, 33559041,
  98344, 33555496, 33575457, 33575457, 98340, 33555489, 33575457, 33575457,
  33686080, 33556032, 33690192, 33690177, 270408, 263236, 33690177, 33690177,
  33570912, 296457, 299529, 299529, 278596, 296457, 299529, 299529,
  33686024, 263240, 33690177, 33690177, 270408, 33555521, 33690177, 33690177,
  33685544, 296457, 299529, 299529, 294921, 296457, 299529, 299529], by decide +kernel⟩
private def packets17 : CheckedPackets 1088 := ⟨#[
  524296, 33555972, 33556994, 33556994, 33554436, 33555972, 33558548, 33555476,
  33571332, 33555492, 33575444, 33575429, 33571332, 33555492, 33575444, 33575429,
  590344, 33555468, 589848, 33556490, 590340, 33555468, 589844, 33558533,
  589864, 33555461, 102917, 102917, 98340, 33555461, 102917, 102917,
  655880, 263236, 788568, 33689682, 786500, 263236, 274949, 274949,
  803396, 296453, 299525, 299525, 803396, 296453, 299525, 299525,
  655880, 33685514, 788568, 788554, 589892, 786441, 274949, 274949,
  803333, 296453, 299525, 299525, 803333, 296453, 299525, 299525], by decide +kernel⟩
private def packets18 : CheckedPackets 1152 := ⟨#[
  34603648, 33556096, 34605712, 34605698, 34603524, 33555588, 34605588, 34605574,
  34620164, 34619910, 34619924, 34605218, 34620164, 34619910, 34619924, 33575073,
  1114628, 33555592, 2166936, 34605201, 1114628, 34603137, 2166932, 34605201,
  1147428, 1147397, 33575073, 33575073, 1147428, 1147397, 33575073, 33575073,
  34734784, 2360520, 34605264, 34605250, 1319492, 1319429, 33689793, 33689793,
  1327684, 1344005, 2380421, 2380421, 1327684, 1344005, 2380421, 2380421,
  34734728, 2360520, 33689793, 33689793, 34734604, 1319429, 33689793, 33689793,
  1344005, 1344005, 2380421, 2380421, 1344005, 1344005, 2380421, 2380421], by decide +kernel⟩
private def packets19 : CheckedPackets 1216 := ⟨#[
  34603524, 33555588, 34605698, 34605698, 34603524, 33555588, 34605588, 34605574,
  34620164, 34619910, 34619924, 34605218, 34620164, 34619910, 34619924, 33575045,
  1114628, 2098186, 2166932, 34605194, 1114628, 2162694, 2166932, 2166917,
  1147428, 1147397, 102533, 102533, 1147428, 1147397, 102533, 102533,
  34734660, 2360516, 34605250, 34605250, 1319492, 1319429, 2363525, 2363525,
  1327684, 1344005, 2380421, 2380421, 1327684, 1344005, 2380421, 2380421,
  34734604, 34734218, 2363525, 2363525, 34734604, 1319429, 2363525, 2363525,
  1344005, 1344005, 2380421, 2380421, 1344005, 1344005, 2380421, 2380421], by decide +kernel⟩
private def packets20 : CheckedPackets 1280 := ⟨#[
  33554440, 33555976, 33556994, 33556994, 4203016, 33555468, 4202520, 33558537,
  4211204, 33555496, 4229176, 33574962, 4211204, 4227081, 4229172, 33574953,
  33554440, 33555976, 33558552, 33555480, 4203016, 33555468, 4202520, 33558537,
  4227112, 33555496, 102921, 102921, 4202536, 4227081, 102921, 102921,
  33686024, 263240, 33690136, 33690121, 270408, 263177, 274953, 274953,
  4358696, 296457, 299529, 299529, 4358665, 296457, 299529, 299529,
  33686024, 263240, 33690136, 33690121, 270408, 263177, 274953, 274953,
  4358696, 296457, 299529, 299529, 4358665, 296457, 299529, 299529], by decide +kernel⟩
private def packets21 : CheckedPackets 1344 := ⟨#[
  524296, 33555970, 33556994, 33556994, 4203012, 33555468, 4202516, 33556486,
  4211204, 33555490, 4229172, 33574962, 4211204, 33570822, 4229172, 4229158,
  590344, 33555468, 589848, 33556490, 4202508, 33555468, 33558531, 33558531,
  589864, 4227077, 4229162, 4229162, 33570828, 4227077, 33574947, 33574947,
  655880, 33555522, 788568, 33689682, 4202564, 786441, 788550, 788550,
  802920, 802886, 299021, 299021, 4358244, 802886, 299021, 299021,
  655880, 33685514, 788568, 788554, 33685516, 786441, 33689667, 33689667,
  802920, 4358213, 299021, 299021, 802892, 4358213, 299021, 299021], by decide +kernel⟩
private def packets22 : CheckedPackets 1408 := ⟨#[
  6291592, 33555592, 34605698, 34605698, 4202632, 6291462, 6294022, 6294022,
  6308484, 6308358, 34605218, 34605218, 6308484, 6308358, 6307988, 4229158,
  6291592, 33555592, 6294026, 6294026, 4202632, 2162694, 2166921, 2166921,
  34619916, 1147017, 102537, 102537, 34619916, 1147017, 102537, 102537,
  6423176, 6423050, 34605250, 34605250, 34734604, 2360457, 2363529, 2363529,
  6308036, 1343625, 1346055, 1346055, 6308036, 1343625, 1346055, 1346055,
  6423176, 6423050, 6422680, 2363529, 34734604, 2360457, 2363529, 2363529,
  4358312, 1343625, 1346055, 1346055, 1343625, 1343625, 1346055, 1346055], by decide +kernel⟩
private def packets23 : CheckedPackets 1472 := ⟨#[
  6291588, 34603138, 34605698, 34605698, 6291588, 6291462, 6294022, 6294022,
  6308484, 6308358, 34605218, 34605218, 6308484, 6308358, 6307988, 4229158,
  589960, 6291466, 6294026, 6294026, 34603020, 2162694, 34605187, 34605187,
  34619916, 6307973, 6293546, 6293546, 34619916, 6307973, 34619420, 102407,
  34734604, 6423050, 34605250, 34605250, 34734604, 2360390, 2361414, 2361414,
  6308036, 2375750, 1346055, 1346055, 6308036, 2375750, 1346055, 1346055,
  34734604, 6423050, 2361418, 2361418, 34734604, 6422542, 34734108, 2363403,
  1327180, 6422570, 1346055, 1346055, 1327180, 1343501, 1346055, 1346055], by decide +kernel⟩
private def packets24 : CheckedPackets 1536 := ⟨#[
  41943808, 33556224, 41945872, 41945858, 8397320, 16778500, 16789784, 41945361,
  41960224, 16811304, 41945392, 41945378, 41960196, 16811300, 33575201, 33575201,
  41943560, 16778504, 41945624, 41945610, 8397320, 41943297, 16789784, 41945361,
  8487464, 8487433, 33575201, 33575201, 41959948, 8487433, 33575201, 33575201,
  42074944, 42074634, 42074648, 41945410, 8659528, 8659465, 33689921, 33689921,
  42074664, 8684041, 16945929, 16945929, 8684041, 8684041, 16945929, 16945929,
  42074888, 42074634, 42074648, 33689921, 8659528, 8659465, 33689921, 33689921,
  42074664, 8684041, 16945929, 16945929, 8684041, 8684041, 16945929, 16945929], by decide +kernel⟩
private def packets25 : CheckedPackets 1600 := ⟨#[
  17301768, 16778500, 41945858, 41945858, 17301764, 16778500, 17304070, 17304070,
  17318660, 17318406, 41945378, 41945378, 17318660, 17318406, 17318164, 16814341,
  17301768, 17301514, 17304074, 17304074, 590084, 16785418, 16789765, 16789765,
  41959948, 16811269, 16814341, 16814341, 41959948, 16811269, 16814341, 16814341,
  17433352, 17433098, 41945410, 41945410, 42074636, 17432841, 274693, 274693,
  803140, 8683781, 8686091, 8686091, 803140, 8683781, 8686091, 8686091,
  17433352, 17433098, 17432856, 788554, 42074636, 17432841, 274693, 274693,
  17432872, 8683781, 8686091, 8686091, 8683781, 8683781, 8686091, 8686091], by decide +kernel⟩
private def packets26 : CheckedPackets 1664 := ⟨#[
  34603392, 18875914, 18876938, 18876938, 17834756, 18875910, 18876934, 18876934,
  17842948, 18891270, 17861158, 17861158, 17842948, 18891270, 17861158, 17861158,
  10551944, 18875914, 18876938, 18876938, 17834376, 10551558, 18876430, 18876430,
  1147172, 17858821, 17861127, 17861127, 1147172, 17858821, 17861127, 17861127,
  42074760, 19005962, 10750538, 10750538, 1319236, 1319173, 10750475, 10750475,
  10764740, 17990025, 16945545, 16945545, 10764740, 17990025, 16945545, 16945545,
  42074760, 19005962, 10750538, 10750538, 17957132, 1319173, 10750475, 10750475,
  17990056, 17990025, 16945545, 16945545, 17990025, 17990025, 16945545, 16945545], by decide +kernel⟩
private def packets27 : CheckedPackets 1728 := ⟨#[
  17826052, 18875914, 18876938, 18876938, 17834756, 18875910, 18876934, 18876934,
  17842948, 18891270, 17861158, 17861158, 17842948, 18891270, 17861158, 17861158,
  10551818, 18875914, 18876938, 18876938, 10551684, 10551558, 18876430, 18876430,
  1147172, 17858821, 17861127, 17861127, 1147172, 17858821, 17861127, 17861127,
  19005962, 19005962, 10750538, 10750538, 1319236, 1319173, 10750475, 10750475,
  10764740, 10764677, 2380165, 2380165, 10764740, 10764677, 2380165, 2380165,
  19005962, 19005962, 10750538, 10750538, 17957132, 1319173, 10750475, 10750475,
  10764677, 10764677, 2380165, 2380165, 10764677, 10764677, 2380165, 2380165], by decide +kernel⟩
private def packets28 : CheckedPackets 1792 := ⟨#[
  41943560, 16778504, 41945858, 41945858, 8397320, 16785418, 16789784, 16789769,
  41959976, 16811304, 41945378, 41945378, 41959948, 16811273, 16814345, 16814345,
  41943560, 16778504, 41945624, 41945610, 8397320, 16785418, 16789784, 16789769,
  8487464, 8487433, 16814345, 16814345, 41959948, 8487433, 16814345, 16814345,
  42074888, 42074634, 42074648, 41945410, 8659528, 8659465, 274697, 274697,
  42074664, 8684041, 16945929, 16945929, 8684041, 8684041, 16945929, 16945929,
  42074888, 42074634, 42074648, 16912649, 8659528, 8659465, 274697, 274697,
  42074664, 8684041, 16945929, 16945929, 8684041, 8684041, 16945929, 16945929], by decide +kernel⟩
private def packets29 : CheckedPackets 1856 := ⟨#[
  17301768, 41943298, 41945858, 41945858, 4202756, 16785418, 17304070, 17304070,
  41959948, 17318406, 41945378, 41945378, 41959948, 17318406, 16812070, 16812070,
  17301768, 17301514, 17304074, 17304074, 41943052, 16785418, 41945347, 41945347,
  41959948, 16811050, 16812074, 16812074, 41959948, 17317902, 41959452, 16814091,
  17433352, 17433098, 41945410, 41945410, 42074636, 17432841, 17303622, 17303622,
  17432872, 17317958, 8686091, 8686091, 8667212, 17317958, 8686091, 8686091,
  17433352, 17433098, 17432856, 788554, 42074636, 17432841, 42074140, 274443,
  17432872, 16941098, 8686091, 8686091, 8667212, 8683533, 8686091, 8686091], by decide +kernel⟩
private def packets30 : CheckedPackets 1920 := ⟨#[
  41943176, 18875914, 18876938, 18876938, 17834502, 18875910, 18876934, 18876934,
  18891270, 18891270, 17861158, 17861158, 18891270, 18891270, 17861158, 17861158,
  10551944, 18875914, 18876938, 18876938, 17834376, 10551558, 18876430, 18876430,
  17842444, 8487049, 17861127, 17861127, 17842444, 8487049, 17861127, 17861127,
  42074760, 19005962, 10750538, 10750538, 17957132, 10748041, 10750475, 10750475,
  17990056, 17990025, 16945545, 16945545, 17990025, 17990025, 16945545, 16945545,
  42074760, 19005962, 10750538, 10750538, 17957132, 10748041, 10750475, 10750475,
  17990056, 17990025, 16945545, 16945545, 17990025, 17990025, 16945545, 16945545], by decide +kernel⟩
private def packets31 : CheckedPackets 1984 := ⟨#[
  18874378, 18875914, 18876938, 18876938, 17834502, 18875910, 18876934, 18876934,
  18891270, 18891270, 17861158, 17861158, 18891270, 18891270, 17861158, 17861158,
  10551818, 18875914, 18876938, 18876938, 17834252, 10551558, 18876430, 18876430,
  17842444, 18875434, 17861127, 17861127, 17842444, 18890766, 17861127, 17861127,
  19005962, 19005962, 10750538, 10750538, 17957132, 18875462, 10750475, 10750475,
  10764614, 10764614, 1345799, 1345799, 10764614, 10764614, 1345799, 1345799,
  19005962, 19005962, 10750538, 10750538, 17957132, 19005454, 10750475, 10750475,
  17989932, 17989901, 1345799, 1345799, 17989932, 17989901, 1345799, 1345799], by decide +kernel⟩
private def packets32 : CheckedPackets 2048 := ⟨#[
  134218240, 134219520, 134222352, 134219280, 134226688, 134219268, 134230800, 134230785,
  134251040, 134252320, 134255361, 134255361, 134226464, 134252289, 134255361, 134255361,
  67175168, 134219272, 67179280, 67179265, 134226440, 134219265, 134230785, 134230785,
  98848, 134252289, 134255361, 134255361, 134251009, 134252289, 134255361, 134255361,
  67371584, 67372864, 67375873, 67375873, 270912, 67372801, 67375873, 67375873,
  67388000, 296705, 134386497, 134386497, 67387972, 296705, 134386497, 134386497,
  67174976, 67372801, 67375873, 67375873, 67371521, 67372801, 67375873, 67375873,
  134382145, 296705, 134386497, 134386497, 134382145, 296705, 134386497, 134386497], by decide +kernel⟩
private def packets33 : CheckedPackets 2112 := ⟨#[
  134742784, 134219268, 134744848, 134744834, 134742532, 134219268, 134230548, 134230546,
  134759200, 134252068, 134744624, 134253090, 134759172, 134252068, 134758932, 134255109,
  590592, 67174914, 134744600, 67179026, 67174916, 134742529, 67179028, 134744593,
  134758952, 134758945, 134255109, 134255109, 134758945, 134758945, 134255109, 134255109,
  134873920, 67372612, 789072, 67373634, 134873668, 67372612, 789009, 789009,
  803424, 803361, 67392261, 67392261, 67387972, 803361, 67392261, 67392261,
  134873864, 134873665, 134873624, 789009, 134873665, 134873665, 789009, 789009,
  134873640, 803361, 67392261, 67392261, 803361, 803361, 67392261, 67392261], by decide +kernel⟩
private def packets34 : CheckedPackets 2176 := ⟨#[
  136315520, 136316800, 136317698, 136317698, 135275392, 136316548, 134230672, 136319617,
  135283460, 134252192, 135301808, 135301794, 135283460, 135299713, 136336033, 136336033,
  68223872, 136316552, 2167440, 136319617, 68223748, 136316545, 136319617, 136319617,
  1147552, 135299713, 136336033, 136336033, 135299713, 135299713, 136336033, 136336033,
  68420288, 2361024, 68422352, 68422338, 1319616, 68420225, 136450753, 136450753,
  68436804, 68436741, 134386369, 134386369, 68436804, 68436741, 134386369, 134386369,
  68223680, 68420225, 136450753, 136450753, 68420225, 68420225, 136450753, 136450753,
  68436741, 68436741, 134386369, 134386369, 68436741, 68436741, 134386369, 134386369], by decide +kernel⟩
private def packets35 : CheckedPackets 2240 := ⟨#[
  134742656, 136316674, 136317698, 136317698, 135275268, 136316548, 135275028, 136317446,
  135283460, 136316450, 135301794, 135301794, 135283460, 136331782, 136336020, 136336005,
  68223748, 68223618, 68223508, 2167314, 68223748, 68223494, 68223508, 136319491,
  1147428, 135299589, 136336005, 136336005, 1147428, 135299589, 136336005, 136336005,
  134873792, 2360898, 68422338, 68422338, 68420164, 68420101, 68422275, 68422275,
  68436804, 68436741, 2380421, 2380421, 68436804, 68436741, 2380421, 2380421,
  134873736, 136446474, 68422275, 68422275, 68223556, 68420101, 68422275, 68422275,
  68436741, 68436741, 2380421, 2380421, 68436741, 68436741, 2380421, 2380421], by decide +kernel⟩
private def packets36 : CheckedPackets 2304 := ⟨#[
  71303936, 134219272, 71306000, 71305986, 4203264, 134226434, 134230552, 134230546,
  71320352, 134252072, 4229680, 134253090, 71320324, 71320097, 71320084, 4229649,
  71303688, 134219272, 67179032, 67179026, 134226440, 71303681, 134230552, 71305745,
  71320104, 134252072, 4229649, 4229649, 71320097, 71320097, 4229649, 4229649,
  71435072, 67372616, 71305808, 67373634, 71434820, 71434817, 67375625, 67375625,
  71320160, 4358721, 134386441, 134386441, 71320132, 4358721, 134386441, 134386441,
  71435016, 67372616, 71434776, 67375625, 71434817, 71434817, 67375625, 67375625,
  4358721, 4358721, 134386441, 134386441, 4358721, 4358721, 134386441, 134386441], by decide +kernel⟩
private def packets37 : CheckedPackets 2368 := ⟨#[
  134742536, 134742530, 134744834, 134744834, 71303684, 134226434, 71305748, 134230546,
  71320324, 134252066, 134253090, 134253090, 71320324, 134758918, 71320084, 134255107,
  134742536, 67174914, 134744600, 67179026, 134742028, 134218764, 134230531, 134230531,
  134758952, 71320069, 134255107, 134255107, 134758924, 71320069, 134255107, 134255107,
  134873864, 67372610, 67373634, 67373634, 71434820, 134873609, 67375619, 67375619,
  71320132, 296451, 134386243, 134386243, 71320132, 296451, 134386243, 134386243,
  134873864, 134873610, 134873624, 67375619, 134873612, 134873609, 67375619, 67375619,
  134873640, 296451, 134386243, 134386243, 67387468, 296451, 134386243, 134386243], by decide +kernel⟩
private def packets38 : CheckedPackets 2432 := ⟨#[
  6292096, 136316674, 136317698, 136317698, 135275144, 135275138, 136317446, 136317446,
  6308512, 136316450, 135301794, 135301794, 6308484, 136331782, 135301763, 135301763,
  68223624, 136316552, 2167314, 2167314, 135275144, 68223494, 136319491, 136319491,
  135283212, 136331278, 135301763, 135301763, 135283212, 136331278, 135301763, 135301763,
  6423232, 2360898, 68422338, 68422338, 135397900, 2360835, 136450697, 136450697,
  135430824, 135430793, 134386313, 134386313, 135430793, 135430793, 134386313, 134386313,
  136446600, 136446474, 136450712, 136450697, 135397900, 2360835, 136450697, 136450697,
  135430824, 135430793, 134386313, 134386313, 135430793, 135430793, 134386313, 134386313], by decide +kernel⟩
private def packets39 : CheckedPackets 2496 := ⟨#[
  136315394, 136316674, 136317698, 136317698, 135275138, 135275138, 136317446, 136317446,
  6308484, 136316450, 135301794, 135301794, 6308484, 136331782, 135301763, 135301763,
  68223618, 68223618, 2167314, 2167314, 135275020, 68223494, 136319491, 136319491,
  135283212, 136331278, 135301763, 135301763, 135283212, 136331278, 135301763, 135301763,
  134873736, 2360898, 68422338, 68422338, 135397900, 2360835, 68422275, 68422275,
  68436556, 68436550, 1346179, 1346179, 68436556, 68436550, 1346179, 1346179,
  134873736, 136446474, 68422275, 68422275, 135397900, 2360835, 68422275, 68422275,
  68436556, 68436493, 1346179, 1346179, 68436556, 68436493, 1346179, 1346179], by decide +kernel⟩
private def packets40 : CheckedPackets 2560 := ⟨#[
  83886848, 83888000, 83890960, 83887888, 142615424, 83887876, 16790288, 83890945,
  142639904, 16811808, 142641968, 142641954, 142615328, 142639873, 83907361, 83907361,
  75563904, 83887880, 67179280, 83890945, 142615304, 83887873, 83890945, 83890945,
  8487712, 142639873, 83907361, 83907361, 142639873, 142639873, 83907361, 83907361,
  75760448, 67372864, 75762512, 75762498, 8659776, 75760385, 84022081, 84022081,
  75776864, 142771009, 16945985, 16945985, 75776836, 142771009, 16945985, 16945985,
  75563840, 75760385, 84022081, 84022081, 75760385, 75760385, 84022081, 84022081,
  142771009, 142771009, 16945985, 16945985, 142771009, 142771009, 16945985, 16945985], by decide +kernel⟩
private def packets41 : CheckedPackets 2624 := ⟨#[
  17302272, 83887876, 17304336, 83888898, 142615300, 83887876, 16790034, 16790034,
  17318688, 16811554, 142641954, 142641954, 83903236, 83902982, 83907348, 83907333,
  75563780, 75563778, 83888650, 83888650, 75563780, 142615050, 83890691, 83890691,
  142623244, 16811523, 83907333, 83907333, 142623244, 16811523, 83907333, 83907333,
  17433408, 83887682, 75762498, 75762498, 142737932, 84017166, 75762435, 75762435,
  75776836, 75776773, 67392261, 67392261, 75776836, 75776773, 67392261, 67392261,
  17433352, 84017674, 75762435, 75762435, 142737932, 84017166, 75762435, 75762435,
  75776773, 75776773, 67392261, 67392261, 75776773, 75776773, 67392261, 67392261], by decide +kernel⟩
private def packets42 : CheckedPackets 2688 := ⟨#[
  84935552, 18876288, 84937616, 84937602, 17834880, 17834626, 84937492, 84937478,
  84951968, 144720674, 144706338, 144706338, 84951940, 84951814, 84951828, 17861251,
  68223872, 10552066, 144706314, 144706314, 68223748, 18875907, 144706307, 144706307,
  84951820, 84951813, 17861251, 17861251, 84951820, 84951813, 17861251, 17861251,
  85066688, 144835394, 10750786, 10750786, 85066564, 144835209, 10750723, 10750723,
  68436804, 68436741, 1345551, 1345551, 68436804, 68436741, 1345551, 1345551,
  85066632, 144835338, 10750723, 10750723, 85066508, 144835209, 10750723, 10750723,
  68436741, 68436741, 1345551, 1345551, 68436741, 68436741, 1345551, 1345551], by decide +kernel⟩
private def packets43 : CheckedPackets 2752 := ⟨#[
  84935428, 144704258, 84937602, 84937602, 84935428, 17834626, 84937492, 84937478,
  84951940, 144720674, 144706338, 144706338, 84951940, 84951814, 84951828, 17861251,
  68223748, 10552066, 144706314, 144706314, 68223748, 18875907, 144706307, 144706307,
  84951820, 84951813, 17861251, 17861251, 84951820, 84951813, 17861251, 17861251,
  85066564, 144835394, 10750786, 10750786, 85066564, 85066310, 10750723, 10750723,
  68436804, 68436741, 1345551, 1345551, 68436804, 68436741, 1345551, 1345551,
  85066508, 144835338, 10750723, 10750723, 85066508, 85066254, 10750723, 10750723,
  68436741, 68436741, 1345551, 1345551, 68436741, 68436741, 1345551, 1345551], by decide +kernel⟩
private def packets44 : CheckedPackets 2816 := ⟨#[
  71303936, 83887880, 71306000, 83888898, 142615304, 142615298, 142615064, 16790034,
  71320352, 16811554, 142641954, 142641954, 71320324, 142639625, 142641923, 142641923,
  75563784, 83887880, 75563544, 83888650, 142615304, 142615050, 142615064, 83890691,
  142639656, 142639625, 142641923, 142641923, 142615080, 142639625, 142641923, 142641923,
  71435072, 83887682, 75762498, 75762498, 8659528, 75760137, 84022025, 84022025,
  142770984, 142770953, 16945929, 16945929, 142770953, 142770953, 16945929, 16945929,
  84017928, 84017674, 84022040, 84022025, 8659528, 75760137, 84022025, 84022025,
  142770984, 142770953, 16945929, 16945929, 142770953, 142770953, 16945929, 16945929], by decide +kernel⟩
private def packets45 : CheckedPackets 2880 := ⟨#[
  83886594, 83887874, 83888898, 83888898, 142615298, 142615298, 16790034, 16790034,
  71320324, 16811554, 142641954, 142641954, 71320324, 83902982, 142641923, 142641923,
  75563778, 75563778, 83888650, 83888650, 142615052, 142615050, 83890691, 83890691,
  142623244, 16811523, 142641923, 142641923, 142623244, 16811523, 142641923, 142641923,
  17433352, 83887682, 75762498, 75762498, 142737932, 84017166, 75762435, 75762435,
  75776588, 142770730, 8686339, 8686339, 75776588, 75776525, 8686339, 8686339,
  17433352, 84017674, 75762435, 75762435, 142737932, 84017166, 75762435, 75762435,
  75776588, 142770730, 8686339, 8686339, 75776588, 75776525, 8686339, 8686339], by decide +kernel⟩
private def packets46 : CheckedPackets 2944 := ⟨#[
  144704258, 144704258, 84937602, 84937602, 142615176, 17834626, 84937478, 84937478,
  144720674, 144720674, 144706338, 144706338, 84951820, 84951814, 17861251, 17861251,
  10552066, 10552066, 144706314, 144706314, 142615176, 18875907, 144706307, 144706307,
  84951820, 144720426, 17861251, 17861251, 84951820, 84951566, 17861251, 17861251,
  85066632, 144835394, 10750786, 10750786, 85066508, 144835209, 10750723, 10750723,
  142770856, 142770825, 1345551, 1345551, 142770825, 142770825, 1345551, 1345551,
  85066632, 144835338, 10750723, 10750723, 85066508, 144835209, 10750723, 10750723,
  142770856, 142770825, 1345551, 1345551, 142770825, 142770825, 1345551, 1345551], by decide +kernel⟩
private def packets47 : CheckedPackets 3008 := ⟨#[
  144704258, 144704258, 84937602, 84937602, 17834626, 17834626, 84937478, 84937478,
  144720674, 144720674, 144706338, 144706338, 84951820, 84951814, 17861251, 17861251,
  10552066, 10552066, 144706314, 144706314, 84934924, 18875907, 144706307, 144706307,
  84951820, 144720426, 17861251, 17861251, 84951820, 84951566, 17861251, 17861251,
  144835394, 144835394, 10750786, 10750786, 85066508, 85066310, 10750723, 10750723,
  84951622, 84951622, 1345551, 1345551, 84951622, 84951622, 1345551, 1345551,
  85066508, 144835338, 10750723, 10750723, 85066508, 85066254, 10750723, 10750723,
  144835114, 144835114, 1345551, 1345551, 68436300, 68436237, 1345551, 1345551], by decide +kernel⟩
private def packets48 : CheckedPackets 3072 := ⟨#[
  33554944, 33556224, 33559056, 33555984, 134226440, 134219268, 134230552, 134230537,
  33571360, 134252072, 33575472, 33575457, 134234628, 134252068, 33575457, 33575457,
  67174920, 134219272, 67179032, 67179017, 134226440, 33555969, 134230552, 134230537,
  67174440, 134252072, 33575457, 33575457, 134234124, 134252041, 33575457, 33575457,
  33686080, 67372616, 33690192, 33690177, 134225988, 67372612, 33690177, 33690177,
  67387972, 296457, 134386441, 134386441, 67387972, 296457, 134386441, 134386441,
  134349320, 67372616, 33690177, 33690177, 134348812, 67372553, 33690177, 33690177,
  134382120, 296457, 134386441, 134386441, 134382089, 296457, 134386441, 134386441], by decide +kernel⟩
private def packets49 : CheckedPackets 3136 := ⟨#[
  134742536, 134219268, 134744600, 134744586, 134742532, 134219268, 134230548, 134744582,
  134759172, 134252068, 134758932, 134255109, 134759172, 134252068, 134758932, 134255109,
  134742536, 134218764, 134744600, 134744586, 67174916, 134218764, 67179028, 134230533,
  134758952, 134252037, 134255109, 134255109, 134758924, 134252037, 134255109, 134255109,
  134873864, 67372612, 134873624, 67375621, 134873668, 67372612, 67375621, 67375621,
  67387972, 296453, 67392261, 67392261, 67387972, 296453, 67392261, 67392261,
  134873864, 134873610, 134873624, 67375621, 134873612, 134873609, 67375621, 67375621,
  134873640, 296453, 67392261, 67392261, 67387909, 296453, 67392261, 67392261], by decide +kernel⟩
private def packets50 : CheckedPackets 3200 := ⟨#[
  34603648, 136316552, 34605712, 34605698, 135275268, 136316548, 135275028, 136317446,
  135283460, 136331782, 136336020, 136336005, 135283460, 136331782, 136336020, 136336005,
  68223748, 136316552, 68223508, 136317450, 68223748, 68223494, 68223508, 67178633,
  1147428, 135299589, 136336005, 136336005, 1147428, 135299589, 136336005, 136336005,
  34734784, 136446474, 136450712, 136450697, 68420164, 68420101, 136450697, 136450697,
  68436804, 68436741, 134386313, 134386313, 68436804, 68436741, 134386313, 134386313,
  136446600, 136446474, 136450712, 136450697, 68223556, 68420101, 136450697, 136450697,
  68436741, 68436741, 134386313, 134386313, 68436741, 68436741, 134386313, 134386313], by decide +kernel⟩
private def packets51 : CheckedPackets 3264 := ⟨#[
  135266820, 136316548, 34605698, 34605698, 135275268, 136316548, 135275028, 136317446,
  135283460, 136331782, 136336020, 136336005, 135283460, 136331782, 136336020, 136336005,
  68223748, 136316426, 68223508, 136317450, 68223748, 68223494, 68223508, 136319109,
  1147428, 135299589, 136336005, 136336005, 1147428, 135299589, 136336005, 136336005,
  134873736, 136446474, 68422228, 68422214, 68420164, 68420101, 68422228, 68422214,
  68436804, 68436741, 2380421, 2380421, 68436804, 68436741, 2380421, 2380421,
  134873736, 136446474, 136450586, 136450586, 68223556, 68420101, 68422165, 68422165,
  68436741, 68436741, 2380421, 2380421, 68436741, 68436741, 2380421, 2380421], by decide +kernel⟩
private def packets52 : CheckedPackets 3328 := ⟨#[
  71303688, 134219272, 71305752, 71305738, 134226440, 134218764, 134230552, 134230537,
  71320324, 134252072, 71320084, 134255113, 71320324, 134252041, 71320084, 134255113,
  71303688, 134219272, 67179032, 71305738, 134226440, 134218764, 134230552, 134230537,
  71320104, 134252072, 134255113, 134255113, 71320076, 134252041, 134255113, 134255113,
  71435016, 67372616, 71434776, 67375625, 71434820, 67372553, 67375625, 67375625,
  71320132, 296457, 134386441, 134386441, 71320132, 296457, 134386441, 134386441,
  71435016, 67372616, 71434776, 67375625, 71434764, 67372553, 67375625, 67375625,
  134382120, 296457, 134386441, 134386441, 134382089, 296457, 134386441, 134386441], by decide +kernel⟩
private def packets53 : CheckedPackets 3392 := ⟨#[
  134742536, 33555970, 134744600, 134744586, 71303684, 134218764, 71305748, 134744582,
  71320324, 134758918, 71320084, 71305258, 71320324, 134758918, 71320084, 134252582,
  134742536, 134218764, 134744600, 134744586, 134742028, 134218764, 134230044, 134744078,
  134758952, 71320069, 71305258, 71305258, 134758924, 71320069, 134758428, 134254605,
  134873864, 134873610, 134873624, 67373130, 71434820, 134873609, 134744134, 134744134,
  71320132, 134758470, 67392013, 67392013, 71320132, 134758470, 67392013, 67392013,
  134873864, 134873610, 134873624, 67373130, 134873612, 134873609, 134873116, 67375117,
  134873640, 71434282, 67392013, 67392013, 67387468, 295949, 67392013, 67392013], by decide +kernel⟩
private def packets54 : CheckedPackets 3456 := ⟨#[
  71303304, 136316552, 34605698, 34605698, 135275144, 136316422, 136317446, 136317446,
  6308484, 136331782, 135301670, 135301670, 6308484, 136331782, 135301670, 135301670,
  68223624, 136316552, 136317450, 136317450, 135275144, 68223494, 67178633, 67178633,
  135283212, 136331278, 135301639, 135301639, 135283212, 136331278, 135301639, 135301639,
  136446600, 136446474, 136450712, 136450697, 135397900, 68419721, 136450697, 136450697,
  135430824, 135430793, 134386313, 134386313, 135430793, 135430793, 134386313, 134386313,
  136446600, 136446474, 136450712, 136450697, 135397900, 68419721, 136450697, 136450697,
  135430824, 135430793, 134386313, 134386313, 135430793, 135430793, 134386313, 134386313], by decide +kernel⟩
private def packets55 : CheckedPackets 3520 := ⟨#[
  135266316, 136316426, 34605698, 34605698, 135275020, 136316422, 136317446, 136317446,
  6308484, 136331782, 135301670, 135301670, 6308484, 136331782, 135301670, 135301670,
  68223500, 136316426, 136317450, 136317450, 135275020, 68223494, 135274524, 136316942,
  135283212, 136331278, 135301639, 135301639, 135283212, 136331278, 135301639, 135301639,
  134873736, 136446474, 68422214, 68422214, 135397900, 136315974, 68422214, 68422214,
  68436556, 68436550, 1346055, 1346055, 68436556, 68436550, 1346055, 1346055,
  134873736, 136446474, 136450586, 136450586, 135397900, 136445966, 136450571, 136450571,
  68436556, 68436493, 1346055, 1346055, 68436556, 68436493, 1346055, 1346055], by decide +kernel⟩
private def packets56 : CheckedPackets 3584 := ⟨#[
  41943808, 83887880, 41945872, 41945858, 142615304, 83887876, 142615064, 83888646,
  41960224, 142639625, 83907348, 83907333, 83903236, 142639625, 83907348, 83907333,
  75563784, 83887880, 75563544, 83888650, 142615304, 142615050, 142615064, 83890441,
  142639656, 142639625, 83907333, 83907333, 142615080, 142639625, 83907333, 83907333,
  42074944, 84017674, 84022040, 84022025, 8659528, 75760137, 84022025, 84022025,
  75776836, 142770953, 16945929, 16945929, 75776836, 142770953, 16945929, 16945929,
  84017928, 84017674, 84022040, 84022025, 8659528, 75760137, 84022025, 84022025,
  142770984, 142770953, 16945929, 16945929, 142770953, 142770953, 16945929, 16945929], by decide +kernel⟩
private def packets57 : CheckedPackets 3648 := ⟨#[
  134742276, 83887876, 41945858, 41945858, 142615300, 83887876, 83888646, 83888646,
  83903236, 83902982, 83907348, 83907333, 83903236, 83902982, 83907348, 83907333,
  75563780, 83887626, 83888650, 83888650, 75563780, 142615050, 134230277, 134230277,
  142623244, 142639365, 83907333, 83907333, 142623244, 142639365, 83907333, 83907333,
  17433352, 84017674, 75762250, 75762250, 142737932, 84017166, 75762187, 75762187,
  75776836, 75776773, 67392261, 67392261, 75776836, 75776773, 67392261, 67392261,
  17433352, 84017674, 75762250, 75762250, 142737932, 84017166, 75762187, 75762187,
  75776773, 75776773, 67392261, 67392261, 75776773, 75776773, 67392261, 67392261], by decide +kernel⟩
private def packets58 : CheckedPackets 3712 := ⟨#[
  84935428, 144704010, 84937492, 144706314, 84935428, 84935174, 84937492, 84937478,
  84951940, 84951814, 84951828, 144706090, 84951940, 84951814, 84951828, 17861158,
  68223748, 144704010, 144706314, 144706314, 68223748, 135274757, 84937230, 84937230,
  84951820, 84951813, 144706090, 144706090, 84951820, 84951813, 17861127, 17861127,
  85066632, 144835338, 144835224, 10750538, 85066564, 144835209, 84937286, 84937286,
  68436804, 68436741, 1345551, 1345551, 68436804, 68436741, 1345551, 1345551,
  85066632, 144835338, 144835224, 10750538, 85066508, 144835209, 10750475, 10750475,
  68436741, 68436741, 1345551, 1345551, 68436741, 68436741, 1345551, 1345551], by decide +kernel⟩
private def packets59 : CheckedPackets 3776 := ⟨#[
  84935428, 144704010, 84937492, 144706314, 84935428, 84935174, 84937492, 84937478,
  84951940, 84951814, 84951828, 144706090, 84951940, 84951814, 84951828, 17861158,
  68223748, 144704010, 144706314, 144706314, 68223748, 135274757, 84937230, 84937230,
  84951820, 84951813, 144706090, 144706090, 84951820, 84951813, 17861127, 17861127,
  85066564, 144835338, 10750538, 10750538, 85066564, 85066310, 84937286, 84937286,
  68436804, 68436741, 1345551, 1345551, 68436804, 68436741, 1345551, 1345551,
  85066508, 144835338, 10750538, 10750538, 85066508, 85066254, 10750475, 10750475,
  68436741, 68436741, 1345551, 1345551, 68436741, 68436741, 1345551, 1345551], by decide +kernel⟩
private def packets60 : CheckedPackets 3840 := ⟨#[
  142606856, 83887880, 41945858, 41945858, 142615304, 142615050, 142615064, 83888646,
  71320324, 142639625, 142641720, 142641706, 71320324, 142639625, 142641689, 142641689,
  75563784, 83887880, 75563544, 83888650, 142615304, 142615050, 142615064, 83890441,
  142639656, 142639625, 142641720, 142641706, 142615080, 142639625, 142641689, 142641689,
  84017928, 84017674, 84022040, 84022025, 8659528, 75760137, 84022025, 84022025,
  142770984, 142770953, 16945929, 16945929, 142770953, 142770953, 16945929, 16945929,
  84017928, 84017674, 84022040, 84022025, 8659528, 75760137, 84022025, 84022025,
  142770984, 142770953, 16945929, 16945929, 142770953, 142770953, 16945929, 16945929], by decide +kernel⟩
private def packets61 : CheckedPackets 3904 := ⟨#[
  142606348, 83887626, 41945858, 41945858, 142615052, 142615050, 83888646, 83888646,
  71320324, 83902982, 142641706, 142641706, 71320324, 83902982, 83907094, 83907094,
  75563532, 83887626, 83888650, 83888650, 142615052, 142615050, 142614556, 83888142,
  142623244, 83887146, 142641706, 142641706, 142623244, 83902478, 142641675, 142641675,
  17433352, 84017674, 75762250, 75762250, 142737932, 84017166, 75762187, 75762187,
  75776588, 142770730, 8686091, 8686091, 75776588, 75776525, 8686091, 8686091,
  17433352, 84017674, 75762250, 75762250, 142737932, 84017166, 75762187, 75762187,
  75776588, 142770730, 8686091, 8686091, 75776588, 75776525, 8686091, 8686091], by decide +kernel⟩
private def packets62 : CheckedPackets 3968 := ⟨#[
  144704136, 144704010, 144706314, 144706314, 142615176, 84935174, 84937478, 84937478,
  84951820, 84951814, 144706090, 144706090, 84951820, 84951814, 17861158, 17861158,
  144704136, 144704010, 144706314, 144706314, 142615176, 75563145, 84937230, 84937230,
  84951820, 144720426, 144706090, 144706090, 84951820, 84951566, 17861127, 17861127,
  85066632, 144835338, 144835224, 10750538, 85066508, 144835209, 84937286, 84937286,
  142770856, 142770825, 1345551, 1345551, 142770825, 142770825, 1345551, 1345551,
  85066632, 144835338, 144835224, 10750538, 85066508, 144835209, 10750475, 10750475,
  142770856, 142770825, 1345551, 1345551, 142770825, 142770825, 1345551, 1345551], by decide +kernel⟩
private def packets63 : CheckedPackets 4032 := ⟨#[
  144704010, 144704010, 144706314, 144706314, 84935174, 84935174, 84937478, 84937478,
  84951820, 84951814, 144706090, 144706090, 84951820, 84951814, 17861158, 17861158,
  144704010, 144704010, 144706314, 144706314, 84934924, 84934670, 84937230, 84937230,
  84951820, 144720426, 144706090, 144706090, 84951820, 84951566, 17861127, 17861127,
  85066508, 144835338, 10750538, 10750538, 85066508, 85066310, 84937286, 84937286,
  84951622, 84951622, 1345551, 1345551, 84951622, 84951622, 1345551, 1345551,
  85066508, 144835338, 10750538, 10750538, 85066508, 85066254, 10750475, 10750475,
  144835114, 144835114, 1345551, 1345551, 68436300, 68436237, 1345551, 1345551], by decide +kernel⟩

private def checkedPackets : (index : Fin 64) → CheckedPackets (64 * index.val)
  | ⟨0, _⟩ => packets0
  | ⟨1, _⟩ => packets1
  | ⟨2, _⟩ => packets2
  | ⟨3, _⟩ => packets3
  | ⟨4, _⟩ => packets4
  | ⟨5, _⟩ => packets5
  | ⟨6, _⟩ => packets6
  | ⟨7, _⟩ => packets7
  | ⟨8, _⟩ => packets8
  | ⟨9, _⟩ => packets9
  | ⟨10, _⟩ => packets10
  | ⟨11, _⟩ => packets11
  | ⟨12, _⟩ => packets12
  | ⟨13, _⟩ => packets13
  | ⟨14, _⟩ => packets14
  | ⟨15, _⟩ => packets15
  | ⟨16, _⟩ => packets16
  | ⟨17, _⟩ => packets17
  | ⟨18, _⟩ => packets18
  | ⟨19, _⟩ => packets19
  | ⟨20, _⟩ => packets20
  | ⟨21, _⟩ => packets21
  | ⟨22, _⟩ => packets22
  | ⟨23, _⟩ => packets23
  | ⟨24, _⟩ => packets24
  | ⟨25, _⟩ => packets25
  | ⟨26, _⟩ => packets26
  | ⟨27, _⟩ => packets27
  | ⟨28, _⟩ => packets28
  | ⟨29, _⟩ => packets29
  | ⟨30, _⟩ => packets30
  | ⟨31, _⟩ => packets31
  | ⟨32, _⟩ => packets32
  | ⟨33, _⟩ => packets33
  | ⟨34, _⟩ => packets34
  | ⟨35, _⟩ => packets35
  | ⟨36, _⟩ => packets36
  | ⟨37, _⟩ => packets37
  | ⟨38, _⟩ => packets38
  | ⟨39, _⟩ => packets39
  | ⟨40, _⟩ => packets40
  | ⟨41, _⟩ => packets41
  | ⟨42, _⟩ => packets42
  | ⟨43, _⟩ => packets43
  | ⟨44, _⟩ => packets44
  | ⟨45, _⟩ => packets45
  | ⟨46, _⟩ => packets46
  | ⟨47, _⟩ => packets47
  | ⟨48, _⟩ => packets48
  | ⟨49, _⟩ => packets49
  | ⟨50, _⟩ => packets50
  | ⟨51, _⟩ => packets51
  | ⟨52, _⟩ => packets52
  | ⟨53, _⟩ => packets53
  | ⟨54, _⟩ => packets54
  | ⟨55, _⟩ => packets55
  | ⟨56, _⟩ => packets56
  | ⟨57, _⟩ => packets57
  | ⟨58, _⟩ => packets58
  | ⟨59, _⟩ => packets59
  | ⟨60, _⟩ => packets60
  | ⟨61, _⟩ => packets61
  | ⟨62, _⟩ => packets62
  | ⟨63, _⟩ => packets63
  | ⟨n + 64, h⟩ => (by omega : False).elim

private theorem all_templates (id : Nat) (lt : id < 4096) :
    Good (templateGraph id) univ := by
  let row : Fin 64 := ⟨id / 64, by omega⟩
  let checked := checkedPackets row
  have check := List.all_eq_true.mp checked.property (id % 64)
    (List.mem_range.mpr (by omega))
  have eq : 64 * row.val + id % 64 = id := by dsimp [row]; omega
  rw [eq] at check
  exact good_template_of_packet (valid_of_checks check)


private def branchPair (i : Fin 6) : Fin 10 × Fin 10 := branchPairs[i.val]!
private def middle (i : Fin 6) : Fin 10 := Fin.ofNat 10 (4 + i.val)

private theorem ordered_branch_pair :
    ∀ x y : Fin 10, x.val < 4 → y.val < 4 → x < y →
      ∃ i : Fin 6, branchPair i = (x,y) := by decide +kernel

private theorem branch_pair_bounds :
    ∀ i : Fin 6, (branchPair i).1.val < 4 ∧ (branchPair i).2.val < 4 ∧
      (branchPair i).1 < (branchPair i).2 := by decide +kernel

private theorem middle_bound :
    ∀ i : Fin 6, 4 ≤ (middle i).val := by decide +kernel

private theorem middle_injective : Function.Injective middle := by decide +kernel

private def shapeCode (d : Fin 6 → Nat) : Nat :=
  d 0 + 4*d 1 + 16*d 2 + 64*d 3 + 256*d 4 + 1024*d 5

private theorem shapeCode_bound (d : Fin 6 → Nat) (h : ∀ i, d i < 4) :
    shapeCode d < 4096 := by
  have a := h 0
  have b := h 1
  have c := h 2
  have e := h 3
  have f := h 4
  have g := h 5
  unfold shapeCode
  omega

private theorem shapeCode_digit (d : Fin 6 → Nat) (h : ∀ i, d i < 4) (i : Fin 6) :
    shapeCode d / 4^i.val % 4 = d i := by
  have a := h 0
  have b := h 1
  have c := h 2
  have e := h 3
  have f := h 4
  have g := h 5
  fin_cases i <;> norm_num [shapeCode] <;>
    first
    | change _ = d 0; omega
    | change _ = d 1; omega
    | change _ = d 2; omega
    | change _ = d 3; omega
    | change _ = d 4; omega
    | change _ = d 5; omega

private theorem templateEdge_at (i : Fin 6) (j : Fin 3) :
    templateEdge (3 * i.val + j.val) =
      if j.val = 0 then branchPair i else if j.val = 1 then ((branchPair i).1, middle i)
        else (middle i, (branchPair i).2) := by
  have hdiv : (3 * i.val + j.val) / 3 = i.val := by omega
  have hmod : (3 * i.val + j.val) % 3 = j.val := by omega
  simp only [templateEdge, hdiv, hmod, branchPair, middle]
  fin_cases j <;> rfl

private theorem good_template_by_edges (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]
    (sync : ∀ i : Fin 6, H.Adj (branchPair i).1 (middle i) ↔
      H.Adj (middle i) (branchPair i).2)
    (support : ∀ x y, H.Adj x y → ∃ j < 18,
      templateEdge j = (x,y) ∨ templateEdge j = (y,x)) : Good H univ := by
  let d := fun i : Fin 6 => (if H.Adj (branchPair i).1 (branchPair i).2 then 1 else 0) +
    if H.Adj (branchPair i).1 (middle i) then 2 else 0
  have h4 (i) : d i < 4 := by dsimp [d]; split <;> split <;> decide
  let id := shapeCode d
  have selected (j : Nat) (hj : j < 18) :
      (templateMask (id / 4 ^ (j / 3) % 4)).testBit (j % 3) = true ↔
      H.Adj (templateEdge j).1 (templateEdge j).2 := by
    let i : Fin 6 := ⟨j/3, by omega⟩
    let k : Fin 3 := ⟨j%3, by omega⟩
    have digit := shapeCode_digit d h4 i
    change id / 4 ^ (j / 3) % 4 = d i at digit
    have decomp : 3 * i.val + k.val = j := by dsimp [i,k]; omega
    have edge := templateEdge_at i k
    rw [decomp] at edge
    rw [digit, edge]
    change (templateMask (d i)).testBit k.val = true ↔ _
    have cases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases cases with hk | hk | hk <;>
      by_cases D : H.Adj (branchPair i).1 (branchPair i).2 <;>
      by_cases P : H.Adj (branchPair i).1 (middle i) <;>
      rw [hk] <;>
      norm_num [d, D, P, ← sync i, templateMask, Nat.testBit] <;> decide +kernel
  have graph_eq : templateGraph id = H := by
    ext x y
    change (x ≠ y ∧ ((x,y) ∈ templateEdges id ∨ (y,x) ∈ templateEdges id)) ↔ H.Adj x y
    have on {a b : Fin 10} (h : (a,b) ∈ templateEdges id) : H.Adj a b := by
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨lt, flag⟩ := List.mem_filter.mp hj
      have edge := (selected j (List.mem_range.mp lt)).mp flag
      simpa only [eq] using edge
    constructor
    · rintro ⟨_, h | h⟩
      · exact on h
      · exact (on h).symm
    · intro adj
      obtain ⟨j, lj, eq | eq⟩ := support x y adj
      · refine ⟨H.ne_of_adj adj, Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, ?_, eq⟩))⟩
        exact List.mem_filter.mpr ⟨List.mem_range.mpr lj,
          (selected j lj).mpr (by simpa only [eq] using adj)⟩
      · refine ⟨H.ne_of_adj adj, Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, ?_, eq⟩))⟩
        exact List.mem_filter.mpr ⟨List.mem_range.mpr lj,
          (selected j lj).mpr (by simpa only [eq] using adj.symm)⟩
  rw [← graph_eq]
  exact all_templates id (shapeCode_bound d h4)

private theorem good_core {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (bound : (branches G S).card ≤ 4)
    (degree : ∀ x ∈ S, 2 ≤ (nbr G S x).card)
    (independent : ∀ a ∈ S, ∀ b ∈ S,
      (nbr G S a).card = 2 → (nbr G S b).card = 2 → ¬G.Adj a b)
    (noTwins : ∀ a ∈ S, ∀ b ∈ S, (nbr G S a).card = 2 → nbr G S a = nbr G S b → a = b) :
    Good G S := by
  classical
  let B := branches G S
  obtain ⟨bf⟩ : Nonempty (B ↪ Fin 4) :=
    Function.Embedding.nonempty_of_card_le (by simpa [B] using bound)
  let bl : V → Fin 10 := fun x => if h : x ∈ B then Fin.castLE (by decide : 4 ≤ 10) (bf ⟨x,h⟩) else 0
  have bl_bound (x : V) : (bl x).val < 4 := by
    dsimp [bl]
    split
    · exact (bf _).isLt
    · decide
  have bl_inj : Set.InjOn bl (↑B : Set V) := by
    intro x hx y hy eq
    change x ∈ B at hx
    change y ∈ B at hy
    simp only [bl, dif_pos hx, dif_pos hy] at eq
    have eqval : (bf ⟨x,hx⟩).val = (bf ⟨y,hy⟩).val :=
      congrArg (fun z : Fin 10 => z.val) eq
    have same := bf.injective (Fin.ext eqval)
    exact congrArg Subtype.val same
  have low {x : V} (hx : x ∈ S) (hxB : x ∉ B) : (nbr G S x).card = 2 := by
    have big := degree x hx
    have small : ¬ 3 ≤ (nbr G S x).card := fun h => hxB (mem_filter.mpr ⟨hx, h⟩)
    omega
  have neighbors_high {x : V} (hx : x ∈ S) (hxB : x ∉ B) : nbr G S x ⊆ B := by
    intro y hy
    obtain ⟨hys, edge⟩ := (nbr_spec G).mp hy
    by_contra hyB
    exact independent x hx y hys (low hx hxB) (low hys hyB) edge
  let neighborLabels := fun a => (nbr G S a).image bl
  have represented {a : V} (ha : a ∈ S) (haB : a ∉ B) :
      ∃ i : Fin 6, neighborLabels a = {(branchPair i).1, (branchPair i).2} := by
    obtain ⟨x,y,hne,eq⟩ := card_eq_two.mp (low ha haB)
    have hx : x ∈ B := neighbors_high ha haB (by rw [eq]; simp)
    have hy : y ∈ B := neighbors_high ha haB (by rw [eq]; simp)
    have bx : bl x ≠ bl y := fun h => hne (bl_inj hx hy h)
    rcases lt_or_gt_of_ne bx with lt | lt
    · obtain ⟨i,h⟩ := ordered_branch_pair _ _ (bl_bound _) (bl_bound _) lt
      exact ⟨i, by simp [neighborLabels,eq,h]⟩
    · obtain ⟨i,h⟩ := ordered_branch_pair _ _ (bl_bound _) (bl_bound _) lt
      exact ⟨i, by simp [neighborLabels,eq,h,pair_comm]⟩
  let slot : V → Fin 6 := fun a =>
    if h : ∃ i : Fin 6, neighborLabels a = {(branchPair i).1,(branchPair i).2}
    then h.choose else 0
  have slot_eq {a : V} (ha : a ∈ S) (haB : a ∉ B) :
      neighborLabels a = {(branchPair (slot a)).1, (branchPair (slot a)).2} := by
    have h := represented ha haB
    simp only [slot, dif_pos h]
    exact h.choose_spec
  let label := fun a => if a ∈ B then bl a else middle (slot a)
  have fhigh {a : V} (h : a ∈ B) : label a = bl a := if_pos h
  have flow {a : V} (h : a ∉ B) : label a = middle (slot a) := if_neg h
  have large {a : V} (h : a ∉ B) : 4 ≤ (label a).val := by
    rw [flow h]
    exact middle_bound _
  have small {a : V} (h : a ∈ B) : (label a).val < 4 := by
    rw [fhigh h]
    exact bl_bound _
  have same_neighbors {a b : V} (ha : a ∈ S) (hb : b ∈ S) (haB : a ∉ B) (hbB : b ∉ B)
      (h : neighborLabels a = neighborLabels b) : nbr G S a = nbr G S b := by
    ext x
    constructor
    · intro hx
      have hh : bl x ∈ neighborLabels a := mem_image_of_mem bl hx
      rw [h] at hh
      obtain ⟨y,hy,eq⟩ := mem_image.mp hh
      rwa [bl_inj (neighbors_high hb hbB hy) (neighbors_high ha haB hx) eq] at hy
    · intro hx
      have hh : bl x ∈ neighborLabels b := mem_image_of_mem bl hx
      rw [← h] at hh
      obtain ⟨y,hy,eq⟩ := mem_image.mp hh
      rwa [bl_inj (neighbors_high ha haB hy) (neighbors_high hb hbB hx) eq] at hy
  have label_inj : Set.InjOn label (↑S : Set V) := by
    intro a ha b hb eq
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
    · exact bl_inj haB hbB (by simpa [fhigh haB, fhigh hbB] using eq)
    · have hsmall := small haB
      have hlarge := large hbB
      rw [eq] at hsmall
      omega
    · have hsmall := small hbB
      have hlarge := large haB
      rw [← eq] at hsmall
      omega
    · have se : slot a = slot b := middle_injective (by simpa [flow haB, flow hbB] using eq)
      apply noTwins a ha b hb (low ha haB)
      apply same_neighbors ha hb haB hbB
      rw [slot_eq ha haB, slot_eq hb hbB, se]
  let H := mappedGraph G S label label_inj
  have slot_of_label {a : V} {i : Fin 6} (h : label a = middle i) :
      a ∉ B ∧ slot a = i := by
    have notB : a ∉ B := by
      intro ha
      have hsmall := small ha
      have hbig := middle_bound i
      rw [h] at hsmall
      omega
    exact ⟨notB, middle_injective (by simpa [flow notB] using h)⟩
  have sync (i : Fin 6) :
      H.Adj (branchPair i).1 (middle i) ↔ H.Adj (middle i) (branchPair i).2 := by
    constructor
    · rintro ⟨x,hx,y,hy,ex,ey,edge⟩
      obtain ⟨notB,eq⟩ := slot_of_label ey
      have hh : (branchPair i).2 ∈ neighborLabels y := by rw [slot_eq hy notB, eq]; simp
      obtain ⟨z,hz,fz⟩ := mem_image.mp hh
      obtain ⟨sz,yz⟩ := (nbr_spec G).mp hz
      exact ⟨y,hy,z,sz,ey,(fhigh (neighbors_high hy notB hz)).trans fz,yz⟩
    · rintro ⟨y,hy,x,hx,ey,ex,edge⟩
      obtain ⟨notB,eq⟩ := slot_of_label ey
      have hh : (branchPair i).1 ∈ neighborLabels y := by rw [slot_eq hy notB, eq]; simp
      obtain ⟨z,hz,fz⟩ := mem_image.mp hh
      obtain ⟨sz,yz⟩ := (nbr_spec G).mp hz
      exact ⟨z,sz,y,hy,(fhigh (neighbors_high hy notB hz)).trans fz,ey,yz.symm⟩
  have support_high_low {a b : V} (haB : a ∈ B) (hb : b ∈ S) (hbB : b ∉ B)
      (edge : G.Adj a b) :
      ∃ j < 18, templateEdge j = (label a,label b) ∨ templateEdge j = (label b,label a) := by
    let i := slot b
    have haS : a ∈ S := (mem_filter.mp haB).1
    have h : bl a ∈ neighborLabels b := mem_image_of_mem bl ((nbr_spec G).mpr ⟨haS, edge.symm⟩)
    rw [slot_eq hb hbB] at h
    rcases (show bl a = (branchPair i).1 ∨ bl a = (branchPair i).2 by simpa [i] using h) with e | e
    · refine ⟨3*i.val+1, by have := i.isLt; omega, Or.inl ?_⟩
      simpa [fhigh haB, flow hbB, e, i] using templateEdge_at i 1
    · refine ⟨3*i.val+2, by have := i.isLt; omega, Or.inr ?_⟩
      simpa [fhigh haB, flow hbB, e, i] using templateEdge_at i 2
  have support (x y : Fin 10) (edge : H.Adj x y) : ∃ j < 18,
      templateEdge j = (x,y) ∨ templateEdge j = (y,x) := by
    obtain ⟨a,ha,b,hb,rfl,rfl,adj⟩ := edge
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
    · have neq : label a ≠ label b := fun h => (G.ne_of_adj adj) (label_inj ha hb h)
      rcases lt_or_gt_of_ne neq with lt | lt
      · obtain ⟨i, e⟩ := ordered_branch_pair _ _ (small haB) (small hbB) lt
        refine ⟨3*i.val, by have := i.isLt; omega, Or.inl ?_⟩
        simpa [e] using templateEdge_at i 0
      · obtain ⟨i, e⟩ := ordered_branch_pair _ _ (small hbB) (small haB) lt
        refine ⟨3*i.val, by have := i.isLt; omega, Or.inr ?_⟩
        simpa [e] using templateEdge_at i 0
    · exact support_high_low haB hb hbB adj
    · obtain ⟨j,hj,h⟩ := support_high_low hbB ha haB adj.symm
      exact ⟨j,hj,h.symm⟩
    · exact (independent a ha b hb (low ha haB) (low hb hbB) adj).elim
  exact pull_mapped label label_inj (good_template_by_edges H sync support)

private theorem good_small_branch (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hb : (branches G S).card ≤ 4) : Good G S := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing G S with
  | h n ih =>
    by_contra hn
    obtain ⟨deg, indep, noTwins⟩ := core_of_obstruction n hb
      (fun T lt H _ hbound => ih T.card lt H T hbound rfl) hn
    exact hn (good_core hb deg indep noTwins)

theorem target : OMA.R_erdos_167_R2.H1 := by
  intro V _ _ G v _hasNeighbor _codegree high
  classical
  apply from_neighbors
  apply good_small_branch
  have eq : ((branches G (G.neighborFinset v) : Finset V) : Set V) =
      {w : V | G.Adj v w ∧ 3 ≤ (G.commonNeighbors v w).ncard} := by
    ext w
    simp [branches, nbr_link_card]
  rw [← eq, Set.ncard_coe_finset] at high
  exact high

end OMA.Erdos167Wke

theorem OMA.solution : OMA.R_erdos_167_R2.H1 :=
  OMA.Erdos167Wke.target
