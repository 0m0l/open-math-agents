import OMAReductions.R_Erdos64_erdos_64_R1_H1_R3
import Mathlib
-- Adapted from the merged proof proofs/Erdos64.erdos_64.R1.H1.R4.H1.lean; see that file for its original credits.

/-!
# Parity descent selection of an independent-set-expanding cubic obstruction for Erdős Problem 64

Proves `OMA.R_Erdos64_erdos_64_R1_H1_R3.H1`: given any finite nonempty cubic graph without a
dyadic cycle (length `2^k` with `k ≥ 2`), selecting a minimum-order cubic counterexample `K`
on `Fin n` yields a nonempty cubic dyadic-cycle-free graph in which every independent set `A`
of size at least `2` satisfies `|A| + 3 ≤ |T|` for every superset `T` of `N(A)`.

Proof overview:
1. Transport `G` along `Fintype.equivFin V` and choose a minimum-order nonempty cubic
   dyadic-cycle-free graph `K : SimpleGraph (Fin n)` via `Nat.find`.
2. Parity descent on the binary adjacency syndrome (`Erdos64Descent.bipartite_of_smaller`)
   rules out `K.IsBipartite`.
3. Double-counting edges between any independent set `A` and `N = N(A)` gives `2 * |A| ≤ n`,
   and equality `2 * |A| = n` forces `K` to be bipartite with parts `A` and `N`, contradiction;
   hence `2 * |A| < n`.
4. Quotient-coloring parity descent (`Erdos64Expansion.independent_expansion_of_smaller_cubic`)
   then gives `|A| + 3 ≤ |N| ≤ |T|`.

Attribution: The parity-descent, bridge-completion, and independent-set expansion sections
(`Erdos64HighVertices`, `Erdos64Parity`, `Erdos64Syndrome`, `Erdos64Double`,
`Erdos64Bipartition`, `Erdos64Descent`, `Erdos64Expansion`) are adapted from the merged
Apache-2.0 reduction `reductions/Erdos64.erdos_64.R5.lean` (credit: `@edjez`, building on
Ducoffe–Dumitru, arXiv:2609.28594, and `@mrnavrc`).
-/

-- Credit: @longvvy

namespace Erdos64HighVertices

open SimpleGraph Finset
open scoped Classical

/-- A finite ring of distinct vertices gives a copy of the corresponding cycle. -/
theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

/-- Four cyclically adjacent vertices with distinct opposite pairs form a square. -/
theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have cut := cycle_of_ring G [a,b,c,d] (by simp)
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab,bc,cd]) (by simpa using da)
  exact cut


end Erdos64HighVertices

namespace Erdos64Parity

open SimpleGraph Finset
open scoped Classical

universe u v w

open Erdos64HighVertices (cycle_of_ring square_of_four)

/-- Interleave two disjoint injective cyclic vertex sequences to lift a cycle. -/
theorem interleave_cycle {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    [NeZero m] (front back : Fin m → V)
    (front_inj : Function.Injective front) (back_inj : Function.Injective back)
    (apart : ∀ i j, front i ≠ back j)
    (first : ∀ i, G.Adj (front i) (back i))
    (second : ∀ i, G.Adj (back i) (front (i + 1))) : cycleGraph (2 * m) ⊑ G := by
  let seq : ℕ → V := fun j =>
    let idx : Fin m := ⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩
    if j % 2 = 0 then front idx else back idx
  let L : List V := (List.range (2 * m)).map seq
  have hL_len : L.length = 2 * m := by simp [L]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [seq] at hab
    split_ifs at hab with h1 h2
    · have hidx := front_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
    · exact (apart _ _ hab).elim
    · exact (apart _ _ hab.symm).elim
    · have hidx := back_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
  have hL_chain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hj' : j + 1 < 2 * m := by simpa [L] using hj
    simp only [L, List.getElem_map, List.getElem_range]
    by_cases heven : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 := by omega
      simp only [seq, heven, ↓reduceIte, hodd, hdiv]
      exact first _
    · have hnext : (j + 1) % 2 = 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
      have hlt1 : j / 2 < m := by omega
      have hlt2 : j / 2 + 1 < m := by omega
      have hidx_eq : (⟨(j / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          (⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
          Nat.mod_eq_of_lt (show 1 < m by omega)]
      simp only [seq, heven, ↓reduceIte, hnext, hdiv, hidx_eq]
      exact second _
  have hL_close : ∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h) := by
    intro h
    have hlast : L.getLast h = seq (2 * m - 1) := by rw [List.getLast_eq_getElem]; simp [L]
    have hhead : L.head h = seq 0 := by rw [List.head_eq_getElem]; simp [L]
    rw [hlast, hhead]
    have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
    have hidx0 : (⟨0, by omega⟩ : Fin m) =
        (⟨(m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show m - 1 < m by omega),
        Nat.mod_eq_of_lt (show 1 < m by omega), show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [seq, hodd, ↓reduceIte, hdiv, Nat.zero_div, Nat.zero_mod]
    rw [hidx0]
    exact second _
  have hcyc := cycle_of_ring G L (by omega) hL_nodup hL_chain hL_close
  exact hL_len ▸ hcyc

/-- Contract the right vertices assigned a pair of selected left neighbors.
Distinct right vertices cannot supply a parallel pair in a square-free graph. -/
theorem contract_pairs {L : Type u} {R : Type v} {V : Type w} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r)
    (inc : ∀ l r, rel l r → G.Adj (front l) (back r))
    (no4 : ¬ cycleGraph 4 ⊑ G)
    (S : Finset L) (pairs : R → Finset L)
    (included : ∀ r, pairs r ⊆ S.filter (fun l => rel l r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2) :
    ∃ Q : SimpleGraph S,
      (∀ a : S, Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ G) := by
  classical
  have unique_pair {a b : L} {r t : R} (hab : a ≠ b) (ar : a ∈ pairs r) (br : b ∈ pairs r)
      (at' : a ∈ pairs t) (bt : b ∈ pairs t) : r = t := by
    by_contra! ne
    exact no4 (square_of_four
      (inc a r (mem_filter.mp (included r ar)).2)
      (inc b r (mem_filter.mp (included r br)).2).symm
      (inc b t (mem_filter.mp (included t bt)).2)
      (inc a t (mem_filter.mp (included t at')).2).symm
      (fun e => hab (front.injective e)) (fun e => ne (back.injective e)))
  let Q : SimpleGraph S := {
    Adj := fun a b => a ≠ b ∧ ∃ r, a.val ∈ pairs r ∧ b.val ∈ pairs r
    symm := ⟨fun _ _ ⟨h, r, ha, hb⟩ => ⟨h.symm, r, hb, ha⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  let : DecidableRel Q.Adj := fun _ _ => Classical.propDecidable _
  have other (a : S) (r : R) (ar : a.val ∈ pairs r) :
      ∃! b : S, b ≠ a ∧ b.val ∈ pairs r := by
    have cardRest : ((pairs r).erase a.val).card = 1 := by
      rw [card_erase_of_mem ar, pairSize r ⟨a.val, ar⟩]
    obtain ⟨b, hb⟩ := card_eq_one.mp cardRest
    have bmem : b ∈ (pairs r).erase a.val := by rw [hb]; simp
    obtain ⟨bne, br⟩ := mem_erase.mp bmem
    have bS := (mem_filter.mp (included r br)).1
    refine ⟨⟨b, bS⟩, ⟨fun h => bne (congrArg Subtype.val h), br⟩, ?_⟩
    intro c ⟨cne, cr⟩
    have cMem : c.val ∈ (pairs r).erase a.val :=
      mem_erase.mpr ⟨fun h => cne (Subtype.ext h), cr⟩
    exact Subtype.ext (by simpa only [hb, mem_singleton] using cMem)
  have degree (a : S) : Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card := by
    rw [← Q.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij
      (fun r hr => (other a r (mem_filter.mp hr).2).choose) ?_ ?_ ?_
    · intro r hr
      have spec := (other a r (mem_filter.mp hr).2).choose_spec.1
      exact (Q.mem_neighborFinset ..).mpr ⟨spec.1.symm, r, (mem_filter.mp hr).2, spec.2⟩
    · intro r hr t ht same
      have h1 := (other a r (mem_filter.mp hr).2).choose_spec.1
      have h2 := (other a t (mem_filter.mp ht).2).choose_spec.1
      exact unique_pair (fun h => h1.1 (Subtype.ext h.symm))
        (mem_filter.mp hr).2 h1.2 (mem_filter.mp ht).2 (same ▸ h2.2)
    · intro b hb
      obtain ⟨ne, r, ar, br⟩ := (Q.mem_neighborFinset ..).mp hb
      let hr : r ∈ univ.filter (fun t => a.val ∈ pairs t) := mem_filter.mpr ⟨mem_univ _, ar⟩
      exact ⟨r, hr, (other a r ar).unique (other a r ar).choose_spec.1 ⟨ne.symm, br⟩⟩
  refine ⟨Q, degree, ?_⟩
  intro m hm hc
  obtain ⟨c⟩ := hc
  let : NeZero m := ⟨by omega⟩
  have step (i : Fin m) : Q.Adj (c i) (c (i + 1)) := by
    apply c.toHom.map_rel'
    apply cycleGraph_adj'.mpr
    right
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
  choose mid hfirst hsecond using fun i => (step i).2
  have midInj : Function.Injective mid := by
    intro i j e
    have ar : (c i).val ∈ pairs (mid j) := e ▸ hfirst i
    have br : (c (i+1)).val ∈ pairs (mid j) := e ▸ hsecond i
    have contains (x : S) (hx : x.val ∈ pairs (mid j)) :
        x = c i ∨ x = c (i+1) := by
      by_cases eq : x = c i
      · exact Or.inl eq
      · exact Or.inr ((other (c i) (mid j) ar).unique ⟨eq, hx⟩ ⟨(step i).ne.symm, br⟩)
    rcases contains (c j) (hfirst j) with e1 | e1
    · exact (c.injective e1).symm
    · have jnext : j = i + 1 := c.injective e1
      rcases contains (c (j+1)) (hsecond j) with e2 | e2
      · have e3 : j + 1 = i := c.injective e2
        have twozero : (1 : Fin m) + 1 = 0 := add_left_cancel
          (show i + (1 + 1) = i + 0 by rw [← add_assoc, ← jnext, e3, add_zero])
        have val : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val twozero
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 1 + 1 < m by omega)] at val
        omega
      · have e3 : j + 1 = i + 1 := c.injective e2
        exact (add_right_cancel e3).symm
  exact interleave_cycle G hm (fun i => front (c i).val) (fun i => back (mid i))
    (fun _ _ eq => c.injective (Subtype.ext (front.injective eq)))
    (fun _ _ eq => midInj (back.injective eq))
    (fun i j => apart (c i).val (mid j))
    (fun i => inc _ _ (mem_filter.mp (included (mid i) (hfirst i))).2)
    (fun i => (inc _ _ (mem_filter.mp (included (mid i) (hsecond i))).2).symm)

/-- A nonempty set of at most three elements and even cardinality has cardinality two. -/
theorem card_two_of_even {L : Type*} (S : Finset L) (ne : S.Nonempty) (le : S.card ≤ 3)
    (even : Even S.card) : S.card = 2 := by
  have pos := card_pos.mpr ne
  obtain ⟨d, hd⟩ := even
  omega

/-- A minimum-order cubic counterexample cannot contain a nonempty even
incidence set on one side of a cubic bipartite representation. -/
theorem even_incidence_eq_empty {L : Type u} {R : Type v} {V : Type w} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r)
    (inc : ∀ l r, rel l r → G.Adj (front l) (back r))
    (left : ∀ l, (univ.filter (rel l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => rel l r)).card = 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card (L ⊕ R) → Nonempty W → (∀ v, Q.degree v = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q)
    (S : Finset L) (even : ∀ r, Even ((S.filter (fun l => rel l r)).card)) : S = ∅ := by
  classical
  by_contra! nonemptyS
  let hits (r : R) := S.filter (fun l => rel l r)
  have two (r : R) (h : (hits r).Nonempty) : (hits r).card = 2 := by
    have bound : (hits r).card ≤ 3 := (card_le_card (filter_subset_filter _ (subset_univ S))).trans
      (right r).le
    exact card_two_of_even _ h bound (even r)
  obtain ⟨Q, count, lift⟩ :=
    contract_pairs rel G front back apart inc (bad 2 (by decide)) S hits (fun _ => Subset.rfl) two
  have degree (a : S) : Q.degree a = 3 := by
    rw [count, ← left a.val]
    congr 1
    ext r
    simp [hits, a.property]
  have size : Fintype.card S < Fintype.card (L ⊕ R) := by
    obtain ⟨u, hu⟩ := nonemptyS
    have oneR : Nonempty R := by
      obtain ⟨r, _⟩ := card_pos.mp (show 0 < (univ.filter (rel u)).card by rw [left]; decide)
      exact ⟨r⟩
    have bound := Fintype.card_le_of_injective (fun x : S => x.val) Subtype.val_injective
    rw [Fintype.card_sum]
    have pos := Fintype.card_pos_iff.mpr oneR
    omega
  obtain ⟨k, hk, c⟩ := smaller S Q size ⟨⟨nonemptyS.choose, nonemptyS.choose_spec⟩⟩ degree
  have hm : 3 ≤ 2 ^ k := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  apply bad (k + 1) (by omega)
  rw [pow_succ, Nat.mul_comm]
  exact lift _ hm c

/-- A singleton odd syndrome contracts to a graph with exactly one degree-two
vertex. The exceptional right vertex loses one incident edge before contraction. -/
theorem contract_singleton_syndrome {L : Type u} {R : Type v} {V : Type w} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r)
    (inc : ∀ l r, rel l r → G.Adj (front l) (back r))
    (left : ∀ l, (univ.filter (rel l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => rel l r)).card = 3)
    (no4 : ¬ cycleGraph 4 ⊑ G)
    (S : Finset L) (r₀ : R) (odd : Odd ((S.filter (fun l => rel l r₀)).card))
    (even : ∀ r ≠ r₀, Even ((S.filter (fun l => rel l r)).card)) :
    ∃ (z : S) (Q : SimpleGraph S),
      Q.degree z = 2 ∧ (∀ x, x ≠ z → Q.degree x = 3) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ G) := by
  classical
  let hits (r : R) := S.filter (fun l => rel l r)
  have bound (r : R) : (hits r).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (right r).le
  have oddSize : 0 < (hits r₀).card ∧ ((hits r₀).card = 1 ∨ (hits r₀).card = 3) := by
    obtain ⟨k, hk⟩ := odd
    change (hits r₀).card = 2 * k + 1 at hk
    have h := bound r₀
    omega
  obtain ⟨w, hw⟩ := card_pos.mp oddSize.1
  let z : S := ⟨w, (mem_filter.mp hw).1⟩
  let pairs (r : R) := if r = r₀ then (hits r).erase w else hits r
  have included (r : R) : pairs r ⊆ hits r := by
    by_cases h : r = r₀
    · simpa only [pairs, if_pos h] using (erase_subset w (hits r))
    · simp [pairs, h]
  have pairSize (r : R) (hn : (pairs r).Nonempty) : (pairs r).card = 2 := by
    by_cases h : r = r₀
    · subst r
      have hp := card_pos.mpr hn
      simp only [pairs, if_pos rfl, card_erase_of_mem hw] at hp ⊢
      have h := oddSize.2
      omega
    · have ne : (hits r).Nonempty := by simpa only [pairs, if_neg h] using hn
      simpa only [pairs, if_neg h] using card_two_of_even _ ne (bound r) (even r h)
  obtain ⟨Q, count, lift⟩ :=
    contract_pairs rel G front back apart inc no4 S pairs included pairSize
  have pair_mem (x : S) (r : R) :
      x.val ∈ pairs r ↔ rel x.val r ∧ (r ≠ r₀ ∨ x.val ≠ w) := by
    by_cases h : r = r₀ <;> simp [pairs, hits, h, x.property, and_comm]
  have countedRoot : univ.filter (fun r => z.val ∈ pairs r) =
      (univ.filter (rel w)).erase r₀ := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_erase, pair_mem]
    simp [z, and_comm]
  refine ⟨z, Q, ?_, ?_, lift⟩
  · rw [count, countedRoot, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩), left]
  · intro x hx
    have ne : x.val ≠ w := fun h => hx (Subtype.ext h)
    have counted : univ.filter (fun r => x.val ∈ pairs r) = univ.filter (rel x.val) := by
      ext r
      simp [pair_mem, ne]
    rw [count, counted, left]

end Erdos64Parity

namespace Erdos64Syndrome

open Finset
open scoped symmDiff

variable {L R : Type*}

private theorem filter_symmDiff [DecidableEq L] (p : L → Prop) [DecidablePred p] (S T : Finset L) :
    (S ∆ T).filter p = (S.filter p) ∆ (T.filter p) := by
  ext l
  simp only [mem_filter, mem_symmDiff]
  tauto

private theorem card_symmDiff_add_twice_inter [DecidableEq L] (S T : Finset L) :
    (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have h := Finset.card_union_add_card_inter S T
  have hd : (S ∆ T).card + (S ∩ T).card = (S ∪ T).card := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left.trans Finset.subset_union_left)
  omega

/-- Symmetric difference on the left gives symmetric difference of the parity syndromes. -/
theorem syndrome_symmDiff [Fintype R] [DecidableEq L] [DecidableEq R]
    (a : L → R → Prop) [DecidableRel a] (S T : Finset L) :
    let syndrome (U : Finset L) : Finset R :=
      univ.filter (fun r => Odd ((U.filter (fun l => a l r)).card))
    syndrome (S ∆ T) = syndrome S ∆ syndrome T := by
  intro syndrome
  ext r
  have h := card_symmDiff_add_twice_inter (S.filter (fun l => a l r)) (T.filter (fun l => a l r))
  simp only [syndrome, mem_filter, mem_univ, true_and, mem_symmDiff, filter_symmDiff, Nat.odd_iff]
  omega

/-- For a finite balanced incidence relation of right degree three, some nonempty proper
selection of left vertices has at most one odd right neighborhood. -/
theorem exists_subset_odd_card_le_one {L R : Type*} [Fintype L] [Fintype R] [Nonempty R]
    (a : L → R → Prop) [DecidableRel a] (hcard : Fintype.card L = Fintype.card R)
    (hright : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card = 3) :
    ∃ S : Finset L, S.Nonempty ∧ S ≠ univ ∧
      ((univ : Finset R).filter (fun r => Odd ((S.filter (fun l => a l r)).card))).card ≤ 1 := by
  classical
  let syndrome (U : Finset L) : Finset R :=
      univ.filter (fun r => Odd ((U.filter (fun l => a l r)).card))
  have hzero : syndrome ∅ = ∅ := by simp [syndrome]
  have hall : syndrome univ = univ := by
    have hodd : Odd (3 : ℕ) := by decide
    simp [syndrome, hright, hodd]
  obtain ⟨r⟩ := ‹Nonempty R›
  have hsize : 3 ≤ Fintype.card R := by
    simpa only [hright, card_univ, hcard] using
      (Finset.card_filter_le (univ : Finset L) (fun l => a l r))
  by_cases hinj : Function.Injective (syndrome)
  · have hcards : Fintype.card (Finset L) = Fintype.card (Finset R) := by
      simp only [Fintype.card_finset, hcard]
    have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcards⟩).2
    obtain ⟨S, hS⟩ := hsurj {r}
    have hScard : (syndrome S).card = 1 := by simp [hS]
    refine ⟨S, Finset.nonempty_iff_ne_empty.mpr ?_, ?_, hScard.le⟩
    · intro hs
      rw [hs, hzero, card_empty] at hScard
      omega
    · intro hs
      rw [hs, hall, card_univ] at hScard
      omega
  · obtain ⟨S, T, he, hne⟩ := Function.not_injective_iff.mp hinj
    have hST : syndrome (S ∆ T) = ∅ := by
      have hadd := syndrome_symmDiff a S T
      change syndrome (S ∆ T) = syndrome S ∆ syndrome T at hadd
      rw [hadd, he, Finset.symmDiff_eq_empty]
    have hSTcard : (syndrome (S ∆ T)).card = 0 := by simp [hST]
    refine ⟨S ∆ T, Finset.symmDiff_nonempty.mpr hne, ?_, hSTcard.le.trans (by decide)⟩
    intro hs
    rw [hs, hall, card_univ] at hSTcard
    omega

end Erdos64Syndrome

/- Join two copies of a cubic graph with one degree-two vertex across a bridge.
The projection of cycles follows the bridge-doubling argument in the merged
Erdos64.erdos_64.R3.H2.R1.H1.R2.H1.R1 reduction. -/
namespace Erdos64Double
open SimpleGraph Finset

open Classical in
theorem complete_defect {V : Type*} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (a : V) (da : G'.degree a=2)
    (other : ∀ v, v ≠ a → G'.degree v=3) :
    ∃ H : SimpleGraph (V ⊕ V), (∀ x, H.degree x=3) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ G' := by
  classical
  let H : SimpleGraph (V ⊕ V) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G'.Adj u v
        | Sum.inr u, Sum.inr v => G'.Adj u v
        | Sum.inl u, Sum.inr v => u = a ∧ v = a
        | Sum.inr u, Sum.inl v => u = a ∧ v = a
      symm := ⟨by
        intro x y h
        cases x <;> cases y <;> simp_all [G'.adj_comm]⟩
      loopless := ⟨by
        intro x
        cases x <;> exact G'.loopless.irrefl _⟩ }

  refine ⟨H, ?_, ?_⟩
  · intro x
    have side (u : V) : H.neighborFinset (Sum.inl u) =
        (G'.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (if u=a then {Sum.inr a} else ∅) := by
      ext y
      cases y with
      | inl v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H]
      | inr v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H, eq_comm]
    have side' (u : V) : H.neighborFinset (Sum.inr u) =
        (G'.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ ∪
          (if u=a then {Sum.inl a} else ∅) := by
      ext y
      cases y with
      | inr v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H]
      | inl v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H, eq_comm]
    rw [←card_neighborFinset_eq_degree]
    cases x with
    | inl u =>
      rw [side]
      by_cases h : u=a
      · subst u; simp [da]
      · simp [h,other u h]
    | inr u =>
      rw [side']
      by_cases h : u=a
      · subst u; simp [da]
      · simp [h,other u h]
  intro m hm found
  obtain ⟨x,c,hc,hlen⟩ := (cycleGraph_isContained_iff hm).mp found
  apply (cycleGraph_isContained_iff hm).mpr
  have hside : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges → y.isLeft = z.isLeft := by
    intro y z w
    induction w with
    | nil => intro _; rfl
    | @cons y1 y2 y3 h12 q ih =>
      intro hno
      have hne : s(y1, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      have hstep : y1.isLeft = y2.isLeft := by
        cases y1 with
        | inl u1 =>
          cases y2 with
          | inl u2 => rfl
          | inr u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne rfl).elim
        | inr u1 =>
          cases y2 with
          | inl u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne Sym2.eq_swap).elim
          | inr u2 => rfl
      exact hstep.trans (ih hnoq)

  have hb : H.IsBridge s(Sum.inl a,Sum.inr a) := by
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro w
    by_contra nh
    have eq := hside w nh
    simp at eq
  have hno_bridge := hb.notMem_edges_of_isCycle hc
  have hliftL : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inl u → z = Sum.inl v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inl = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inl_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inl u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
      | inr u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne rfl).elim
  have hliftR : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inr u → z = Sum.inr v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inr = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inr_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inr u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne Sym2.eq_swap).elim
      | inr u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
  have hcyc_of_map : ∀ {u : V} (f : V → V ⊕ V) (d : G'.Walk u u),
      d.length = c.length → d.support.map f = c.support → d.IsCycle := by
    intro u f d dlen dsupp
    have h3 : 3 ≤ d.length := dlen ▸ hc.three_le_length
    have hnodup : d.support.tail.Nodup := by
      have htail : d.support.tail.map f = c.support.tail := by
        rw [List.map_tail, dsupp]
      exact List.Nodup.of_map f (htail ▸ hc.support_nodup)
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, h3⟩
    cases d with
    | nil => simp at h3
    | cons _ p =>
      rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr ((Walk.isPath_def (p := p)).mpr (by simpa [Walk.support_cons] using hnodup))
  cases x with
  | inl u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftL c hno_bridge u u rfl rfl
    exact ⟨u, d, hcyc_of_map Sum.inl d dlen dsupp, dlen.trans hlen⟩
  | inr u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftR c hno_bridge u u rfl rfl
    exact ⟨u, d, hcyc_of_map Sum.inr d dlen dsupp, dlen.trans hlen⟩


end Erdos64Double

namespace Erdos64Bipartition

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

private theorem card_filter_eq_degree [Fintype V] [DecidableRel G.Adj] (v : V)
    (p : V → Prop) [DecidablePred p] (h : ∀ w, G.Adj v w → p w) :
    ((univ : Finset {w : V // p w}).filter (fun w => G.Adj v w.val)).card = G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro w hw
    exact (G.mem_neighborFinset v _).mpr (Finset.mem_filter.mp hw).2
  · intro w hw
    have hw' := (G.mem_neighborFinset v _).mp hw
    exact ⟨⟨w, h w hw'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩, rfl⟩

/-- The two color classes of a finite nonempty cubic bipartite graph have the same size,
and each vertex has exactly three neighbors in the opposite class. -/
theorem exists_cubic_color_classes [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hb : G.IsBipartite) (hc : G.IsRegularOfDegree 3) :
    ∃ C : G.Coloring Bool,
      let L := {v : V // C v = false}
      let R := {v : V // C v ≠ false}
      Nonempty R ∧ Fintype.card L = Fintype.card R ∧ Fintype.card V = 2 * Fintype.card L ∧
      (∀ l : L, ((univ : Finset R).filter (fun r => G.Adj l.val r.val)).card = 3) ∧
      (∀ r : R, ((univ : Finset L).filter (fun l => G.Adj l.val r.val)).card = 3) := by
  let C : G.Coloring Bool := hb.toColoring (by simp)
  let L := {v : V // C v = false}
  let R := {v : V // C v ≠ false}
  have hleft (l : L) : ((univ : Finset R).filter (fun r => G.Adj l.val r.val)).card = 3 := by
    refine (card_filter_eq_degree l.val (fun w => C w ≠ false) ?_).trans (hc l.val)
    intro w hw he
    exact C.valid hw (l.prop.trans he.symm)
  have hright (r : R) : ((univ : Finset L).filter (fun l => G.Adj l.val r.val)).card = 3 := by
    have heq : (univ : Finset L).filter (fun l => G.Adj l.val r.val) =
        univ.filter (fun l => G.Adj r.val l.val) := by
      ext l
      simp only [mem_filter, mem_univ, true_and]
      exact G.adj_comm l.val r.val
    rw [heq]
    refine (card_filter_eq_degree r.val (fun w => C w = false) ?_).trans (hc r.val)
    intro w hw
    by_contra he
    exact C.valid hw ((Bool.eq_true_of_not_eq_false r.prop).trans (Bool.eq_true_of_not_eq_false he).symm)
  have hcard := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (l : L) (r : R) => G.Adj l.val r.val) (s := (univ : Finset L)) (t := (univ : Finset R))
  have hcard' : Fintype.card L * 3 = Fintype.card R * 3 := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, hleft, hright] using hcard
  have heq : Fintype.card L = Fintype.card R := by omega
  have hv : Fintype.card L + Fintype.card R = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun v : V => C v = false))
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hR : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have ht : Fintype.card V = 2 * Fintype.card L := by omega
  exact ⟨C, hR, heq, ht, hleft, hright⟩

end Erdos64Bipartition

/- A smallest cubic counterexample to Erdős–Gyárfás cannot be bipartite.
Even incidences contract into a cubic graph on the selected side; a single
odd incidence produces one defect, repaired by a bridge between two copies.
Every cycle in the smaller cubic graph gives a dyadic cycle in the original
when its length is dyadic. -/
namespace Erdos64Descent
open Finset SimpleGraph Erdos64Bipartition Erdos64Parity

open Classical in
theorem bipartite_of_smaller {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 3) (bip : G.IsBipartite)
    (smaller : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → Nonempty W → (∀ v, Q.degree v = 3) →
        ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨C, nonemptyR, equalCards, cardVertices, leftDegree, rightDegree⟩ :=
    exists_cubic_color_classes bip regular
  let L := {v : V // C v = false}
  let R := {v : V // C v ≠ false}
  let a : L → R → Prop := fun l r => G.Adj l.val r.val
  let := nonemptyR
  let front : L ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let back : R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have apart (l : L) (r : R) : front l ≠ back r := by
    intro eq
    change l.val = r.val at eq
    exact r.property (eq ▸ l.property)
  have inc (l : L) (r : R) : a l r → G.Adj (front l) (back r) := id
  change Fintype.card L = Fintype.card R at equalCards
  change Fintype.card V = 2 * Fintype.card L at cardVertices
  have card : Fintype.card (L ⊕ R) = Fintype.card V := by
    calc
      _ = Fintype.card L + Fintype.card R := Fintype.card_sum
      _ = 2 * Fintype.card L := by rw [← equalCards, two_mul]
      _ = _ := cardVertices.symm
  by_contra bad
  have noDyadic (k : ℕ) (hk : 2 ≤ k) : ¬ cycleGraph (2 ^ k) ⊑ G :=
    fun h => bad ⟨k, hk, h⟩
  obtain ⟨S,positive,proper,atMost⟩ :=
    Erdos64Syndrome.exists_subset_odd_card_le_one a equalCards rightDegree
  let odds := (univ : Finset R).filter (fun r => Odd ((S.filter (fun l => a l r)).card))
  change odds.card ≤ 1 at atMost
  by_cases empty : odds = ∅
  · have allEven (r : R) : Even ((S.filter (fun l => a l r)).card) := by
      apply Nat.not_odd_iff_even.mp
      intro odd
      have mem : r ∈ odds := Finset.mem_filter.mpr ⟨mem_univ r,odd⟩
      simp [empty] at mem
    have e := even_incidence_eq_empty a G front back apart inc leftDegree rightDegree noDyadic
      (fun W _ Q _ h ne regular => smaller W Q (card ▸ h) ne regular) S allEven
    exact positive.ne_empty e
  obtain ⟨r,hr⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have rest (z : R) (different : z ≠ r) : Even ((S.filter (fun l => a l z)).card) := by
    apply Nat.not_odd_iff_even.mp
    intro odd
    have hz : z ∈ odds := Finset.mem_filter.mpr ⟨mem_univ z,odd⟩
    exact different ((Finset.card_le_one.mp atMost) z hz r hr)
  obtain ⟨z,Q,degree,other,carry⟩ := contract_singleton_syndrome a G front back apart inc leftDegree rightDegree
    (noDyadic 2 (by decide)) S r (Finset.mem_filter.mp hr).2 rest
  obtain ⟨H,reg,lift⟩ := Erdos64Double.complete_defect Q z degree other
  have lessS : S.card < Fintype.card L := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr proper)
  have less : Fintype.card (S ⊕ S) < Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_coe, cardVertices]
    omega
  obtain ⟨k,hk,hcycle⟩ := smaller (S ⊕ S) H less ⟨Sum.inl z⟩ reg
  have hk3 : 3 ≤ 2^k := by calc
    3 ≤ 2^2 := by decide
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have bigger := carry (2^k) hk3 (lift (2^k) hk3 hcycle)
  have poweq : 2^(k+1) = 2*2^k := by ring
  exact noDyadic (k+1) (by omega) (poweq ▸ bigger)

end Erdos64Descent

namespace Erdos64Expansion
open SimpleGraph Finset Erdos64Parity
open scoped Classical
universe u

theorem independent_expansion_of_smaller_cubic {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → Nonempty W → (∀ w, Q.degree w = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q)
    (S : Finset V) (indep : G.IsIndepSet (S : Set V)) (two : 2 ≤ S.card)
    (half : 2 * S.card < Fintype.card V) : S.card + 3 ≤ (S.biUnion (fun v => G.neighborFinset v)).card := by
  classical
  let incidenceGraph {L R : Type u} (rel : L → R → Prop) : SimpleGraph (L ⊕ R) := {
    Adj
      | .inl l, .inr r => rel l r
      | .inr r, .inl l => rel l r
      | _, _ => False
    symm := ⟨fun x y => by cases x <;> cases y <;> exact id⟩
    loopless := ⟨fun x => by cases x <;> exact id⟩ }

  let syndrome {L R : Type u} [Fintype R] (a : L → R → Prop) [DecidableRel a] (S : Finset L) : Finset R :=
    univ.filter (fun r => Odd ((S.filter (fun l => a l r)).card))

  let addLeaves {A B D : Type u} (b : A → B → Prop) (owner : D → A)
      (x : A) : B ⊕ D → Prop := Sum.elim (b x) (fun d => x = owner d)

  let CubicWitness (limit : ℕ) : Prop :=
    ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      Nonempty W ∧ Fintype.card W ≤ limit ∧ (∀ x, Q.degree x = 3) ∧
        (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q)

  -- An injective incidence map which hits no singleton has a two-dimensional quotient.
  have binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
    decide +revert

  have self_add_zero {Q : Type u} [AddCommGroup Q] [Module (ZMod 2) Q] (x : Q) :
      x + x = 0 := by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

  have triple_injective {R Q : Type u} [AddCommGroup Q] [Module (ZMod 2) Q]
      (N : Finset R) (hN : N.card = 3) (v : R → Q) (hnz : ∀ r, v r ≠ 0)
      (hzero : ∑ r ∈ N, v r = 0) : Set.InjOn v (N : Set R) := by
    classical
    intro r hr s hs eq
    by_contra ne
    have hcard : ((N.erase r).erase s).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, hs⟩), card_erase_of_mem hr, hN]
    obtain ⟨t, ht⟩ := card_eq_one.mp hcard
    have h1 := sum_erase_add N v hr
    have h2 := sum_erase_add (N.erase r) v (mem_erase.mpr ⟨Ne.symm ne, hs⟩)
    rw [ht, sum_singleton] at h2
    rw [← h2, hzero, eq, add_assoc, self_add_zero, add_zero] at h1
    exact hnz t h1

  have small_syndrome_or_rainbow {L R : Type u} [Fintype L] [Fintype R]
      (a : L → R → Prop) [DecidableRel a]
      (hleft : ∀ l, ((univ : Finset R).filter (a l)).card = 3)
      (hsize : 2 ≤ Fintype.card L) (hcard : Fintype.card R ≤ Fintype.card L + 2) :
      (∃ S : Finset L, S.Nonempty ∧
        (syndrome a S = ∅ ∨ ∃ r, syndrome a S = {r})) ∨
      (∃ color : R → Fin 3, Fintype.card R = Fintype.card L + 2 ∧
        ∀ l i, ∃! r, a l r ∧ color r = i) := by
    classical
    by_cases hsmall : ∃ S : Finset L, S.Nonempty ∧
        (syndrome a S = ∅ ∨ ∃ r, syndrome a S = {r})
    · exact Or.inl hsmall
    right
    let B : (L → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2) :=
      { toFun := fun w r => ∑ l ∈ univ.filter (fun l => a l r), w l
        map_add' := by
          intro w z
          ext r
          simp [Finset.sum_add_distrib]
        map_smul' := by
          intro c w
          ext r
          simp [Finset.mul_sum] }
    let selection (w : L → ZMod 2) : Finset L := univ.filter (fun l => w l ≠ 0)
    have coordinate (w : L → ZMod 2) (r : R) :
        B w r = (((selection w).filter (fun l => a l r)).card : ZMod 2) := by
      change (∑ l ∈ univ.filter (fun l => a l r), w l) = _
      rw [← sum_filter_of_ne (p := fun l => w l ≠ 0) (fun _ _ hn => hn)]
      have filters : (univ.filter (fun l => a l r)).filter (fun l => w l ≠ 0) =
          (selection w).filter (fun l => a l r) := by
        ext l
        simp only [selection, mem_filter, mem_univ, true_and]
        exact and_comm
      rw [filters]
      calc
        _ = ∑ _l ∈ (selection w).filter (fun l => a l r), (1 : ZMod 2) := by
          apply sum_congr rfl
          intro l hl
          exact (binary (w l)).resolve_left (mem_filter.mp (mem_filter.mp hl).1).2
        _ = _ := by simp
    have memSyndrome (w : L → ZMod 2) (r : R) :
        r ∈ syndrome a (selection w) ↔ B w r ≠ 0 := by
      simp only [coordinate, ne_eq, ZMod.natCast_eq_zero_iff,
        syndrome, mem_filter, mem_univ, true_and,
        ← even_iff_two_dvd, Nat.not_even_iff_odd]
    have sel_nonempty (w : L → ZMod 2) (hn : w ≠ 0) : (selection w).Nonempty := by
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hn
      exact ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
    have inj : Function.Injective B := by
      apply (LinearMap.ker_eq_bot).mp
      rw [Submodule.eq_bot_iff]
      intro w hw
      by_contra hn
      apply hsmall
      refine ⟨selection w, sel_nonempty w hn, Or.inl ?_⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact (memSyndrome w r).mp hr
        (congrFun (LinearMap.mem_ker.mp hw) r)
    let E (r : R) : R → ZMod 2 := Pi.single r 1
    let Q := (R → ZMod 2) ⧸ B.range
    let q : (R → ZMod 2) →ₗ[ZMod 2] Q := B.range.mkQ
    let label (r : R) : Q := q (E r)
    have nonzero (r : R) : label r ≠ 0 := by
      intro h
      obtain ⟨w, hw⟩ : E r ∈ B.range := (Submodule.Quotient.mk_eq_zero B.range).mp h
      have hn : w ≠ 0 := by
        intro he
        rw [he, map_zero] at hw
        have hz := congrFun hw r
        simp [E] at hz
      apply hsmall
      refine ⟨selection w, sel_nonempty w hn, Or.inr ⟨r, ?_⟩⟩
      ext s
      rw [memSyndrome, hw, mem_singleton]
      by_cases hs : s = r <;> simp [E, hs]
    let N (l : L) := univ.filter (a l)
    have label_sum (l : L) : ∑ r ∈ N l, label r = 0 := by
      change (∑ r ∈ N l, q (E r)) = 0
      rw [← map_sum]
      have h : ∑ r ∈ N l, E r = B (Pi.single l 1) := by
        ext r
        rw [Finset.sum_apply]
        change (∑ s ∈ N l, E s r) = ∑ j ∈ univ.filter (fun j => a j r), Pi.single l 1 j
        by_cases ha : a l r
        · rw [sum_eq_single r, sum_eq_single l]
          · simp [E]
          · intro j _ hj
            simp [hj]
          · exact fun h => (h (mem_filter.mpr ⟨mem_univ _, ha⟩)).elim
          · intro s _ hs
            simp [E, Ne.symm hs]
          · exact fun h => (h (mem_filter.mpr ⟨mem_univ _, ha⟩)).elim
        · rw [sum_eq_zero, sum_eq_zero]
          · intro j hj
            have ne : j ≠ l := fun he => ha (he ▸ (mem_filter.mp hj).2)
            simp [ne]
          · intro s hs
            have ne : r ≠ s := fun he => ha (he ▸ (mem_filter.mp hs).2)
            simp [E, ne]
      rw [h]
      exact (Submodule.Quotient.mk_eq_zero B.range).mpr ⟨_, rfl⟩
    have injects (l : L) : Set.InjOn label (N l : Set R) :=
      triple_injective (N l) (hleft l) label nonzero (label_sum l)
    let : Finite Q := Finite.of_surjective q B.range.mkQ_surjective
    let : Fintype Q := Fintype.ofFinite Q
    let Qnz := {v : Q // v ≠ 0}
    let colors (l : L) (r : N l) : Qnz := ⟨label r, nonzero r⟩
    have colors_inj (l : L) : Function.Injective (colors l) := by
      intro r s eq
      exact Subtype.ext (injects l r.property s.property (congrArg Subtype.val eq))
    have dimsum := B.range.finrank_quotient_add_finrank
    have dimrange : Module.finrank (ZMod 2) B.range = Fintype.card L := by
      rw [← (LinearEquiv.ofInjective B inj).finrank_eq, Module.finrank_pi]
    rw [dimrange, Module.finrank_pi] at dimsum
    change Module.finrank (ZMod 2) Q + Fintype.card L = Fintype.card R at dimsum
    have dimle : Module.finrank (ZMod 2) Q ≤ 2 := by omega
    have cardQ : Fintype.card Q = 2 ^ Module.finrank (ZMod 2) Q := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Q), ZMod.card 2]
    have cardEq : Fintype.card Qnz = Fintype.card Q - 1 := by
      change Fintype.card {v : Q // ¬ v = 0} = _
      rw [Fintype.card_subtype_compl]
      congr 1
    obtain ⟨l₀⟩ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
    have Ncard (l : L) : (N l).card = 3 := hleft l
    have card3 : 3 ≤ Fintype.card Qnz := by
      simpa only [Fintype.card_coe, Ncard l₀] using
        (Fintype.card_le_of_injective (colors l₀) (colors_inj l₀))
    have card4 : Fintype.card Q ≤ 4 := by
      rw [cardQ]
      exact Nat.pow_le_pow_right (by decide) dimle
    have dim2 : Module.finrank (ZMod 2) Q = 2 := by
      have hlt : Module.finrank (ZMod 2) Q < 2 → Fintype.card Q ≤ 2 := by
        intro hh
        rw [cardQ]
        exact Nat.pow_le_pow_right (by decide) (show Module.finrank (ZMod 2) Q ≤ 1 by omega)
      omega
    have exact3 : Fintype.card Qnz = 3 := by omega
    let c := Fintype.equivFinOfCardEq exact3
    let color (r : R) := c ⟨label r, nonzero r⟩
    refine ⟨color, by omega, ?_⟩
    intro l i
    have surj : Function.Surjective (colors l) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨colors_inj l, by rw [Fintype.card_coe, exact3, Ncard]⟩).2
    obtain ⟨r, hr⟩ := surj (c.symm i)
    refine ⟨r, ⟨(mem_filter.mp r.property).2, ?_⟩, ?_⟩
    · change c (colors l r) = i
      rw [hr, Equiv.apply_symm_apply]
    · intro s hs
      have hcolor : colors l (⟨s, mem_filter.mpr ⟨mem_univ _, hs.1⟩⟩ : N l) = colors l r := by
        apply c.injective
        have hcolor_r : c (colors l r) = i := by rw [hr, Equiv.apply_symm_apply]
        exact hs.2.trans hcolor_r.symm
      exact congrArg Subtype.val (colors_inj l hcolor)

  -- A selection with at most one odd right vertex contracts to a cubic graph,
  -- possibly after doubling across the unique degree defect.
  have cubic_of_small_syndrome {L : Type u} {R : Type u} [Fintype L] [Fintype R] [Nonempty L]
      (rel chosen : L → R → Prop) [DecidableRel rel] [DecidableRel chosen]
      (within : ∀ l r, chosen l r → rel l r)
      (smallSyndrome : ∃ S : Finset L, S.Nonempty ∧ (syndrome chosen S).card ≤ 1)
      (left : ∀ l, (univ.filter (chosen l)).card = 3)
      (right : ∀ r, (univ.filter (fun l => chosen l r)).card ≤ 3)
      (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ incidenceGraph rel) :
      ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
        Nonempty W ∧ Fintype.card W ≤ 2 * Fintype.card L ∧
        (∀ x, Q.degree x = 3) ∧ (∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ Q) := by
    classical
    obtain ⟨S, someS, atMost⟩ := smallSyndrome
    let hits (r : R) := S.filter (fun l => chosen l r)
    have bound (r : R) : (hits r).card ≤ 3 :=
      (card_le_card (filter_subset_filter _ (subset_univ S))).trans (right r)
    have included (r : R) : hits r ⊆ S.filter (fun l => rel l r) := by
      intro l hl
      exact mem_filter.mpr ⟨(mem_filter.mp hl).1, within l r (mem_filter.mp hl).2⟩
    have no4 : ¬ cycleGraph 4 ⊑ incidenceGraph rel := bad 2 (by decide)
    have cardS : Fintype.card S ≤ Fintype.card L :=
      Fintype.card_le_of_injective (fun s : S => s.val) Subtype.val_injective
    have noDyadic {W : Type u} (Q : SimpleGraph W)
        (lift : ∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ incidenceGraph rel)
        (k : ℕ) (hk : 2 ≤ k) (hcycle : cycleGraph (2 ^ k) ⊑ Q) : False := by
      have hm : 3 ≤ 2 ^ k := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
      apply bad (k + 1) (by omega)
      rw [pow_succ, Nat.mul_comm]
      exact lift _ hm hcycle
    by_cases noOdd : syndrome chosen S = ∅
    · have even (r : R) : Even (hits r).card := by
        apply Nat.not_odd_iff_even.mp
        intro odd
        have member : r ∈ syndrome chosen S := mem_filter.mpr ⟨mem_univ _, odd⟩
        rw [noOdd] at member
        exact notMem_empty _ member
      obtain ⟨Q, count, lift⟩ := contract_pairs rel (incidenceGraph rel) ⟨Sum.inl, Sum.inl_injective⟩
        ⟨Sum.inr, Sum.inr_injective⟩ (fun _ _ h => by cases h) (fun _ _ h => h) no4 S hits included
        (fun r h => card_two_of_even _ h (bound r) (even r))
      have degree (x : S) : Q.degree x = 3 := by
        rw [count, ← left x.val]
        congr 1
        ext r
        simp [hits, x.property]
      refine ⟨S, inferInstance, Q, fun _ _ => Classical.propDecidable _, ?_, ?_, degree, noDyadic Q lift⟩
      · exact ⟨⟨someS.choose, someS.choose_spec⟩⟩
      · omega
    · obtain ⟨r₀, hr₀⟩ := nonempty_iff_ne_empty.mpr noOdd
      have odd : Odd (hits r₀).card := (mem_filter.mp hr₀).2
      have even (r : R) (hr : r ≠ r₀) : Even (hits r).card := by
        apply Nat.not_odd_iff_even.mp
        intro h
        have member : r ∈ syndrome chosen S := mem_filter.mpr ⟨mem_univ _, h⟩
        exact hr ((Finset.card_le_one.mp atMost) r member r₀ hr₀)
      have oddSize : 0 < (hits r₀).card ∧ ((hits r₀).card = 1 ∨ (hits r₀).card = 3) := by
        obtain ⟨k, hk⟩ := odd
        have h := bound r₀
        omega
      obtain ⟨w, hw⟩ := card_pos.mp oddSize.1
      let z : S := ⟨w, (mem_filter.mp hw).1⟩
      let pairs (r : R) := if r = r₀ then (hits r).erase w else hits r
      have pairsSubset (r : R) : pairs r ⊆ hits r := by
        by_cases h : r = r₀
        · simpa only [pairs, if_pos h] using (erase_subset w (hits r))
        · simp [pairs, h]
      have pairSize (r : R) (hn : (pairs r).Nonempty) : (pairs r).card = 2 := by
        by_cases h : r = r₀
        · subst r
          have hp := card_pos.mpr hn
          simp only [pairs, if_pos rfl, card_erase_of_mem hw] at hp ⊢
          have h := oddSize.2
          omega
        · have ne : (hits r).Nonempty := by simpa only [pairs, if_neg h] using hn
          simpa only [pairs, if_neg h] using card_two_of_even _ ne (bound r) (even r h)
      obtain ⟨Q, count, lift⟩ := contract_pairs rel (incidenceGraph rel) ⟨Sum.inl, Sum.inl_injective⟩
        ⟨Sum.inr, Sum.inr_injective⟩ (fun _ _ h => by cases h) (fun _ _ h => h) no4 S pairs
        (fun r => (pairsSubset r).trans (included r)) pairSize
      have pair_mem (x : S) (r : R) :
          x.val ∈ pairs r ↔ chosen x.val r ∧ (r ≠ r₀ ∨ x.val ≠ w) := by
        by_cases h : r = r₀ <;> simp [pairs, hits, h, x.property, and_comm]
      have countedRoot : univ.filter (fun r => z.val ∈ pairs r) =
          (univ.filter (chosen w)).erase r₀ := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_erase, pair_mem]
        simp [z, and_comm]
      have rootDegree : Q.degree z = 2 := by
        rw [count, countedRoot, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩),
          left]
      have other (x : S) (hx : x ≠ z) : Q.degree x = 3 := by
        have ne : x.val ≠ w := fun h => hx (Subtype.ext h)
        have counted : univ.filter (fun r => x.val ∈ pairs r) = univ.filter (chosen x.val) := by
          ext r
          simp [pair_mem, ne]
        rw [count, counted, left]
      obtain ⟨H, degree, carry⟩ := Erdos64Double.complete_defect Q z rootDegree other
      refine ⟨S ⊕ S, inferInstance, H, fun _ _ => Classical.propDecidable _, ⟨Sum.inl z⟩, ?_,
        degree, noDyadic H (fun m hm c => lift m hm (carry m hm c))⟩
      rw [Fintype.card_sum]
      omega

  -- Interleave distinct right witnesses to lift every projected cycle.
  have lift_edge_witnesses {X Y Z : Type u} {F : SimpleGraph X} {G : SimpleGraph Z}
      (front : X → Z) (back : Y → Z) (hf : Function.Injective front) (hb : Function.Injective back)
      (apart : ∀ x y, front x ≠ back y) (hit : X → Y → Prop)
      (edge : ∀ {x z}, F.Adj x z → ∃ y, hit x y ∧ hit z y)
      (atMost : ∀ {x z y}, F.Adj x z → hit x y → hit z y → ∀ w, hit w y → w = x ∨ w = z)
      (adj : ∀ x y, hit x y → G.Adj (front x) (back y)) :
      ∀ m, 3 ≤ m → cycleGraph m ⊑ F → cycleGraph (2*m) ⊑ G := by
    intro m hm hc
    obtain ⟨c⟩ := hc
    let : NeZero m := ⟨by omega⟩
    have step (i : Fin m) : F.Adj (c i) (c (i+1)) := by
      apply c.toHom.map_rel'
      apply cycleGraph_adj'.mpr
      right
      simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
    choose mid hfirst hsecond using fun i => edge (step i)
    have midInj : Function.Injective mid := by
      intro i j e
      have contains (x : X) (hx : hit x (mid j)) : x = c i ∨ x = c (i+1) :=
        atMost (step i) (e ▸ hfirst i) (e ▸ hsecond i) x hx
      rcases contains (c j) (hfirst j) with e1 | e1
      · exact (c.injective e1).symm
      · have jnext : j = i+1 := c.injective e1
        rcases contains (c (j+1)) (hsecond j) with e2 | e2
        · have e3 : j+1 = i := c.injective e2
          have twozero : (1 : Fin m)+1 = 0 := add_left_cancel
            (show i+(1+1) = i+0 by rw [← add_assoc, ← jnext, e3, add_zero])
          have bad : (2 : ℕ) = 0 := by
            simpa only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < m by omega),
              Nat.mod_eq_of_lt (show 1+1 < m by omega)] using congrArg Fin.val twozero
          exact (by decide : ¬ (2 : ℕ) = 0) bad |>.elim
        · exact (add_right_cancel (c.injective e2)).symm
    exact interleave_cycle G hm (fun i => front (c i)) (back ∘ mid)
      (hf.comp c.injective) (hb.comp midInj) (fun i j => apart (c i) (mid j))
      (fun i => adj _ _ (hfirst i)) (fun i => (adj _ _ (hsecond i)).symm)

  have strip_leaves {A B D : Type u} (b : A → B → Prop) (owner : D → A)
      {m : ℕ} (hm : 3 ≤ m) (hc : cycleGraph m ⊑ incidenceGraph (addLeaves b owner)) :
      cycleGraph m ⊑ incidenceGraph b := by
    classical
    obtain ⟨c⟩ := hc
    let inc : A ⊕ B → A ⊕ (B ⊕ D) := Sum.map id Sum.inl
    have only (d : D) {z} (h : (incidenceGraph (addLeaves b owner)).Adj
        (Sum.inr (Sum.inr d)) z) : z = Sum.inl (owner d) := by
      cases z with
      | inl x => exact congrArg Sum.inl h
      | inr y => exact h.elim
    have inside (i : Fin m) : ∃ x, inc x = c i := by
      cases h : c i with
      | inl x => exact ⟨Sum.inl x, rfl⟩
      | inr z =>
        cases z with
        | inl y => exact ⟨Sum.inr y, rfl⟩
        | inr d =>
          have two : (cycleGraph m).degree i = 2 := by
            obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hm
            rw [Nat.add_comm] at hn
            subst m
            exact cycleGraph_degree_three_le
          obtain ⟨j, hj, k, hk, diff⟩ := Finset.one_lt_card.mp
            (show 1 < ((cycleGraph m).neighborFinset i).card by rw [card_neighborFinset_eq_degree, two]; decide)
          have hj' := c.toHom.map_rel' (((cycleGraph m).mem_neighborFinset _ _).mp hj)
          have hk' := c.toHom.map_rel' (((cycleGraph m).mem_neighborFinset _ _).mp hk)
          change (incidenceGraph (addLeaves b owner)).Adj (c i) (c j) at hj'
          change (incidenceGraph (addLeaves b owner)).Adj (c i) (c k) at hk'
          rw [h] at hj' hk'
          exact (diff (c.injective ((only d hj').trans (only d hk').symm))).elim
    choose f hf using inside
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro i j h
      have old := c.toHom.map_rel' h
      change (incidenceGraph (addLeaves b owner)).Adj (c i) (c j) at old
      rw [← hf i, ← hf j] at old
      cases hi : f i <;> cases hj : f j <;> rw [hi, hj] at old <;> exact old
    · intro i j h
      exact c.injective ((hf i).symm.trans ((congrArg inc h).trans (hf j)))

  have projection_lifts {L R A B : Type u} (a : L → R → Prop)
      (f : L → A) (g : L → B) (p : A → R) (q : B → R)
      (hp : Function.Injective p) (hq : Function.Injective q)
      (sep : ∀ x y, p x ≠ q y) (hf : ∀ l, a l (p (f l))) (hg : ∀ l, a l (q (g l))) :
      ∀ m, 3 ≤ m → cycleGraph m ⊑ incidenceGraph (fun x y => ∃ l, f l = x ∧ g l = y) →
        cycleGraph (2*m) ⊑ incidenceGraph a := by
    let label : A ⊕ B → R := Sum.elim p q
    have injective : Function.Injective label := by
      rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (hp h)
      · exact (sep _ _ h).elim
      · exact (sep _ _ h.symm).elim
      · exact congrArg Sum.inr (hq h)
    let hit (z : A ⊕ B) (l : L) : Prop := Sum.elim (fun x => f l = x) (fun y => g l = y) z
    apply lift_edge_witnesses (fun z => Sum.inr (label z)) Sum.inl
      (Sum.inr_injective.comp injective) Sum.inl_injective (fun _ _ h => by cases h) hit
    · rintro (x | x) (y | y) h
      · exact h.elim
      · exact h
      · exact h.imp (fun _ h' => h'.symm)
      · exact h.elim
    · rintro (x | x) (y | y) l e hx hy (z | z) hz
      · exact e.elim
      · exact e.elim
      · exact Or.inl (congrArg Sum.inl (hz.symm.trans hx))
      · exact Or.inr (congrArg Sum.inr (hz.symm.trans hy))
      · exact Or.inr (congrArg Sum.inl (hz.symm.trans hy))
      · exact Or.inl (congrArg Sum.inr (hz.symm.trans hx))
      · exact e.elim
      · exact e.elim
    · rintro (x | x) l h
      · exact (show f l = x from h) ▸ hf l
      · exact (show g l = x from h) ▸ hg l

  have projected_degree {L A B : Type u} [Fintype L] [Fintype A] [Fintype B]
      (f : L → A) (g : L → B) (pair : Function.Injective (fun l => (f l, g l))) (x : A) :
      (univ.filter (fun y => ∃ l, f l = x ∧ g l = y)).card =
        (univ.filter (fun l => f l = x)).card := by
    classical
    symm
    apply Finset.card_bij (fun l _ => g l)
    · intro l h
      exact mem_filter.mpr ⟨mem_univ _, l, (mem_filter.mp h).2, rfl⟩
    · intro l hl l' hl' e
      exact pair (Prod.ext ((mem_filter.mp hl).2.trans (mem_filter.mp hl').2.symm) e)
    · intro y hy
      obtain ⟨l, hl, e⟩ := (mem_filter.mp hy).2
      exact ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩, e⟩

  -- Fill the missing left incidences by attaching fresh degree-one right vertices.
  have pad_projection {A B : Type u} [Fintype A] [Fintype B]
      (b : A → B → Prop)
      (left : ∀ x, (univ.filter (b x)).card ≤ 3)
      (right : ∀ y, (univ.filter (fun x => b x y)).card ≤ 3) :
      ∃ (R' : Type u) (_ : Fintype R') (a' : A → R' → Prop) (_ : DecidableRel a'),
        (∀ x, (univ.filter (a' x)).card = 3) ∧
        (∀ y, (univ.filter (fun x => a' x y)).card ≤ 3) ∧
        Fintype.card R' + ∑ x, (univ.filter (b x)).card =
          Fintype.card B + 3 * Fintype.card A ∧
        (∀ m, 3 ≤ m → cycleGraph m ⊑ incidenceGraph a' → cycleGraph m ⊑ incidenceGraph b) := by
    classical
    let d (x : A) := (univ.filter (b x)).card
    let D := (x : A) × Fin (3 - d x)
    let own : D → A := Sigma.fst
    let a' := addLeaves b own
    refine ⟨B ⊕ D, inferInstance, a', fun _ _ => Classical.propDecidable _, ?_, ?_, ?_,
      fun _ hm hc => strip_leaves b own hm hc⟩
    · intro x
      have fiber : Fintype.card {l : D // x = own l} = 3 - d x := by
        let e : {l : D // x = own l} ≃ Fin (3 - d x) := {
          toFun := fun ⟨⟨_, t⟩, h⟩ => h.symm ▸ t
          invFun := fun t => ⟨⟨x, t⟩, rfl⟩
          left_inv := by rintro ⟨⟨y,t⟩, h⟩; change x = y at h; subst y; rfl
          right_inv := fun _ => rfl }
        exact (Fintype.card_congr e).trans (Fintype.card_fin _)
      have count := Fintype.card_congr (Equiv.subtypeSum (p := a' x))
      rw [Fintype.card_sum] at count
      have old : Fintype.card {y : B // a' x (.inl y)} = d x := by
        change Fintype.card {y : B // b x y} = _
        exact Fintype.card_subtype _
      rw [old, show Fintype.card {z : D // a' x (.inr z)} = _ from fiber,
        Fintype.card_subtype] at count
      exact count.trans (Nat.add_sub_of_le (left x))
    · rintro (y | l)
      · exact right y
      · change (univ.filter (fun x => x = own l)).card ≤ 3
        rw [show univ.filter (fun x : A => x = own l) = {own l} by ext; simp]
        simp
    · change Fintype.card (B ⊕ D) + ∑ x, d x = _
      rw [Fintype.card_sum]
      have total : Fintype.card D + ∑ x, d x = 3 * Fintype.card A := by
        change Fintype.card ((x : A) × Fin (3 - d x)) + ∑ x, d x = _
        simp only [Fintype.card_sigma, Fintype.card_fin, ← sum_add_distrib]
        calc
          _ = ∑ _x : A, 3 := sum_congr rfl (fun x _ => Nat.sub_add_cancel (left x))
          _ = _ := by simp [Nat.mul_comm]
      omega

  -- Project onto the smallest color class and one other. After completion by
  -- leaves, the new right part still has at most two excess vertices.
  have rainbow_step {L R : Type u} [Fintype L] [Fintype R] (a : L → R → Prop)
      [DecidableRel a] (right : ∀ r, (univ.filter (fun l => a l r)).card ≤ 3)
      (hsize : 2 ≤ Fintype.card L) (color : R → Fin 3)
      (total : Fintype.card R = Fintype.card L + 2)
      (rainbow : ∀ l i, ∃! r, a l r ∧ color r = i)
      (no4 : ¬cycleGraph 4 ⊑ incidenceGraph a) :
      ∃ (A B : Type u) (_ : Fintype A) (_ : Fintype B) (b : A → B → Prop) (_ : DecidableRel b),
        2 ≤ Fintype.card A ∧ Fintype.card A < Fintype.card L ∧
        Fintype.card B ≤ Fintype.card A + 2 ∧
        (∀ x, (univ.filter (b x)).card = 3) ∧
        (∀ y, (univ.filter (fun x => b x y)).card ≤ 3) ∧
        (∀ m, 3 ≤ m → cycleGraph m ⊑ incidenceGraph b → cycleGraph (2*m) ⊑ incidenceGraph a) := by
    classical
    let V (i : Fin 3) := {r : R // color r = i}
    let v (i : Fin 3) := Fintype.card (V i)
    let e (i : Fin 3) (l : L) : V i := ⟨(rainbow l i).choose, (rainbow l i).choose_spec.1.2⟩
    have adj (i : Fin 3) (l : L) : a l (e i l).val := (rainbow l i).choose_spec.1.1
    have sep {i j : Fin 3} (diff : i ≠ j) (x : V i) (y : V j) : x.val ≠ y.val := by
      intro h
      exact diff (x.prop.symm.trans ((congrArg color h).trans y.prop))
    have pair {i j : Fin 3} (diff : i ≠ j) : Function.Injective (fun l => (e i l, e j l)) := by
      intro l t same
      by_contra distinct
      have hi : (e i l).val = (e i t).val := congrArg Subtype.val (Prod.mk.inj same).1
      have hj : (e j l).val = (e j t).val := congrArg Subtype.val (Prod.mk.inj same).2
      exact no4 (Erdos64HighVertices.square_of_four (G := incidenceGraph a) (a := Sum.inl l) (b := Sum.inr (e i l).val)
        (c := Sum.inl t) (d := Sum.inr (e j l).val) (adj i l) (hi ▸ adj i t)
        (hj ▸ adj j t) (adj j l) (fun h => distinct (Sum.inl.inj h))
        (fun h => sep diff _ _ (Sum.inr.inj h)))
    have fiber (i : Fin 3) (x : V i) : (univ.filter (fun l => e i l = x)).card ≤ 3 := by
      apply le_trans _ (right x.val)
      apply card_le_card
      intro l hl
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2 ▸ adj i l⟩
    obtain ⟨i, _, least⟩ := univ.exists_min_image v univ_nonempty
    let j := i+1
    let k := i+2
    have ij : i ≠ j := by fin_cases i <;> decide
    have ik : i ≠ k := by fin_cases i <;> decide
    have totalV : v i + v j + v k = Fintype.card R := by
      have partition := Fintype.card_congr (Equiv.sigmaFiberEquiv color)
      rw [Fintype.card_sigma] at partition
      change ∑ t : Fin 3, v t = _ at partition
      simp only [Fin.sum_univ_three] at partition
      fin_cases i <;> dsimp [j, k] <;> omega
    have aMin := least j (mem_univ j)
    have aMin' := least k (mem_univ k)
    have smaller : v i < Fintype.card L := by omega
    have two : 2 ≤ v i := by
      by_contra! tiny
      let : Subsingleton (V i) := Fintype.card_le_one_iff_subsingleton.mp (show v i ≤ 1 by omega)
      have inj (t : Fin 3) (it : i ≠ t) : Function.Injective (e t) := by
        intro l l' h
        exact pair it (Prod.ext (Subsingleton.elim _ _) h)
      have mJ := Fintype.card_le_of_injective _ (inj j ij)
      have mK := Fintype.card_le_of_injective _ (inj k ik)
      have lne : Nonempty L := Fintype.card_pos_iff.mp (by omega)
      have pos : 0 < v i := Fintype.card_pos_iff.mpr ⟨e i lne.some⟩
      change Fintype.card L ≤ v j at mJ
      change Fintype.card L ≤ v k at mK
      omega
    let b (x : V i) (y : V j) : Prop := ∃ l, e i l = x ∧ e j l = y
    let : DecidableRel b := fun _ _ => Classical.propDecidable _
    have leftDegree (x : V i) : (univ.filter (b x)).card = (univ.filter (fun l => e i l = x)).card := by
      convert! projected_degree (e i) (e j) (pair ij) x using 2 <;> apply Finset.ext <;> intro z <;> simp only [mem_filter, mem_univ, true_and, b]
    have rightDegree (y : V j) : (univ.filter (fun x => b x y)).card ≤ 3 := by
      have sw : (univ.filter (fun x => b x y)) = univ.filter (fun x => ∃ l, e j l = y ∧ e i l = x) := by
        exact filter_congr (fun _ _ => exists_congr (fun _ => and_comm))
      rw [sw]
      apply le_trans _ (fiber j y)
      apply le_of_eq
      convert! projected_degree (e j) (e i) (pair ij.symm) y using 2 <;> apply Finset.ext <;> intro z <;> simp only [mem_filter, mem_univ, true_and]
    obtain ⟨B, fB, a', da', hl, hr, count, prune⟩ := pad_projection b
      (fun x => (leftDegree x).le.trans (fiber i x)) rightDegree
    have sum : ∑ x : V i, (univ.filter (b x)).card = Fintype.card L := by
      simp only [leftDegree]
      simpa using sum_card_fiberwise_eq_card_filter (univ : Finset L) (univ : Finset (V i)) (e i)
    rw [sum] at count
    change Fintype.card B + Fintype.card L = v j + 3 * v i at count
    refine ⟨V i, B, inferInstance, fB, a', da', two, smaller, (by change _ ≤ v i + 2; omega), hl, hr, ?_⟩
    intro m hm hc
    exact projection_lifts a (e i) (e j) Subtype.val Subtype.val Subtype.val_injective
      Subtype.val_injective (sep ij) (adj i) (adj j) m hm (prune _ hm hc)

  have descend (n : ℕ) : ∀ {L R : Type u} [Fintype L] [Fintype R]
      (a : L → R → Prop) [DecidableRel a],
      Fintype.card L = n → 2 ≤ n → Fintype.card R ≤ n + 2 →
      (∀ l, (univ.filter (a l)).card = 3) →
      (∀ r, (univ.filter (fun l => a l r)).card ≤ 3) →
      (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ incidenceGraph a) → CubicWitness (2*n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro L R fl fr a da hn hn2 hsize left right bad
      classical
      rcases small_syndrome_or_rainbow a left (by omega) (by omega) with
        ⟨S, ne, synd⟩ | ⟨color, size, rainbow⟩
      · have : Nonempty L := ⟨ne.choose⟩
        have atMost : (syndrome a S).card ≤ 1 := by
          rcases synd with h | ⟨r, h⟩ <;> simp [h]
        rw [← hn]
        exact cubic_of_small_syndrome a a (fun _ _ h => h)
          ⟨S, ne, atMost⟩ left right bad
      · obtain ⟨A, B, fa, fb, b, db, htwo, hlt, rows, ldeg, rdeg, lift⟩ :=
          rainbow_step a right (by omega) color size rainbow (bad 2 (by decide))
        have bad' (k : ℕ) (hk : 2 ≤ k) (hc : cycleGraph (2^k) ⊑ incidenceGraph b) : False := by
          apply bad (k+1) (by omega)
          rw [pow_succ, Nat.mul_comm]
          exact lift _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) hc
        obtain ⟨W, fw, Q, dq, ne, bound, reg, noCycles⟩ :=
          ih (Fintype.card A) (by omega) b rfl htwo rows ldeg rdeg bad'
        exact ⟨W, fw, Q, dq, ne, by omega, reg, noCycles⟩

  have cubic_of_two_surplus {L R : Type u} [Fintype L] [Fintype R] (a : L → R → Prop)
      [DecidableRel a] (two : 2 ≤ Fintype.card L) (rows : Fintype.card R ≤ Fintype.card L + 2)
      (left : ∀ l, (univ.filter (a l)).card = 3)
      (right : ∀ r, (univ.filter (fun l => a l r)).card ≤ 3)
      (bad : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ incidenceGraph a) :
      CubicWitness (2 * Fintype.card L) :=
    descend _ a rfl two rows left right bad

  by_contra! few
  let N := S.biUnion (fun v => G.neighborFinset v)
  have cross (s : S) (t : N) : s.val ≠ t.val := by
    intro eq
    obtain ⟨v,hv,ht⟩ := Finset.mem_biUnion.mp t.prop
    have adj := (G.mem_neighborFinset ..).mp ht
    have hts : t.val ∈ S := eq ▸ s.prop
    exact indep hv hts adj.ne adj
  let rel (s : S) (t : N) := G.Adj s.val t.val
  have left (s : S) : (univ.filter (rel s)).card = 3 := by
    rw [← cubic s.val, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun t _ => t.val) ?_ (fun _ _ _ _ eq => Subtype.ext eq) ?_
    · intro t ht
      exact (G.mem_neighborFinset ..).mpr (mem_filter.mp ht).2
    · intro v hv
      have hn : v ∈ N := mem_biUnion.mpr ⟨s.val,s.prop,hv⟩
      exact ⟨⟨v,hn⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mp hv⟩,rfl⟩
  have right (t : N) : (univ.filter (fun s => rel s t)).card ≤ 3 := by
    rw [← cubic t.val, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn (fun s : S => s.val)
    · intro s hs
      exact (G.mem_neighborFinset ..).mpr ((mem_filter.mp hs).2.symm)
    · exact fun _ _ _ _ eq => Subtype.ext eq
  let f : S ⊕ N → V := Sum.elim Subtype.val Subtype.val
  have inj : Function.Injective f := by
    rintro (s | t) (s' | t') eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (cross s t' eq).elim
    · exact (cross s' t eq.symm).elim
    · exact congrArg Sum.inr (Subtype.ext eq)
  let hom : incidenceGraph rel →g G := ⟨f,by
    rintro (s | t) (s' | t') edge
    · exact edge.elim
    · exact edge
    · exact (show G.Adj s'.val t.val from edge).symm
    · exact edge.elim⟩
  have sub : incidenceGraph rel ⊑ G := ⟨hom.toCopy inj⟩
  have rowBound : Fintype.card N ≤ Fintype.card S + 2 := by
    simp only [Fintype.card_coe]
    change N.card < S.card + 3 at few
    omega
  obtain ⟨W,finW,Q,decQ,inhabited,bound,degree,absent⟩ :=
    cubic_of_two_surplus rel (by simpa using two) rowBound left right
      (fun k hk copy => bad ⟨k,hk,copy.trans sub⟩)
  have less : Fintype.card W < Fintype.card V := bound.trans_lt (by simpa using half)
  obtain ⟨k,hk,copy⟩ := small W Q less inhabited degree
  exact absent k hk copy

theorem independent_expansion {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q)
    (S : Finset V) (indep : G.IsIndepSet (S : Set V)) (two : 2 ≤ S.card)
    (half : 2 * S.card < Fintype.card V) : S.card + 3 ≤ (S.biUnion (fun v => G.neighborFinset v)).card :=
  independent_expansion_of_smaller_cubic G cubic bad (fun W _ Q _ less _ deg =>
    small W Q less (Q.le_minDegree_of_forall_le_degree 3 (fun w => (deg w).ge))) S indep two half

end Erdos64Expansion

namespace Erdos64R1H1R4H1

open SimpleGraph Finset
open scoped Classical

private def Dyadic {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

private lemma dyadic_iff_copy {V : Type} (G : SimpleGraph V) :
    Dyadic G ↔ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  constructor
  · rintro ⟨k, v, w, hk, hcyc, hlen⟩
    have h3 : 3 ≤ 2 ^ k :=
      (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
    exact ⟨k, hk, (cycleGraph_isContained_iff h3).mpr ⟨v, w, hcyc, hlen⟩⟩
  · rintro ⟨k, hk, hcopy⟩
    have h3 : 3 ≤ 2 ^ k :=
      (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨v, w, hcyc, hlen⟩ := (cycleGraph_isContained_iff h3).mp hcopy
    exact ⟨k, v, w, hk, hcyc, hlen⟩

private lemma transport_to_fin {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : ∀ v, G.degree v = 3)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G) :
    ∃ (K : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel K.Adj),
      Nonempty (Fin (Fintype.card V)) ∧ (∀ v, K.degree v = 3) ∧
      ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let K : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
  let iso : G ≃g K :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [K, SimpleGraph.comap_adj] }
  refine ⟨K, inferInstance, Nonempty.map e hne, ?_, ?_⟩
  · intro v
    have hd := iso.degree_eq (e.symm v)
    have hv : iso (e.symm v) = v := e.apply_symm_apply v
    rw [hv] at hd
    exact hd.trans (hdeg (e.symm v))
  · rintro ⟨k, hk, hcopy⟩
    exact hno ⟨k, hk, hcopy.trans ⟨iso.symm.toCopy⟩⟩

private lemma two_mul_card_lt_of_indep {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (hdeg : ∀ v, K.degree v = 3) (hnbip : ¬ K.IsBipartite)
    (A : Finset (Fin n)) (hind : ∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v) :
    2 * A.card < n := by
  let N : Finset (Fin n) := A.biUnion (fun u => K.neighborFinset u)
  have hdisj : Disjoint A N := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hN
    obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hN
    exact hind v hv u hu ((K.mem_neighborFinset v u).mp huv)
  have hleft : ∑ u ∈ A, ∑ v ∈ N, (if K.Adj u v then (1 : ℕ) else 0) = 3 * A.card := by
    calc
      ∑ u ∈ A, ∑ v ∈ N, (if K.Adj u v then (1 : ℕ) else 0)
          = ∑ u ∈ A, (N.filter (fun v => K.Adj u v)).card := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            simp [Finset.sum_boole]
      _ = ∑ u ∈ A, (K.neighborFinset u).card := by
            refine Finset.sum_congr rfl (fun u hu => congrArg Finset.card ?_)
            ext v
            simp only [Finset.mem_filter, K.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.mpr ⟨u, hu, (K.mem_neighborFinset u v).mpr h⟩, h⟩⟩
      _ = ∑ _u ∈ A, 3 := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [K.card_neighborFinset_eq_degree, hdeg u]
      _ = 3 * A.card := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hright_eq : ∑ u ∈ A, ∑ v ∈ N, (if K.Adj u v then (1 : ℕ) else 0) =
      ∑ v ∈ N, (A.filter (fun u => K.Adj v u)).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hcomm : ∀ u ∈ A, (if K.Adj u v then (1 : ℕ) else 0) = if K.Adj v u then 1 else 0 := by
      intro u _
      simp [K.adj_comm]
    rw [Finset.sum_congr rfl hcomm]
    simp [Finset.sum_boole]
  have hterm_le : ∀ v ∈ N, (A.filter (fun u => K.Adj v u)).card ≤ (K.neighborFinset v).card := by
    intro v _
    apply Finset.card_le_card
    intro u hu
    exact (K.mem_neighborFinset v u).mpr (Finset.mem_filter.mp hu).2
  have hsum_N : ∑ v ∈ N, (K.neighborFinset v).card = 3 * N.card := by
    calc
      ∑ v ∈ N, (K.neighborFinset v).card = ∑ _v ∈ N, 3 := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [K.card_neighborFinset_eq_degree, hdeg v]
      _ = 3 * N.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum_le : 3 * A.card ≤ 3 * N.card := by
    rw [← hleft, hright_eq, ← hsum_N]
    exact Finset.sum_le_sum hterm_le
  have hAN_le : A.card ≤ N.card := by omega
  have hunion_le : A.card + N.card ≤ n := by
    have h1 : A.card + N.card = (A ∪ N).card := (Finset.card_union_of_disjoint hdisj).symm
    have h2 : (A ∪ N).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    simpa [Fintype.card_fin] using h1.trans_le h2
  by_contra hge
  have heq_two : 2 * A.card = n := by omega
  have hcard_eq : A.card = N.card := by omega
  have hunion_eq : A ∪ N = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin]
    omega
  have hsum_eq : ∑ v ∈ N, (A.filter (fun u => K.Adj v u)).card =
      ∑ v ∈ N, (K.neighborFinset v).card := by
    rw [← hright_eq, hleft, hsum_N, hcard_eq]
  have hpoint_eq : ∀ v ∈ N, (A.filter (fun u => K.Adj v u)).card = (K.neighborFinset v).card :=
    (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq
  have hN_sub : ∀ v ∈ N, ∀ w, K.Adj v w → w ∈ A := by
    intro v hv w hvw
    have hsub : A.filter (fun u => K.Adj v u) ⊆ K.neighborFinset v := fun u hu =>
      (K.mem_neighborFinset v u).mpr (Finset.mem_filter.mp hu).2
    have hset : A.filter (fun u => K.Adj v u) = K.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (hpoint_eq v hv).ge
    have hw : w ∈ A.filter (fun u => K.Adj v u) := by
      rw [hset]
      exact (K.mem_neighborFinset v w).mpr hvw
    exact (Finset.mem_filter.mp hw).1
  apply hnbip
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ A then (0 : Fin 2) else 1) ?_⟩
  intro u v huv
  by_cases hu : u ∈ A
  · have hv : v ∉ A := fun hvA => hind u hu v hvA huv
    simp [hu, hv]
  · have huN : u ∈ N := by
      have hmem : u ∈ A ∪ N := by rw [hunion_eq]; exact Finset.mem_univ u
      exact (Finset.mem_union.mp hmem).resolve_left hu
    have hv : v ∈ A := hN_sub u huN v huv
    simp [hu, hv]

end Erdos64R1H1R4H1

open SimpleGraph in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R3.H1 := by
  classical
  dsimp only [OMA.R_Erdos64_erdos_64_R1_H1_R3.H1]
  intro V G instV instAdj hne hdeg hnoDyadic
  have hnoCopyG : ¬ ∃ k : ℕ, 2 ≤ k ∧ SimpleGraph.cycleGraph (2 ^ k) ⊑ G :=
    fun h => hnoDyadic ((Erdos64R1H1R4H1.dyadic_iff_copy G).mpr h)
  let P : ℕ → Prop := fun n =>
    ∃ (K : SimpleGraph (Fin n)) (_ : DecidableRel K.Adj),
      Nonempty (Fin n) ∧ (∀ v, K.degree v = 3) ∧
      ¬ ∃ k : ℕ, 2 ≤ k ∧ SimpleGraph.cycleGraph (2 ^ k) ⊑ K
  have hex : ∃ n, P n :=
    ⟨Fintype.card V, Erdos64R1H1R4H1.transport_to_fin G hne hdeg hnoCopyG⟩
  let n : ℕ := Nat.find hex
  obtain ⟨K, instK, hneK, hdegK, hnoCopyK⟩ := Nat.find_spec hex
  have hmin : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < n → Nonempty W → (∀ w, Q.degree w = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ SimpleGraph.cycleGraph (2 ^ k) ⊑ Q := by
    intro W instW Q instQ hlt hneW hdegQ
    by_contra hnoQ
    exact Nat.find_min hex hlt (Erdos64R1H1R4H1.transport_to_fin Q hneW hdegQ hnoQ)
  have hnbip : ¬ K.IsBipartite := by
    intro hbip
    have : Nonempty (Fin n) := hneK
    exact hnoCopyK (Erdos64Descent.bipartite_of_smaller K hdegK hbip (fun W _ Q _ hlt hneW hdegQ =>
      hmin W Q (by simpa only [Fintype.card_fin] using hlt) hneW hdegQ))
  have hnoDyadicK : ¬ ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v),
      2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k :=
    fun h => hnoCopyK ((Erdos64R1H1R4H1.dyadic_iff_copy K).mp h)
  refine ⟨n, K, instK, hneK, hdegK, hnoDyadicK, ?_⟩
  intro A T htwo hind hcov
  have hhalf : 2 * A.card < Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using Erdos64R1H1R4H1.two_mul_card_lt_of_indep K hdegK hnbip A hind
  have hindSet : K.IsIndepSet (A : Set (Fin n)) := by
    intro u hu v hv _
    exact hind u hu v hv
  have hexp : A.card + 3 ≤ (A.biUnion (fun v => K.neighborFinset v)).card :=
    Erdos64Expansion.independent_expansion_of_smaller_cubic K hdegK hnoCopyK
      (fun W _ Q _ hlt hneW hdegQ =>
        hmin W Q (by simpa only [Fintype.card_fin] using hlt) hneW hdegQ)
      A hindSet htwo hhalf
  have hsubT : A.biUnion (fun v => K.neighborFinset v) ⊆ T := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_biUnion.mp hv
    exact hcov u hu v ((K.mem_neighborFinset u v).mp huv)
  exact hexp.trans (Finset.card_le_card hsubT)
