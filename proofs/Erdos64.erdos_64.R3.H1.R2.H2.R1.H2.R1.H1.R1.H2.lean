import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Choose at most 31 vertices of the larger color class after deleting the apex.
Each chosen vertex supplies a triple from its neighbors in the complement of that
class. The complement contains the apex. Chevalley–Warning selects pairs from these triples.
One linear parity condition allows a second exceptional vertex while ensuring
that at most one vertex of the contraction can be a leaf. Pruning leaves brings
the total degree deficit down to two, so the 31-edge bound gives at most 21 vertices.

The polynomial and cycle-lifting lemmas are adapted from
proofs/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H2.lean on main (Apache-2.0). -/

namespace Erdos64Polynomial

open Finset MvPolynomial
open scoped Classical

private def forms (x y : ZMod 2) (i : Fin 3) : ZMod 2 :=
  if i = 0 then x else if i = 1 then y else x + y

private def edgeValue {R : Type*} (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) : ZMod 2 :=
  forms (w (e.1, 0)) (w (e.1, 1)) e.2

private noncomputable def edgePoly {R : Type*} (e : R × Fin 3) : MvPolynomial (R × Fin 2) (ZMod 2) :=
  if e.2 = 0 then X (e.1, 0) else if e.2 = 1 then X (e.1, 1) else X (e.1, 0) + X (e.1, 1)

private theorem edge_degree {R : Type*} (e : R × Fin 3) : (edgePoly e).totalDegree ≤ 1 := by
  unfold edgePoly
  split_ifs
  · simp
  · simp
  · exact (totalDegree_add _ _).trans (by simp)

private theorem eval_edge {R : Type*} (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) :
    eval w (edgePoly e) = edgeValue w e := by
  unfold edgePoly edgeValue forms
  split_ifs <;> simp

private noncomputable def badTest {R : Type*} (U : Finset (R × Fin 3)) :
    MvPolynomial (R × Fin 2) (ZMod 2) :=
  (∑ e ∈ U, edgePoly e) + ∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e

private theorem test_degree {R : Type*} (U : Finset (R × Fin 3)) : (badTest U).totalDegree ≤ 2 := by
  classical
  have hLinear : (∑ e ∈ U, edgePoly e).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le (fun e _ => edge_degree e)
  have hQuadratic : (∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro T hT
    calc
      _ ≤ ∑ e ∈ T, (edgePoly e).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _e ∈ T, (1 : ℕ) := sum_le_sum (fun e _ => edge_degree e)
      _ = 2 := by simp [(mem_powersetCard.mp hT).2]
  exact (totalDegree_add _ _).trans (max_le (hLinear.trans (by decide)) hQuadratic)

private theorem eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | contradiction | rfl

private theorem eval_test {R : Type*} (U : Finset (R × Fin 3)) (w : R × Fin 2 → ZMod 2) :
    let S := U.filter (fun e => edgeValue w e ≠ 0)
    eval w (badTest U) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) := by
  classical
  intro S
  simp only [badTest, map_add, map_sum, map_prod, eval_edge]
  congr 1
  · calc
      _ = ∑ e ∈ U, if edgeValue w e ≠ 0 then (1 : ZMod 2) else 0 := by
        apply sum_congr rfl
        intro e _
        by_cases h : edgeValue w e = 0
        · simp [h]
        · simp [eq_one_of_ne_zero _ h]
      _ = _ := sum_boole _ _
  · have prod_indicator (T : Finset (R × Fin 3)) (hT : T ⊆ U) :
        (∏ e ∈ T, edgeValue w e) = if T ⊆ S then 1 else 0 := by
      by_cases h : T ⊆ S
      · rw [if_pos h]
        exact prod_eq_one (fun e he => eq_one_of_ne_zero _ (mem_filter.mp (h he)).2)
      · rw [if_neg h]
        obtain ⟨e, he, notS⟩ := Finset.not_subset.mp h
        have hz : edgeValue w e = 0 := by
          by_contra! hn
          exact notS (mem_filter.mpr ⟨hT he, hn⟩)
        exact prod_eq_zero he hz
    calc
      _ = ∑ T ∈ U.powersetCard 2, if T ⊆ S then (1 : ZMod 2) else 0 := by
        apply sum_congr rfl
        intro T hT
        exact prod_indicator T (mem_powersetCard.mp hT).1
      _ = (((U.powersetCard 2).filter (fun T => T ⊆ S)).card : ZMod 2) := sum_boole _ _
      _ = _ := by
        have hSet : (U.powersetCard 2).filter (fun T => T ⊆ S) = S.powersetCard 2 := by
          ext T
          simp only [mem_filter, mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
        rw [hSet, card_powersetCard]

private theorem right_support (x y : ZMod 2) :
    ((univ : Finset (Fin 3)).filter fun i => forms x y i ≠ 0).card =
      if x = 0 ∧ y = 0 then 0 else 2 := by
  decide +revert

private noncomputable def lin {R : Type*} (U : Finset (R × Fin 3)) : MvPolynomial (R × Fin 2) (ZMod 2) :=
  ∑ e ∈ U, edgePoly e

private theorem lin_degree {R : Type*} (U : Finset (R × Fin 3)) : (lin U).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le (fun e _ => edge_degree e)

private theorem eval_lin {R : Type*} (U : Finset (R × Fin 3)) (w : R × Fin 2 → ZMod 2) :
    eval w (lin U) = ((U.filter (fun e => edgeValue w e ≠ 0)).card : ZMod 2) := by
  simp only [lin, map_sum, eval_edge]
  calc
    _ = ∑ e ∈ U, if edgeValue w e ≠ 0 then (1 : ZMod 2) else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases h : edgeValue w e = 0
      · simp [h]
      · simp [eq_one_of_ne_zero _ h]
    _ = _ := sum_boole _ _

private theorem exists_assignment {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (a b : L) (ne : a ≠ b)
    (room : Fintype.card L ≤ Fintype.card R + 1) :
    ∃ w : R × Fin 2 → ZMod 2, w ≠ 0 ∧ ∀ l ≠ b,
      eval w (if l = a then lin (univ.filter (fun e : R × Fin 3 => triples e.1 e.2 = l))
      else badTest (univ.filter (fun e : R × Fin 3 => triples e.1 e.2 = l))) = 0 := by
  classical
  let T := (univ : Finset L).erase b
  have ha : a ∈ T := mem_erase.mpr ⟨ne, mem_univ _⟩
  let U (l : L) : Finset (R × Fin 3) := univ.filter (fun e : R × Fin 3 => triples e.1 e.2 = l)
  let test (l : L) := if l = a then lin (U l) else badTest (U l)
  have sizeT : T.card + 1 = Fintype.card L := (card_erase_add_one (mem_univ b)).trans card_univ
  have sizeA := card_erase_add_one ha
  have smaller : (∑ l ∈ T, (test l).totalDegree) < Fintype.card (R × Fin 2) := by
    rw [← sum_erase_add _ _ ha]
    calc
      _ ≤ (∑ _l ∈ T.erase a, 2) + 1 := by
        apply Nat.add_le_add
        · apply sum_le_sum
          intro i hi
          simpa [test, (mem_erase.mp hi).1] using test_degree (U i)
        · simpa [test] using lin_degree (U a)
      _ < _ := by simp only [sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]; change (T.erase a).card * 2 + 1 < Fintype.card R * 2; omega
  have even := char_dvd_card_solutions_of_sum_lt (s := T) (f := test) 2 smaller
  let Sol := {w : R × Fin 2 → ZMod 2 // ∀ l ∈ T, eval w (test l) = 0}
  let zero : Sol := ⟨0, by
    intro l _
    have he (e : R × Fin 3) : edgeValue (0 : R × Fin 2 → ZMod 2) e = 0 := by
      unfold edgeValue forms
      split_ifs <;> simp
    by_cases h : l = a
    · simpa [test,h,he] using eval_lin (U l) (0 : R × Fin 2 → ZMod 2)
    · simpa [test,h,he] using eval_test (U l) (0 : R × Fin 2 → ZMod 2)⟩
  have many : 1 < Fintype.card Sol := by
    have pos : 0 < Fintype.card Sol := Fintype.card_pos_iff.mpr ⟨zero⟩
    obtain ⟨k, hk⟩ := even
    simp only [← Nat.card_eq_fintype_card] at hk pos ⊢
    change Nat.card Sol = 2 * k at hk
    omega
  let : Nontrivial Sol := Fintype.one_lt_card_iff_nontrivial.mp many
  obtain ⟨s, different⟩ := exists_ne zero
  exact ⟨s.val, fun h => different (Subtype.ext h),
    fun l hl => s.property l (mem_erase.mpr ⟨hl, mem_univ _⟩)⟩
private theorem degree_zero_or_at_least_three (d : ℕ)
    (heval : (d : ZMod 2) + ((d.choose 2 : ℕ) : ZMod 2) = 0) : d = 0 ∨ 3 ≤ d := by
  by_contra! bad
  have small : d = 1 ∨ d = 2 := by omega
  rcases small with h | h
  · subst d
    exact (by decide : (↑(1 : ℕ) : ZMod 2) + ↑((1 : ℕ).choose 2) ≠ 0) heval
  · subst d
    exact (by decide : (↑(2 : ℕ) : ZMod 2) + ↑((2 : ℕ).choose 2) ≠ 0) heval


theorem select {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (a b : L) (ne : a ≠ b) (room : Fintype.card L ≤ Fintype.card R + 1) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ b, let d := (univ.filter (fun r => l ∈ pairs r)).card
               d ≠ 1 ∧ (l ≠ a → d = 0 ∨ 3 ≤ d) := by
  classical
  let U (l : L) : Finset (R × Fin 3) := univ.filter (fun e : R × Fin 3 => triples e.1 e.2 = l)
  obtain ⟨w, wne, roots⟩ := exists_assignment triples a b ne room
  let active (r : R) : Finset (Fin 3) := univ.filter (fun i => edgeValue w (r, i) ≠ 0)
  let pairs (r : R) := (active r).image (triples r)
  have size (r : R) : (pairs r).card = if w (r, 0) = 0 ∧ w (r, 1) = 0 then 0 else 2 := by
    rw [show pairs r = (active r).image (triples r) from rfl, card_image_of_injective _ (triples r).injective]
    exact right_support _ _
  have somePair : ∃ r, (pairs r).Nonempty := by
    by_contra! no
    apply wne
    funext x
    obtain ⟨r, i⟩ := x
    have count : (pairs r).card = 0 := card_eq_zero.mpr (no r)
    rw [size] at count
    split_ifs at count with h
    · fin_cases i <;> first | exact h.1 | exact h.2
  refine ⟨pairs, somePair, ?_, ?_, ?_⟩
  · intro r
    exact image_subset_image (subset_univ _)
  · intro r h
    have positive := card_pos.mpr h
    rw [size] at positive ⊢
    split_ifs at positive ⊢ <;> omega
  · intro l hl
    let S := (U l).filter (fun e => edgeValue w e ≠ 0)
    have rel (r : R) : l ∈ pairs r ↔ ∃ i : Fin 3, edgeValue w (r, i) ≠ 0 ∧ triples r i = l := by
      simp [pairs, active]
    have hCard : S.card = (univ.filter (fun r => l ∈ pairs r)).card := by
      refine card_bij (fun e _ => e.1) ?_ ?_ ?_
      · rintro ⟨r, i⟩ h
        have h' := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_univ _, (rel r).mpr ⟨i, h'.2, (mem_filter.mp h'.1).2⟩⟩
      · rintro ⟨r, i⟩ hi ⟨r', j⟩ hj eq
        change r = r' at eq
        subst r'
        congr 1
        apply (triples r).injective
        exact ((mem_filter.mp (mem_filter.mp hi).1).2).trans ((mem_filter.mp (mem_filter.mp hj).1).2).symm
      · intro r hr
        obtain ⟨i, hv, ht⟩ := (rel r).mp (mem_filter.mp hr).2
        exact ⟨(r, i), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht⟩, hv⟩, rfl⟩

    have root := roots l hl
    change eval w (if l = a then lin (U l) else badTest (U l)) = 0 at root
    by_cases h : l = a
    · rw [if_pos h, eval_lin] at root
      change (S.card : ZMod 2) = 0 at root
      rw [hCard] at root
      exact ⟨fun one => by simp [one] at root, fun hn => (hn h).elim⟩
    · rw [if_neg h, eval_test] at root
      change (S.card : ZMod 2) + (S.card.choose 2 : ℕ) = 0 at root
      rw [hCard] at root
      have good := degree_zero_or_at_least_three _ root
      exact ⟨by omega, fun _ => good⟩

end Erdos64Polynomial

namespace Erdos64Parity

open SimpleGraph Finset
open scoped Classical

universe u v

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

/-- The simple bipartite graph on the disjoint union of the incident types. -/
def incidenceGraph {L R : Type*} (rel : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl l, .inr r => rel l r
    | .inr r, .inl l => rel l r
    | _, _ => False
  symm := ⟨fun x y => by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

/-- Contract the right vertices assigned a pair of selected left neighbors.
Distinct right vertices cannot supply a parallel pair in a square-free graph. -/
theorem contract_pairs {L : Type u} {R : Type v} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (no4 : ¬ cycleGraph 4 ⊑ incidenceGraph rel)
    (S : Finset L) (pairs : R → Finset L)
    (included : ∀ r, pairs r ⊆ S.filter (fun l => rel l r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2) :
    ∃ Q : SimpleGraph S,
      (∀ a : S, Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ incidenceGraph rel) := by
  classical
  let G := incidenceGraph rel
  have unique_pair {a b : L} {r t : R} (hab : a ≠ b) (ar : a ∈ pairs r) (br : b ∈ pairs r)
      (at' : a ∈ pairs t) (bt : b ∈ pairs t) : r = t := by
    by_contra! ne
    exact no4 (square_of_four (G := G) (a := Sum.inl a) (b := Sum.inr r)
      (c := Sum.inl b) (d := Sum.inr t) (mem_filter.mp (included r ar)).2
      (mem_filter.mp (included r br)).2 (mem_filter.mp (included t bt)).2
      (mem_filter.mp (included t at')).2
      (fun e => hab (Sum.inl.inj e)) (fun e => ne (Sum.inr.inj e)))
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
  exact interleave_cycle G hm (fun i => Sum.inl (c i).val) (fun i => Sum.inr (mid i))
    (fun _ _ eq => c.injective (Subtype.ext (Sum.inl.inj eq)))
    (fun _ _ eq => midInj (Sum.inr.inj eq))
    (fun _ _ eq => by cases eq)
    (fun i => (mem_filter.mp (included (mid i) (hfirst i))).2)
    (fun i => (mem_filter.mp (included (mid i) (hsecond i))).2)


end Erdos64Parity
namespace Erdos64BipartiteBudget

open Finset SimpleGraph
open scoped Classical
universe u

private theorem degree_remove_vertex {X : Type u} [Fintype X] (Q : SimpleGraph X)
    [DecidableRel Q.Adj] (a : X) (x : {y : X // y ≠ a}) :
    (Q.induce {y | y ≠ a}).degree x = if Q.Adj x.val a then Q.degree x.val - 1 else Q.degree x.val := by
  classical
  let S : Set X := {y | y ≠ a}
  have h := Q.map_neighborFinset_induce (s := S) x
  have he : Q.neighborFinset x.val ∩ S.toFinset = (Q.neighborFinset x.val).erase a := by
    ext y
    simp [S, and_comm]
  rw [he] at h
  have hc := congrArg Finset.card h
  rw [card_map, card_neighborFinset_eq_degree] at hc
  change (Q.induce S).degree x = _
  rw [hc]
  by_cases ha : Q.Adj x.val a
  · rw [if_pos ha, card_erase_of_mem ((Q.mem_neighborFinset _ _).mpr ha), card_neighborFinset_eq_degree]
  · rw [if_neg ha, erase_eq_of_notMem (by simpa using ha), card_neighborFinset_eq_degree]


private def cost {S : Type} [Fintype S] (Q : SimpleGraph S) [DecidableRel Q.Adj] : ℕ :=
  ∑ w, (3 - Q.degree w)

private theorem prune {S : Type} [Fintype S] [Nonempty S] (Q : SimpleGraph S) [DecidableRel Q.Adj]
    (positive : ∀ w, 0 < Q.degree w)
    (budget : cost Q ≤ 3) (last : cost Q ≤ 2 ∨ ∃ w, Q.degree w = 1) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Nonempty W ∧ H ⊑ Q ∧ (∀ w, 2 ≤ H.degree w) ∧ cost H ≤ 2 := by
  classical
  by_cases leaf : ∃ w, Q.degree w = 1
  · obtain ⟨z,hz⟩ := leaf
    obtain ⟨y,adj,unique⟩ := Q.degree_eq_one_iff_existsUnique_adj.mp hz
    let U := {x : S // x ≠ z}
    let H : SimpleGraph U := Q.induce {x | x ≠ z}
    let b : U := ⟨y,adj.ne.symm⟩
    have : Nonempty U := ⟨b⟩
    let loss := fun x : S => 3 - Q.degree x
    have sums : (∑ x : U, loss x.val) = ∑ x ∈ univ.erase z, loss x := by
      apply sum_bij (fun x _ => x.val)
      · exact fun x _ => mem_erase.mpr ⟨x.prop,mem_univ _⟩
      · exact fun _ _ _ _ e => Subtype.ext e
      · exact fun x hx => ⟨⟨x,(mem_erase.mp hx).1⟩,mem_univ _,rfl⟩
      · intros; rfl
    have total : (∑ x : U, loss x.val) + 2 = cost Q := by
      rw [sums, ← show loss z = 2 by simp [loss,hz]]
      exact sum_erase_add _ _ (mem_univ z)
    have two (x : U) : 2 ≤ Q.degree x.val := by
      have le := single_le_sum (f := fun t : U => loss t.val) (fun _ _ => Nat.zero_le _) (mem_univ x)
      have pos := positive x.val
      dsimp only [loss] at le
      change 3 - Q.degree x.val ≤ ∑ t : U, loss t.val at le
      omega
    have eq (x : U) : H.degree x = if Q.Adj x.val z then Q.degree x.val - 1 else Q.degree x.val := by
      exact degree_remove_vertex Q z x
    have pos (x : U) : 0 < H.degree x := by
      have := two x
      rw [eq]
      split <;> omega
    have step (x : U) : 3 - H.degree x ≤ loss x.val + if x = b then 1 else 0 := by
      rw [eq]
      dsimp only [loss]
      by_cases edge : Q.Adj x.val z
      · have e : x = b := Subtype.ext (unique _ edge.symm)
        rw [if_pos edge, if_pos e]
        omega
      · rw [if_neg edge]
        omega
    have less : cost H < cost Q := by
      have le := sum_le_sum (s := (univ : Finset U)) (fun x _ => step x)
      rw [sum_add_distrib] at le
      have one : (∑ x : U, if x = b then (1 : ℕ) else 0) = 1 := Fintype.sum_ite_eq' b (fun _ => 1)
      rw [one] at le
      change cost H ≤ _ at le
      omega
    obtain ⟨W,fw,J,dj,inh,sub,floor,bound⟩ := prune H pos (by omega) (Or.inl (by omega))
    exact ⟨W,fw,J,dj,inh,sub.trans (SimpleGraph.Embedding.induce _).isContained,floor,bound⟩
  · exact ⟨S,inferInstance,Q,inferInstance,inferInstance,IsContained.rfl,
      fun w => by have := positive w; have hn : Q.degree w ≠ 1 := fun e => leaf ⟨w,e⟩; omega,
      last.resolve_right leaf⟩
termination_by cost Q


private def Output {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj) (M : Finset W),
    3 ≤ Fintype.card W ∧ Fintype.card W ≤ 21 ∧ M.card ≤ 2 ∧
    (∀ w, 2 ≤ H.degree w) ∧ (∀ w ∉ M, 3 ≤ H.degree w) ∧
    ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G

private theorem contract {V L R : Type} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (a b : L) (pairs : R → Finset L) (somePair : ∃ r, (pairs r).Nonempty)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2)
    (degrees : ∀ l ≠ b, let d := (univ.filter (fun r => l ∈ pairs r)).card; d ≠ 1 ∧ (l ≠ a → d = 0 ∨ 3 ≤ d))
    (cap : Fintype.card R ≤ 31) (no4 : ¬cycleGraph 4 ⊑ G) : Output G := by
  classical
  let rel (l : L) (r : R) := G.Adj (front l) (back r)
  let d (l : L) := (univ.filter (fun r => l ∈ pairs r)).card
  let S : Finset L := univ.filter (fun l => 0 < d l)
  have memS {l : L} {r : R} (hl : l ∈ pairs r) : l ∈ S :=
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hl⟩⟩⟩
  have included (r : R) : pairs r ⊆ S.filter (fun l => rel l r) :=
    fun l hl => mem_filter.mpr ⟨memS hl, adj r l hl⟩
  let f : L ⊕ R → V := Sum.elim front back
  have injective : Function.Injective f := by
    rintro (l | r) (l' | r') h
    · exact congrArg Sum.inl (front.injective h)
    · exact (apart l r' h).elim
    · exact (apart l' r h.symm).elim
    · exact congrArg Sum.inr (back.injective h)
  let hom : Erdos64Parity.incidenceGraph rel →g G := ⟨f, by
    rintro (l | r) (l' | r') h
    · exact h.elim
    · exact h
    · exact (show G.Adj (front l') (back r) from h).symm
    · exact h.elim⟩
  have contained : Erdos64Parity.incidenceGraph rel ⊑ G := ⟨hom.toCopy injective⟩
  have no4' : ¬cycleGraph 4 ⊑ Erdos64Parity.incidenceGraph rel := fun h => no4 (h.trans contained)
  obtain ⟨Q, count, liftIncidence⟩ := Erdos64Parity.contract_pairs rel no4' S pairs included pairSize
  have lift (m : ℕ) (hm : 3 ≤ m) (hc : cycleGraph m ⊑ Q) : cycleGraph (2*m) ⊑ G :=
    (liftIncidence m hm hc).trans contained
  have positive (l : S) : 0 < Q.degree l := (count l).symm ▸ (mem_filter.mp l.prop).2
  have hS : Nonempty S := by
    obtain ⟨r, l, hl⟩ := somePair
    exact ⟨⟨l, memS hl⟩⟩
  have total : (∑ l : S, Q.degree l) ≤ 2 * Fintype.card R := by
    have hfilter (r : R) : S.filter (fun l => l ∈ pairs r) = pairs r := by
      ext l
      exact mem_filter.trans ⟨And.right, fun h => ⟨memS h, h⟩⟩
    calc
      _ = ∑ l : S, (univ.filter (fun r => l.val ∈ pairs r)).card := sum_congr rfl (fun l _ => count l)
      _ = ∑ l ∈ S, (univ.filter (fun r => l ∈ pairs r)).card := by rw [← sum_attach S]; rfl
      _ = ∑ r : R, (pairs r).card := by
        simpa only [bipartiteAbove, bipartiteBelow, hfilter] using
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun l r => l ∈ pairs r) (s := S) (t := univ)
      _ ≤ ∑ _r : R, 2 := by
        apply sum_le_sum
        intro r _
        by_cases h : (pairs r).Nonempty
        · exact (pairSize r h).le
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      _ = _ := by simp [Nat.mul_comm]
  have edgeBound : Q.edgeFinset.card ≤ Fintype.card R := by
    rw [Q.sum_degrees_eq_twice_card_edges] at total
    omega
  have atCost (x : S) : 3 - Q.degree x ≤
      (if x.val = a then 1 else 0) + (if x.val = b then 2 else 0) := by
    have p := positive x
    by_cases hb : x.val = b
    · rw [if_pos hb]; omega
    · have h := degrees x.val hb
      rw [← count] at h
      by_cases ha : x.val = a
      · rw [if_pos ha,if_neg hb]; omega
      · have := h.2 ha
        rw [if_neg ha,if_neg hb]; omega
  have atMost (v : L) (k : ℕ) : (∑ x : S, if x.val = v then k else 0) ≤ k := by
    by_cases h : v ∈ S
    · let s : S := ⟨v,h⟩
      have eq (x : S) : x.val = v ↔ x = s := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp only [eq, sum_ite_eq',mem_univ,if_true,le_refl]
    · have diff (x : S) : x.val ≠ v := fun e => h (e ▸ x.prop)
      simp [diff]
  have totalCost : cost Q ≤ 3 := by
    have le := sum_le_sum (s := (univ : Finset S)) (fun x _ => atCost x)
    rw [sum_add_distrib] at le
    exact le.trans ((Nat.add_le_add (atMost a 1) (atMost b 2)))
  have last : cost Q ≤ 2 ∨ ∃ w, Q.degree w = 1 := by
    by_contra! hn
    have step (x : S) : 3 - Q.degree x ≤
        (if x.val = a then 1 else 0) + (if x.val = b then 1 else 0) := by
      have h := atCost x
      have pos := positive x
      have ne := hn.2 x
      split_ifs at * <;> omega
    have le := sum_le_sum (s := (univ : Finset S)) (fun x _ => step x)
    rw [sum_add_distrib] at le
    exact (Nat.not_le_of_lt hn.1) (le.trans (Nat.add_le_add (atMost a 1) (atMost b 1)))
  obtain ⟨W,fw,H,dh,inh,sub,floor,budget⟩ := prune Q positive totalCost last
  obtain ⟨embed⟩ := sub
  have bound := Fintype.card_le_of_embedding embed.mapEdgeSet
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet] at bound
  have lower := H.degree_lt_card_verts inh.some
  have low := floor inh.some
  have upper : Fintype.card W ≤ 21 := by
    have step (w : W) : 3 ≤ H.degree w + (3 - H.degree w) := by omega
    have le := sum_le_sum (s := (univ : Finset W)) (fun w _ => step w)
    simp only [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib,
      H.sum_degrees_eq_twice_card_edges] at le
    change Fintype.card W * 3 ≤ 2 * H.edgeFinset.card + cost H at le
    omega
  let M := (univ : Finset W).filter (fun w => H.degree w < 3)
  have marks : M.card ≤ 2 := by
    have step (w : W) : (if H.degree w < 3 then 1 else 0) ≤ 3 - H.degree w := by
      split <;> omega
    have le := sum_le_sum (s := (univ : Finset W)) (fun w _ => step w)
    rw [sum_boole] at le
    exact le.trans budget
  exact ⟨W,fw,H,dh,M,by omega,upper,marks,floor,
    fun w hw => by simpa [M] using hw,fun m hm h => lift m hm (h.trans ⟨embed⟩)⟩

private theorem project {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : ∀ v, 3 ≤ G.degree v) (cap : Fintype.card V ≤ 64) (B : Finset V) (pos : 0 < B.card)
    (balance : Fintype.card V ≤ 2*B.card+1) (indep : ∀ u ∈ B, ∀ v ∈ B, ¬G.Adj u v)
    (no4 : ¬ cycleGraph 4 ⊑ G) : Output G := by
  classical
  let L := {v : V // v ∉ B}
  let : DecidableEq L := Classical.decEq _
  let front : L ↪ V := Function.Embedding.subtype _
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq (s := B) (min_le_left B.card 31)
  let back : U ↪ V := Function.Embedding.subtype _
  have apart (l : L) (r : U) : front l ≠ back r := fun e => l.prop ((show l.val = r.val from e).symm ▸ sub r.prop)
  have sizeL : Fintype.card L = Fintype.card V - B.card := by
    rw [show Fintype.card L = Fintype.card {v : V // v ∉ B} from rfl, Fintype.card_subtype_compl,
      Fintype.card_coe]
  have sizeR := (Fintype.card_coe U).trans size
  let N (r : U) : Finset L := univ.filter (fun l => G.Adj (front l) (back r))
  have choice (r : U) : ∃ e : Fin 3 ↪ L, ∀ i, e i ∈ N r := by
    have deg : (N r).card = G.degree r.val := by
      rw [← G.card_neighborFinset_eq_degree]
      refine card_bij (fun l _ => l.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · exact fun l hl => (G.mem_neighborFinset ..).mpr (mem_filter.mp hl).2.symm
      · intro v hv
        have ed := (G.mem_neighborFinset ..).mp hv
        have out : v ∉ B := fun hin => indep _ (sub r.prop) _ hin ed
        exact ⟨⟨v,out⟩,mem_filter.mpr ⟨mem_univ _,ed.symm⟩,rfl⟩
    obtain ⟨s,hs,sz⟩ := exists_subset_card_eq (s := N r) (deg ▸ low r.val)
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans sz)).symm
    exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun i => hs (e i).prop⟩
  choose triple allowed using choice
  obtain ⟨r⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  let a := triple r 0
  let b := triple r 1
  have ne : a ≠ b := fun h => (by decide : (0 : Fin 3) ≠ 1) ((triple r).injective h)
  have room : Fintype.card L ≤ Fintype.card U + 1 := by omega
  obtain ⟨P,active,inc,shape,degree⟩ := Erdos64Polynomial.select triple a b ne room
  refine contract G front back apart a b P active ?_ shape degree (by omega) no4
  intro t l hl
  have inside : l ∈ (univ : Finset (Fin 3)).image (triple t) := inc t hl
  obtain ⟨i,_,e⟩ := mem_image.mp inside
  subst l
  exact (mem_filter.mp (allowed t i)).2

end Erdos64BipartiteBudget

open SimpleGraph Finset Erdos64BipartiteBudget

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro V _ G _ z low cap bi no4
  classical
  obtain ⟨c⟩ := bi
  let T := (univ : Finset V).erase z
  let color (v : V) : Fin 2 := if h : v ≠ z then c ⟨v,h⟩ else 0
  let A := T.filter (fun v => color v = 0)
  let B := T.filter (fun v => color v ≠ 0)
  have count : A.card + B.card + 1 = Fintype.card V := by
    rw [show A.card + B.card = T.card from card_filter_add_card_filter_not ..]
    exact (card_erase_add_one (mem_univ z)).trans card_univ
  have many := G.degree_lt_card_verts z
  have deg := low z
  have diff (u v : V) (hu : u ∈ T) (hv : v ∈ T) (edge : G.Adj u v) : color u ≠ color v := by
    have un := (mem_erase.mp hu).1
    have vn := (mem_erase.mp hv).1
    simpa only [color,dif_pos un,dif_pos vn] using
      c.valid (show (G.induce {v | v ≠ z}).Adj ⟨u,un⟩ ⟨v,vn⟩ from edge)
  by_cases h : B.card ≤ A.card
  · apply project G low cap A (by omega) (by omega) _ no4
    intro u hu v hv edge
    exact diff _ _ (mem_filter.mp hu).1 (mem_filter.mp hv).1 edge
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  · apply project G low cap B (by omega) (by omega) _ no4
    intro u hu v hv edge
    have hu' : color u ≠ 0 := (mem_filter.mp hu).2
    have hv' : color v ≠ 0 := (mem_filter.mp hv).2
    exact diff _ _ (mem_filter.mp hu).1 (mem_filter.mp hv).1 edge (by omega)
