import OMAReductions.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1_H2_R1
import Mathlib

-- Step the-exact-value-of-the-ramsey-number-r-4-6-p-0058.R1.H2.R1.H4: hypothesis H4 of reduction the-exact-value-of-the-ramsey-number-r-4-6-p-0058.R1.H2.R1
-- Credit: @Pampasgras

/-!
Edge counting for graphs without an `s`-clique and without an independent `t`-set.

For a set `S` of `n` vertices and `v` in `S`, the neighbours of `v` in `S` contain no `(s - 1)`-clique,
and the other vertices contain no independent `(t - 1)`-set. Counting edges through every `v` and
adding up gives one linear inequality for the degrees (`step`), so lower bounds for smaller sets give
lower bounds for `S`. `table` holds these bounds together with the multipliers that prove them,
`table_ok` checks it, and `arcs_ge` is the resulting theorem. The step uses it for the `35 - d`
non-neighbours of a vertex and, in the complement, for its `d` neighbours. Degree 18 needs one more
fact, `R(3,6) ≤ 18`: there counting leaves only the 5-regular case, which is excluded by the merged
proof quoted below.
The method goes back to Graver and Yackel (J. Combin. Theory 4 (1968) 125-175).
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RamseyNumbers.ramsey_number_three_six.lean
-- (from here to the end of OMA.Ramsey36Canonical: no 5-regular graph on 18 vertices is triangle-free without an
-- independent 6-set. Copied unchanged except for the local definition of IsGraphRamsey.)

open SimpleGraph

namespace OMA.Ramsey36Aux

def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)

-- With no triangle and no independent k-set, each vertex has fewer than k neighbours.
lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

-- An independent k-set among non-neighbours extends to an independent (k+1)-set.
lemma nonneighbors_lt {n k m : ℕ} (hr : IsGraphRamsey m 3 k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

lemma six_works : IsGraphRamsey 6 3 3 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := degree_lt Gᶜ hc (by simpa using hG : Gᶜᶜ.CliqueFree 3) 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

lemma nine_works : IsGraphRamsey 9 3 4 := by
  classical
  rintro G ⟨hG, hc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have hd := degree_lt G hG hc v
    have hdc := nonneighbors_lt six_works G hG hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega


end OMA.Ramsey36Aux

-- Credit: @MrSeizy
-- The 12-vertex neighborhood argument adapts the H1 proof by @michielkosters.

open SimpleGraph Finset

namespace OMA.RamseyRegular

def mask : Fin 18 → Finset (Fin 18) :=
  ![∅, ∅, ∅, ∅, ∅, ∅, {1}, {2}, {3}, {4}, {1, 3}, {1, 4}, {1, 5},
    {2, 3}, {2, 4}, {2, 5}, {3, 5}, {4, 5}]

private def blocked (i j : Fin 18) : Bool :=
  decide ((1 ≤ i.val ∧ i.val < 6 ∧ 1 ≤ j.val ∧ j.val < 6) ∨
    (1 ≤ i.val ∧ i.val < 6 ∧ 6 ≤ j.val ∧ i ∉ mask j) ∨
    (∃ k : Fin 18, 1 ≤ k.val ∧ k.val < 6 ∧ k ∈ mask i ∧ k ∈ mask j ∧ 6 ≤ i.val ∧ 6 ≤ j.val))

private theorem edge_in_six {V : Type*} (G : SimpleGraph V) (hc : Gᶜ.CliqueFree 6)
    (f : Fin 18 ↪ V) (s : Finset (Fin 18)) (hs : s.card = 6) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ G.Adj (f i) (f j) := by
  classical
  by_contra! hn
  apply hc (s.map f)
  refine ⟨?_, (card_map ..).trans hs⟩
  intro x hx y hy hne
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne (fun h => hne (congrArg f h)) with h | h
  · exact hn i hi j hj h
  · exact fun ha => hn j hj i hi h ha.symm

theorem canonical_impossible {V : Type*} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) (f : Fin 18 ↪ V)
    (ha : ∀ i j : Fin 18, 1 ≤ i.val → i.val < 6 → 1 ≤ j.val → j.val < 6 →
      ¬ G.Adj (f i) (f j))
    (hab : ∀ i j : Fin 18, 1 ≤ i.val → i.val < 6 → 6 ≤ j.val →
      (G.Adj (f i) (f j) ↔ i ∈ mask j)) : False := by
  classical
  have impossible (i j : Fin 18) (h : blocked i j) : ¬ G.Adj (f i) (f j) := by
    simp only [blocked, decide_eq_true_eq] at h
    rcases h with ⟨hi, hi', hj, hj'⟩ | ⟨hi, hi', hj, hm⟩ | ⟨k, hk, hk', hki, hkj, hi, hj⟩
    · exact ha i j hi hi' hj hj'
    · exact fun hadj => hm ((hab i j hi hi' hj).mp hadj)
    · intro hadj
      exact (G.isIndepSet_neighborSet_of_triangleFree ht (f k))
        ((hab k i hk hk' hi).mpr hki) ((hab k j hk hk' hj).mpr hkj) hadj.ne hadj
  have forced (s : Finset (Fin 18)) (a b : Fin 18) (hs : s.card = 6)
      (only : ∀ i ∈ s, ∀ j ∈ s, i < j → blocked i j ∨ (i = a ∧ j = b)) :
      G.Adj (f a) (f b) := by
    obtain ⟨i, hi, j, hj, hij, he⟩ := edge_in_six G hc f s hs
    rcases only i hi j hj hij with hn | ⟨rfl, rfl⟩
    · exact (impossible i j hn he).elim
    · exact he
  have e78 := forced {1,4,5,7,8,13} 7 8 (by decide +kernel) (by decide +kernel)
  have e79 := forced {1,3,5,7,9,14} 7 9 (by decide +kernel) (by decide +kernel)
  have e716 := forced {1,4,7,13,15,16} 7 16 (by decide +kernel) (by decide +kernel)
  have e717 := forced {1,3,7,14,15,17} 7 17 (by decide +kernel) (by decide +kernel)
  let neighbors : Finset (Fin 18) := {8,9,16,17}
  have adjacent (i : Fin 18) (hi : i ∈ neighbors) : G.Adj (f 7) (f i) := by
    simp only [neighbors, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  let six : Finset (Fin 18) := {1,2,8,9,16,17}
  have cases : ∀ i ∈ six, ∀ j ∈ six, i < j → blocked i j ∨
      (i ∈ neighbors ∧ j ∈ neighbors) := by decide +kernel
  obtain ⟨i, hi, j, hj, hij, he⟩ := edge_in_six G hc f six (by decide +kernel)
  rcases cases i hi j hj hij with hn | ⟨hni, hnj⟩
  · exact impossible i j hn he
  · exact (G.isIndepSet_neighborSet_of_triangleFree ht (f 7))
      (adjacent i hni) (adjacent j hnj) he.ne he

end OMA.RamseyRegular

namespace OMA.RamseyRegular

def shape : Fin 15 → Finset (Fin 5) :=
  ![{0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

def template : Fin 12 → Finset (Fin 5) :=
  ![{0}, {1}, {2}, {3}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 4}, {3, 4}]

def permRow : Fin 15 → Fin 5 → Fin 5 :=
  ![![1, 2, 3, 4, 0],
    ![1, 3, 2, 4, 0],
    ![1, 4, 2, 3, 0],
    ![0, 2, 3, 4, 1],
    ![0, 3, 2, 4, 1],
    ![0, 4, 2, 3, 1],
    ![0, 1, 3, 4, 2],
    ![0, 3, 1, 4, 2],
    ![0, 4, 1, 3, 2],
    ![0, 1, 2, 4, 3],
    ![0, 2, 1, 4, 3],
    ![0, 4, 1, 2, 3],
    ![0, 1, 2, 3, 4],
    ![0, 2, 1, 3, 4],
    ![0, 3, 1, 2, 4]]

def imageIndex : Fin 15 → Fin 12 → Fin 15 :=
  ![![1, 2, 3, 4, 10, 11, 5, 12, 13, 6, 7, 8],
    ![1, 3, 2, 4, 9, 11, 5, 12, 14, 7, 6, 8],
    ![1, 4, 2, 3, 9, 10, 5, 13, 14, 8, 6, 7],
    ![0, 2, 3, 4, 7, 8, 5, 12, 13, 9, 10, 11],
    ![0, 3, 2, 4, 6, 8, 5, 12, 14, 10, 9, 11],
    ![0, 4, 2, 3, 6, 7, 5, 13, 14, 11, 9, 10],
    ![0, 1, 3, 4, 7, 8, 6, 10, 11, 9, 12, 13],
    ![0, 3, 1, 4, 5, 8, 6, 10, 14, 12, 9, 13],
    ![0, 4, 1, 3, 5, 7, 6, 11, 14, 13, 9, 12],
    ![0, 1, 2, 4, 6, 8, 7, 9, 11, 10, 12, 14],
    ![0, 2, 1, 4, 5, 8, 7, 9, 13, 12, 10, 14],
    ![0, 4, 1, 2, 5, 6, 7, 11, 13, 14, 10, 12],
    ![0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 13, 14],
    ![0, 2, 1, 3, 5, 7, 8, 9, 12, 13, 11, 14],
    ![0, 3, 1, 2, 5, 6, 8, 10, 12, 14, 11, 13]]

private theorem row_injective (r : Fin 15) : Function.Injective (permRow r) := by
  exact (show ∀ d i j, permRow d i = permRow d j → i = j by decide +kernel) r

def patternPerm (r : Fin 15) : Fin 5 ↪ Fin 5 :=
  ⟨permRow r, row_injective r⟩

private theorem image_correct : ∀ (r : Fin 15) (j : Fin 12),
    shape (imageIndex r j) = (template j).map (patternPerm r) := by decide +kernel

private def Covers (a b c : Fin 15) : Prop :=
  let T := ({a,b,c} : Finset (Fin 15))ᶜ
  (∀ x : Fin 5, (T.filter (fun i => x ∈ shape i)).card = 4) →
  ∃ r : Fin 15, ∀ t : Fin 12, imageIndex r t ∈ T

private instance (a b c : Fin 15) : Decidable (Covers a b c) := by
  unfold Covers
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cover : ∀ a b c, Covers a b c := by
  intro a
  fin_cases a <;> decide +kernel

theorem normalize_masks (S : Finset (Fin 15)) (hS : S.card = 12)
    (hrow : ∀ x : Fin 5, (S.filter (fun i => x ∈ shape i)).card = 4) :
    ∃ p : Fin 5 ↪ Fin 5, ∀ j : Fin 12, ∃ k ∈ S, shape k = (template j).map p := by
  have hthree : Sᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hS]
  obtain ⟨a,b,c, _, _, _, h⟩ := Finset.card_eq_three.mp hthree
  have hS' : S = ({a,b,c} : Finset (Fin 15))ᶜ := by
    simpa using congrArg (fun s : Finset (Fin 15) => sᶜ) h
  subst S
  obtain ⟨r, hr⟩ := cover a b c hrow
  exact ⟨patternPerm r, fun j => ⟨imageIndex r j, hr j, image_correct r j⟩⟩

end OMA.RamseyRegular

namespace OMA.Ramsey36Canonical


open SimpleGraph

private lemma nonneighbors_five_regular
    (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6)
    (x : Fin 18) (hx : G.degree x = 5)
    (y : Fin 18) (hy : y ∈ Gᶜ.neighborFinset x) :
    (Gᶜ.neighborFinset x ∩ G.neighborFinset y).card ∈ ({3,4} : Finset ℕ) := by
  classical
  have hcard : (Gᶜ.neighborFinset x).card = 12 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 12) (s := Gᶜ.neighborFinset x) (by simp [hcard])
  have hsub_map : Finset.univ.map f ⊆ Gᶜ.neighborFinset x := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact hf ⟨i, rfl⟩
  have hmap : Finset.univ.map f = Gᶜ.neighborFinset x :=
    Finset.eq_of_subset_of_card_le hsub_map (by simp [hcard])
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have hH : H.CliqueFree 3 := CliqueFree.comap e.isContained hG
  have hHc : Hᶜ.CliqueFree 5 := by
    intro t ht
    have hs : Gᶜ.IsNClique 5 (t.map f) := by
      refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
      intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
      exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => huv (congrArg f he)))
    apply hc _ (hs.insert (a := x) ?_)
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
    exact (Gᶜ.mem_neighborFinset x (f i)).mp (hf ⟨i, rfl⟩)
  have hdeg_all : ∀ i : Fin 12, H.degree i ∈ ({3,4} : Finset ℕ) := by
    intro i
    have hlt := OMA.Ramsey36Aux.degree_lt H hH hHc i
    have hnl := OMA.Ramsey36Aux.nonneighbors_lt
      OMA.Ramsey36Aux.nine_works H hH hHc i
    rw [H.degree_compl, Fintype.card_fin] at hnl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hmap ▸ hy)
  have hinter : Gᶜ.neighborFinset x ∩ G.neighborFinset (f i) = (H.neighborFinset i).map f := by
    ext w
    simp only [← hmap, Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨j, rfl⟩, hadj⟩
      exact ⟨j, hadj, rfl⟩
    · rintro ⟨j, hadj, rfl⟩
      exact ⟨⟨j, rfl⟩, hadj⟩
  rw [hinter, Finset.card_map, H.card_neighborFinset_eq_degree]
  exact hdeg_all i

theorem mask_arity (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) (hdeg : ∀ x, G.degree x = 5)
    (v u : Fin 18) (hu : u ∈ Gᶜ.neighborFinset v) :
    (G.neighborFinset v ∩ G.neighborFinset u).card ∈ ({1,2} : Finset ℕ) := by
  have hv := hdeg v
  let A := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rw [G.mem_neighborFinset] at hwA
    rw [Gᶜ.mem_neighborFinset] at hwB
    exact hwB.2 hwA
  have hA_deg_u : ∀ u ∈ B, (A ∩ G.neighborFinset u).card ∈ ({1,2} : Finset ℕ) := by
    intro u hu
    have hB_reg := nonneighbors_five_regular G hG hc v hv u hu
    have hsub : G.neighborFinset u ⊆ A ∪ B := by
      intro w hw
      rw [G.mem_neighborFinset] at hw
      have hvw : v ≠ w := by
        rintro rfl
        exact ((Gᶜ.mem_neighborFinset v u).mp hu).2 hw.symm
      by_cases hvw_adj : G.Adj v w
      · exact Finset.mem_union_left _ ((G.mem_neighborFinset v w).mpr hvw_adj)
      · exact Finset.mem_union_right _ ((Gᶜ.mem_neighborFinset v w).mpr ⟨hvw, hvw_adj⟩)
    have hsplit : G.neighborFinset u = (A ∩ G.neighborFinset u) ∪ (B ∩ G.neighborFinset u) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (hsub hw) with hA | hB
        · exact Or.inl ⟨hA, hw⟩
        · exact Or.inr ⟨hB, hw⟩
      · rintro (⟨_, hw⟩ | ⟨_, hw⟩) <;> exact hw
    have hdisj_u : Disjoint (A ∩ G.neighborFinset u) (B ∩ G.neighborFinset u) :=
      hAB_disj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hdeg_u : G.degree u = (A ∩ G.neighborFinset u).card + (B ∩ G.neighborFinset u).card := by
      conv_lhs => rw [← G.card_neighborFinset_eq_degree, hsplit, Finset.card_union_of_disjoint hdisj_u]
    change (B ∩ G.neighborFinset u).card ∈ ({3,4} : Finset ℕ) at hB_reg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB_reg ⊢
    have := hdeg u
    omega
  exact hA_deg_u u hu

private theorem shared_neighbor_forbids (G : SimpleGraph (Fin 18))
    (hG : G.CliqueFree 3) {a x y : Fin 18} (hx : G.Adj a x) (hy : G.Adj a y) :
    ¬ G.Adj x y := fun h =>
  G.isIndepSet_neighborSet_of_triangleFree hG a hx hy (G.ne_of_adj h) h

theorem row_degree (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hdeg : ∀ x, G.degree x = 5)
    {v a : Fin 18} (ha : a ∈ G.neighborFinset v) :
    (Gᶜ.neighborFinset v ∩ G.neighborFinset a).card = 4 := by
  have hva := (G.mem_neighborFinset v a).mp ha
  have hv_mem : v ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr hva.symm
  have heq : Gᶜ.neighborFinset v ∩ G.neighborFinset a = (G.neighborFinset a).erase v := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_erase, Gᶜ.mem_neighborFinset, G.mem_neighborFinset]
    constructor
    · rintro ⟨⟨hvw, _⟩, haw⟩
      exact ⟨hvw.symm, haw⟩
    · rintro ⟨hwv, haw⟩
      exact ⟨⟨hwv.symm, shared_neighbor_forbids G hG hva.symm haw⟩, haw⟩
  rw [heq, Finset.card_erase_of_mem hv_mem, G.card_neighborFinset_eq_degree, hdeg]

theorem distinct_masks (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) (hdeg : ∀ x, G.degree x = 5)
    (v : Fin 18) :
    Set.InjOn (fun u => G.neighborFinset v ∩ G.neighborFinset u) (Gᶜ.neighborFinset v) := by
  intro x hx y hy heq
  by_contra hxy
  let A := G.neighborFinset v
  let mask := fun u => A ∩ G.neighborFinset u
  change mask x = mask y at heq
  have hx' := (Gᶜ.mem_neighborFinset v x).mp hx
  have hy' := (Gᶜ.mem_neighborFinset v y).mp hy
  have hadj {u z : Fin 18} (h : z ∈ mask u) : G.Adj u z :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).2
  have hA {u z : Fin 18} (h : z ∈ mask u) : G.Adj v z :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).1
  have hcard := mask_arity G hG hc hdeg v x hx
  change (mask x).card ∈ ({1,2} : Finset ℕ) at hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcard
  rcases hcard with h1 | h2
  · obtain ⟨a, hmask⟩ := Finset.card_eq_one.mp h1
    have ham : a ∈ mask x := by simp [hmask]
    have hya : a ∈ mask y := heq ▸ ham
    have hsub : Gᶜ.IsNClique 4 (A.erase a) := by
      refine ⟨?_, ?_⟩
      · intro i hi j hj hij
        exact ⟨hij, shared_neighbor_forbids G hG
          ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hi))
          ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hj))⟩
      · have ha : a ∈ A := Finset.mem_inter.mp ham |>.1
        rw [Finset.card_erase_of_mem ha]
        change (G.neighborFinset v).card - 1 = 4
        rw [G.card_neighborFinset_eq_degree, hdeg]
    have join {u : Fin 18} (hu : u ∈ Gᶜ.neighborFinset v) (hm : mask u = {a}) :
        ∀ w ∈ A.erase a, Gᶜ.Adj u w := by
      intro w hw
      have hwA := Finset.mem_of_mem_erase hw
      have hnot := ((Gᶜ.mem_neighborFinset v u).mp hu).2
      refine ⟨?_, ?_⟩
      · intro he
        exact hnot (he ▸ (G.mem_neighborFinset v w).mp hwA)
      · intro huw
        have hwM : w ∈ mask u := Finset.mem_inter.mpr ⟨hwA,(G.mem_neighborFinset _ _).mpr huw⟩
        exact (Finset.ne_of_mem_erase hw) (Finset.mem_singleton.mp (hm ▸ hwM))
    have hxjoin := hsub.insert (join hx hmask)
    apply hc _ (hxjoin.insert (a := y) ?_)
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨fun h => hxy h.symm, shared_neighbor_forbids G hG (hadj hya).symm (hadj ham).symm⟩
    · exact join hy (heq.symm.trans hmask) w hw
  · obtain ⟨a,b,hab,hm⟩ := Finset.card_eq_two.mp h2
    have hax : a ∈ mask x := by simp [hm]
    have hbx : b ∈ mask x := by simp [hm]
    have hay : a ∈ mask y := heq ▸ hax
    have hby : b ∈ mask y := heq ▸ hbx
    have hcompl : b ∈ Gᶜ.neighborFinset a :=
      (Gᶜ.mem_neighborFinset _ _).mpr ⟨hab, shared_neighbor_forbids G hG (hA hax) (hA hbx)⟩
    have htwo := mask_arity G hG hc hdeg a b hcompl
    simp only [Finset.mem_insert,Finset.mem_singleton] at htwo
    have hmem {z : Fin 18} (haz : G.Adj z a) (hbz : G.Adj z b) :
        z ∈ G.neighborFinset a ∩ G.neighborFinset b :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr haz.symm,
        (G.mem_neighborFinset _ _).mpr hbz.symm⟩
    have hsub : ({v,x,y} : Finset (Fin 18)) ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hmem (hA hax) (hA hbx)
      · exact hmem (hadj hax) (hadj hbx)
      · exact hmem (hadj hay) (hadj hby)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_triple_eq_three_iff.mpr ⟨hx'.1,hy'.1,hxy⟩] at hle
    omega

private theorem enumerateVertices {n : ℕ} (s : Finset (Fin 18)) (hn : s.card = n) :
    ∃ e : Fin n ↪ Fin 18, (∀ i, e i ∈ s) ∧ (∀ z ∈ s, ∃ i, e i = z) := by
  classical
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin n) (s := s) (by simp [hn])
  have hin (i) : e i ∈ s := he ⟨i,rfl⟩
  have hsub : Finset.univ.map e ⊆ s := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact hin i
  have hmap := Finset.eq_of_subset_of_card_le hsub (by simp [hn])
  refine ⟨e, hin, fun z hz => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (hmap ▸ hz)
  exact ⟨i,hi⟩

theorem canonical_parts
    (shape : Fin 15 → Finset (Fin 5)) (template : Fin 12 → Finset (Fin 5))
    (shape_full : ∀ t : Finset (Fin 5), t.card ∈ ({1,2} : Finset ℕ) → ∃ k, shape k = t)
    (template_inj : Function.Injective template)
    (normalize : ∀ S : Finset (Fin 15), S.card = 12 →
      (∀ a : Fin 5, (S.filter (fun i => a ∈ shape i)).card = 4) →
      ∃ p : Fin 5 ↪ Fin 5, ∀ j : Fin 12, ∃ k ∈ S, shape k = (template j).map p)
    (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hc : Gᶜ.CliqueFree 6) (hdeg : ∀ x, G.degree x = 5) (v : Fin 18) :
    ∃ r : Fin 5 ↪ Fin 18, ∃ s : Fin 12 ↪ Fin 18,
      (∀ i, r i ∈ G.neighborFinset v) ∧ (∀ j, s j ∈ Gᶜ.neighborFinset v) ∧
      (∀ i j, G.Adj (r i) (s j) ↔ i ∈ template j) := by
  classical
  let A := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  have hAc : A.card = 5 := (G.card_neighborFinset_eq_degree v).trans (hdeg v)
  have hBc : B.card = 12 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hdeg]
  obtain ⟨f,hf,fcover⟩ := enumerateVertices A hAc
  obtain ⟨g,hg,gcover⟩ := enumerateVertices B hBc
  let m (j : Fin 12) := Finset.univ.filter fun i => G.Adj (f i) (g j)
  have mem_m (i : Fin 5) (j : Fin 12) : i ∈ m j ↔ G.Adj (f i) (g j) := by simp [m]
  have map_m (j : Fin 12) : (m j).map f = A ∩ G.neighborFinset (g j) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_inter.mpr ⟨hf a,(G.mem_neighborFinset _ _).mpr ((mem_m _ _).mp ha).symm⟩
    · intro hz
      obtain ⟨ha,hadj⟩ := Finset.mem_inter.mp hz
      obtain ⟨a,rfl⟩ := fcover _ ha
      exact Finset.mem_map.mpr ⟨a,(mem_m _ _).mpr ((G.mem_neighborFinset _ _).mp hadj).symm,rfl⟩
  have size_m (j : Fin 12) : (m j).card ∈ ({1,2} : Finset ℕ) := by
    have h := mask_arity G hG hc hdeg v (g j) (hg j)
    change (A ∩ G.neighborFinset (g j)).card ∈ ({1,2} : Finset ℕ) at h
    rwa [← map_m, Finset.card_map] at h
  choose code code_spec using fun j => shape_full (m j) (size_m j)
  have cinj : Function.Injective code := by
    intro i j hij
    have hm : m i = m j := (code_spec i).symm.trans ((congrArg shape hij).trans (code_spec j))
    apply g.injective
    apply distinct_masks G hG hc hdeg v (hg i) (hg j)
    change A ∩ G.neighborFinset (g i) = A ∩ G.neighborFinset (g j)
    rw [← map_m, ← map_m, hm]
  let S := Finset.univ.image code
  have size_S : S.card = 12 := by simp [S, Finset.card_image_of_injective _ cinj]
  have rows (a : Fin 5) : (S.filter (fun i => a ∈ shape i)).card = 4 := by
    let T := Finset.univ.filter fun j => G.Adj (f a) (g j)
    have hinT (j : Fin 12) : j ∈ T ↔ G.Adj (f a) (g j) := by simp [T]
    have hfilter : S.filter (fun i => a ∈ shape i) = T.image code := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,ha⟩ := Finset.mem_filter.mp hz
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
        rw [code_spec] at ha
        exact Finset.mem_image.mpr ⟨j,(hinT j).mpr ((mem_m _ _).mp ha),rfl⟩
      · intro hz
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
        rw [code_spec]
        exact (mem_m _ _).mpr ((hinT _).mp hj)
    have Tmap : T.map g = B ∩ G.neighborFinset (f a) := by
      ext z
      constructor
      · intro hz
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
        exact Finset.mem_inter.mpr ⟨hg j,(G.mem_neighborFinset _ _).mpr ((hinT _).mp hj)⟩
      · intro hz
        obtain ⟨hz,hz'⟩ := Finset.mem_inter.mp hz
        obtain ⟨j,rfl⟩ := gcover _ hz
        exact Finset.mem_map.mpr ⟨j,(hinT _).mpr ((G.mem_neighborFinset _ _).mp hz'),rfl⟩
    rw [hfilter, Finset.card_image_of_injective _ cinj, ← Finset.card_map g, Tmap]
    exact row_degree G hG hdeg (hf a)
  obtain ⟨p,hp⟩ := normalize S size_S rows
  have realize (i : Fin 12) : ∃ j, m j = (template i).map p := by
    obtain ⟨k,hk,hshape⟩ := hp i
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨j,(code_spec j).symm.trans hshape⟩
  choose sel hsel using realize
  have sel_inj : Function.Injective sel := by
    intro i j heq
    apply template_inj
    apply Finset.map_injective p
    rw [← hsel, ← hsel, heq]
  let e : Fin 12 ↪ Fin 12 := ⟨sel,sel_inj⟩
  refine ⟨p.trans f,e.trans g,fun i => hf (p i),fun j => hg (sel j),?_⟩
  intro i j
  change G.Adj (f (p i)) (g (sel j)) ↔ i ∈ template j
  rw [← mem_m, hsel]
  exact Finset.mem_map' p


private def joinVertices {V : Type*} (v : V) (r : Fin 5 ↪ V) (s : Fin 12 ↪ V)
    (i : Fin 18) : V :=
  if i.val = 0 then v else if h : i.val < 6 then r ⟨i.val-1, by omega⟩
  else s ⟨i.val-6, by omega⟩

private theorem join_injective {V : Type*} (v : V) (r : Fin 5 ↪ V) (s : Fin 12 ↪ V)
    (hvr : ∀ i, v ≠ r i) (hvs : ∀ j, v ≠ s j) (hrs : ∀ i j, r i ≠ s j) :
    Function.Injective (joinVertices v r s) := by
  intro i j hh
  apply Fin.ext
  unfold joinVertices at hh
  split_ifs at hh
  all_goals first
    | omega
    | exact False.elim (hvr _ hh)
    | exact False.elim (hvr _ hh.symm)
    | exact False.elim (hvs _ hh)
    | exact False.elim (hvs _ hh.symm)
    | exact False.elim (hrs _ _ hh)
    | exact False.elim (hrs _ _ hh.symm)
    | have e := congrArg Fin.val (r.injective hh); dsimp at e; omega
    | have e := congrArg Fin.val (s.injective hh); dsimp at e; omega

private def rowTag (i : Fin 5) : Fin 18 := ⟨i.val+1, by omega⟩
private def colTag (j : Fin 12) : Fin 18 := ⟨j.val+6, by omega⟩
open OMA.RamseyRegular

private theorem template_agrees : ∀ (i : Fin 5) (j : Fin 12),
    i ∈ template j ↔ rowTag i ∈ mask (colTag j) := by decide +kernel

private theorem shapes_complete : ∀ t : Finset (Fin 5),
    t.card ∈ ({1,2} : Finset ℕ) → ∃ k, shape k = t := by decide +kernel

private theorem template_injective : Function.Injective template := by
  intro i j
  exact (show ∀ i j : Fin 12, template i = template j → i = j by decide +kernel) i j

theorem regular_impossible (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hdeg : ∀ x, G.degree x = 5) (hc : Gᶜ.CliqueFree 6) : False := by
  classical
  let v : Fin 18 := 0
  obtain ⟨r,s,hr,hs,hadj⟩ := canonical_parts shape template shapes_complete template_injective normalize_masks G hG hc hdeg v
  have ra (i : Fin 5) : G.Adj v (r i) := (G.mem_neighborFinset _ _).mp (hr i)
  have sb (j : Fin 12) : Gᶜ.Adj v (s j) := (Gᶜ.mem_neighborFinset _ _).mp (hs j)
  have sep (i : Fin 5) (j : Fin 12) : r i ≠ s j := by
    intro he
    exact (sb j).2 (he ▸ ra i)
  let f : Fin 18 ↪ Fin 18 :=
    ⟨joinVertices v r s, join_injective v r s (fun i => (ra i).ne) (fun j => (sb j).1) sep⟩
  have row (i : Fin 18) (hl : 1 ≤ i.val) (hu : i.val < 6) :
      f i = r ⟨i.val-1, by omega⟩ := by
    have h0 : i.val ≠ 0 := by omega
    simp [f, joinVertices, h0, hu]
  have col (j : Fin 18) (hl : 6 ≤ j.val) :
      f j = s ⟨j.val-6, by omega⟩ := by
    have h0 : j.val ≠ 0 := by omega
    have h1 : ¬j.val < 6 := by omega
    simp [f, joinVertices, h0, h1]
  apply canonical_impossible G hG hc f
  · intro i j hil hiu hjl hju
    rw [row i hil hiu, row j hjl hju]
    exact shared_neighbor_forbids G hG (ra _) (ra _)
  · intro i j hil hiu hj
    let a : Fin 5 := ⟨i.val-1,by omega⟩
    let b : Fin 12 := ⟨j.val-6,by omega⟩
    have ai : rowTag a = i := Fin.ext (by dsimp [rowTag,a]; omega)
    have bj : colTag b = j := Fin.ext (by dsimp [colTag,b]; omega)
    rw [row i hil hiu, col j hj]
    exact (hadj a b).trans (by simpa only [ai,bj] using template_agrees a b)


end OMA.Ramsey36Canonical

namespace OMA.RamseyCount

open Finset

/-- The pairs `(s, t)` that the recursion visits. -/
def pairs : List (ℕ × ℕ) :=
  [(2, 1), (2, 2), (3, 1), (2, 3), (3, 2), (4, 1), (2, 4), (3, 3), (4, 2), (5, 1), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1), (3, 5), (4, 4), (5, 3), (6, 2), (3, 6), (4, 5), (6, 3)]

/-- Entry `n` of `table s t` is `(T, c, l, m)`: `T` bounds the arcs from below, `(c, l, m)` proves it. -/
def table : ℕ → ℕ → List (ℤ × ℤ × ℤ × ℤ)
  | 2, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
  | 3, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
  | 3, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (1000000, 1, 0, 1)]
  | 4, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 4 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
  | 3, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 1000000, 1000000),
    (10, 1, 500000, 1000000), (1000000, 1, 0, 1)]
  | 4, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (1000000, 1, 0, 1)]
  | 5, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 2, 5 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1000000, 1, 0, 1)]
  | 3, 4 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 4, 2), (4, 1, 5, 4),
    (6, 1, 10, 10), (12, 1, 7, 12), (20, 1, 4, 10), (1000000, 1, 0, 1)]
  | 4, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 6, 6), (8, 1, 5, 8),
    (12, 1, 500000, 1000000), (21, 3, 1000001, 3000000), (32, 2, 500001, 2000000),
    (1000000, 1, 0, 1)]
  | 5, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (12, 3, 1000000, 3000000), (1000000, 1, 0, 1)]
  | 6, 1 => [(0, 0, 0, 0), (1000000, 0, 0, 0)]
  | 3, 5 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 5, 2),
    (4, 1, 6, 4), (6, 1, 7, 6), (8, 1, 12, 12), (14, 1, 9, 14), (20, 1, 12, 24), (30, 1, 9, 24),
    (40, 1, 6, 20), (52, 1, 250000, 1000000), (1000000, 1, 0, 1)]
  | 4, 4 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 4, 2), (4, 1, 5, 4),
    (6, 1, 8, 8), (10, 1, 7, 10), (14, 1, 8, 14), (18, 1, 14, 28), (27, 1, 11, 29),
    (36, 1, 10, 32), (46, 1, 13, 49), (58, 1, 10, 44), (70, 1, 200000, 1000000),
    (90, 3, 500002, 3000000), (112, 7, 1000003, 7000000), (136, 1, 125000, 1000000),
    (1000000, 1, 0, 1)]
  | 5, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 6, 6), (8, 1, 5, 8),
    (12, 1, 8, 16), (18, 1, 7, 18), (24, 3, 1000000, 3000000), (36, 2, 500001, 2000000),
    (50, 5, 1000004, 5000000), (66, 3, 500003, 3000000), (84, 7, 1000004, 7000000),
    (104, 1, 125000, 1000000), (1000000, 1, 0, 1)]
  | 6, 2 => [(0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 1000000, 1000000), (6, 1, 500000, 1000000),
    (12, 3, 1000000, 3000000), (20, 1, 250000, 1000000), (1000000, 1, 0, 1)]
  | 3, 6 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
    (2, 1, 6, 2), (4, 1, 7, 4), (6, 1, 8, 6), (8, 1, 9, 8), (10, 1, 14, 14), (16, 1, 11, 16),
    (22, 1, 12, 22), (29, 1, 9, 20), (38, 1, 14, 38), (50, 1, 11, 36), (62, 1, 12, 46),
    (76, 1, 9, 40), (90, 1, 12, 60), (1000000, 1, 0, 1)]
  | 4, 5 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 5, 2),
    (4, 1, 6, 4), (6, 1, 7, 6), (8, 1, 10, 10), (12, 1, 9, 12), (16, 1, 10, 16),
    (20, 1, 11, 20), (24, 1, 17, 34), (33, 1, 14, 35), (42, 1, 15, 44), (51, 1, 14, 47),
    (60, 1, 16, 60), (71, 1, 13, 54), (84, 1, 16, 74), (97, 1, 15, 76), (110, 1, 16, 88),
    (125, 1, 25, 148), (144, 1, 22, 144), (165, 1, 21, 150), (186, 1, 24, 186),
    (212, 1, 17, 144), (242, 1, 14, 130), (275, 1, 11, 112), (315, 1, 8, 90), (372, 1, 5, 64),
    (1000000, 1, 0, 1)]
  | 6, 3 => [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 3, 2), (4, 1, 6, 6), (8, 1, 5, 8),
    (12, 1, 8, 16), (18, 1, 7, 18), (24, 1, 10, 30), (32, 1, 9, 32), (40, 1, 250000, 1000000),
    (55, 5, 1000003, 5000000), (72, 3, 500003, 3000000), (91, 7, 1000009, 7000000),
    (112, 2, 250003, 2000000), (135, 3, 333337, 3000000), (160, 1, 100001, 1000000),
    (187, 11, 1000005, 11000000), (216, 3, 250000, 3000000), (1000000, 1, 0, 1)]
  | _, _ => []

variable {V : Type} [DecidableEq V]

open Classical in
/-- 1 if `x` and `y` are adjacent, else 0. -/
noncomputable def adj (G : SimpleGraph V) (x y : V) : ℤ := if G.Adj x y then 1 else 0

/-- The number of ordered adjacent pairs from `A` to `B`; for `A = B` twice the number of edges. -/
noncomputable def arcs (G : SimpleGraph V) (A B : Finset V) : ℤ := ∑ x ∈ A, ∑ y ∈ B, adj G x y

open Classical in
/-- The neighbours of `v` in `S`. -/
noncomputable def near (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

open Classical in
/-- The vertices of `S` other than `v` that are not adjacent to `v`. -/
noncomputable def far (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  (S.filter fun x => ¬ G.Adj v x).erase v

/-- `S` contains no clique of size `s` and no independent set of size `t`. -/
def Good (G : SimpleGraph V) (s t : ℕ) (S : Finset V) : Prop :=
  (∀ I ⊆ S, ¬ G.IsNClique s I) ∧ ∀ I ⊆ S, ¬ Gᶜ.IsNClique t I

open Classical in
theorem adj_comm (G : SimpleGraph V) (x y : V) : adj G x y = adj G y x :=
  if_congr (G.adj_comm x y) rfl rfl

theorem adj_self (G : SimpleGraph V) (x : V) : adj G x x = 0 := by simp [adj]

theorem mem_near {G : SimpleGraph V} {S : Finset V} {v x : V} :
    x ∈ near G S v ↔ x ∈ S ∧ G.Adj v x := by simp [near]

theorem mem_far {G : SimpleGraph V} {S : Finset V} {v x : V} :
    x ∈ far G S v ↔ x ≠ v ∧ x ∈ S ∧ ¬ G.Adj v x := by simp [far]

theorem arcs_comm (G : SimpleGraph V) (A B : Finset V) : arcs G A B = arcs G B A := by
  unfold arcs
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => adj_comm G _ _

theorem arcs_nonneg (G : SimpleGraph V) (A B : Finset V) : 0 ≤ arcs G A B :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by unfold adj; split <;> norm_num

/-- `S` consists of the neighbours of `v`, of `v` itself, and of the other vertices. -/
theorem split_sum (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) (h : V → ℤ) :
    ∑ y ∈ S, h y = ∑ y ∈ near G S v, h y + (h v + ∑ y ∈ far G S v, h y) := by
  classical
  have h1 : h v + ∑ y ∈ far G S v, h y = ∑ y ∈ S.filter (fun x => ¬ G.Adj v x), h y := by
    unfold far
    convert add_sum_erase (S.filter fun x => ¬ G.Adj v x) h (mem_filter.mpr ⟨hv, G.irrefl⟩)
  rw [h1]
  unfold near
  convert (sum_filter_add_sum_filter_not S (G.Adj v) h).symm

theorem adj_near {G : SimpleGraph V} {S : Finset V} {v x : V} (hx : x ∈ near G S v) :
    adj G v x = 1 := by simp [adj, (mem_near.mp hx).2]

theorem adj_far {G : SimpleGraph V} {S : Finset V} {v x : V} (hx : x ∈ far G S v) :
    adj G v x = 0 := by simp [adj, (mem_far.mp hx).2.2]

theorem row_sum (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    ∑ y ∈ S, adj G v y = #(near G S v) := by
  rw [split_sum G hv, sum_congr rfl fun x hx => adj_near hx, adj_self,
    sum_congr rfl fun x hx => adj_far hx]
  simp

theorem card_split (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    #(far G S v) = #S - 1 - #(near G S v) ∧ #(near G S v) < #S := by
  have h := split_sum G hv fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  omega

/-- Edges inside the non-neighbours of `v`, counted through the degrees of the neighbours. -/
theorem vertex_identity (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    arcs G (far G S v) (far G S v) + 2 * arcs G (near G S v) S =
      arcs G S S + arcs G (near G S v) (near G S v) := by
  have h1 : arcs G S S = arcs G (near G S v) S + (∑ y ∈ S, adj G v y + arcs G (far G S v) S) :=
    split_sum G hv fun x => ∑ y ∈ S, adj G x y
  have h2 (A : Finset V) : arcs G A S =
      arcs G A (near G S v) + (∑ x ∈ A, adj G x v + arcs G A (far G S v)) := by
    unfold arcs
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => split_sum G hv _
  have h3 : ∑ x ∈ near G S v, adj G x v = #(near G S v) := by
    rw [sum_congr rfl fun x hx => (adj_comm G x v).trans (adj_near hx)]
    simp
  have h4 : ∑ x ∈ far G S v, adj G x v = 0 :=
    sum_eq_zero fun x hx => (adj_comm G x v).trans (adj_far hx)
  have h5 := arcs_comm G (far G S v) (near G S v)
  have h6 := h2 (near G S v)
  have h7 := h2 (far G S v)
  have h8 := row_sum G hv
  linarith

theorem sum_near (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, arcs G (near G S v) S = ∑ x ∈ S, (#(near G S x) : ℤ) ^ 2 := by
  classical
  have h (v : V) : arcs G (near G S v) S = ∑ x ∈ S, adj G v x * ∑ y ∈ S, adj G x y := by
    unfold arcs near
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj v x <;> simp [adj, h]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_mul, sum_congr rfl fun v _ => adj_comm G v x, row_sum G hx, sq]

theorem arcs_compl (G : SimpleGraph V) (S : Finset V) :
    arcs Gᶜ S S + arcs G S S = #S * (#S - 1 : ℤ) := by
  unfold arcs
  rw [← sum_add_distrib]
  have h : ∀ x ∈ S, ∑ y ∈ S, adj Gᶜ x y + ∑ y ∈ S, adj G x y = (#S - 1 : ℤ) := by
    intro x hx
    rw [← sum_add_distrib]
    have e (y : V) : adj Gᶜ x y + adj G x y = 1 - if x = y then 1 else 0 := by
      by_cases hxy : x = y
      · subst hxy; simp [adj]
      · by_cases ha : G.Adj x y <;> simp [adj, ha, hxy]
    simp_rw [e]
    rw [sum_sub_distrib]
    simp [hx]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]

theorem good_far {G : SimpleGraph V} {s t : ℕ} {S : Finset V} {v : V} (h : Good G s (t + 1) S)
    (hv : v ∈ S) : Good G s t (far G S v) := by
  have hsub : far G S v ⊆ S := fun x hx => (mem_far.mp hx).2.1
  refine ⟨fun I hI => h.1 I (hI.trans hsub), fun I hI hc => ?_⟩
  refine h.2 (insert v I) (insert_subset hv (hI.trans hsub)) (hc.insert fun b hb => ?_)
  have hb' := mem_far.mp (hI hb)
  exact (G.compl_adj v b).mpr ⟨hb'.1.symm, hb'.2.2⟩

theorem good_near {G : SimpleGraph V} {s t : ℕ} {S : Finset V} {v : V} (h : Good G (s + 1) t S)
    (hv : v ∈ S) : Good Gᶜ t s (near G S v) := by
  have hsub : near G S v ⊆ S := fun x hx => (mem_near.mp hx).1
  refine ⟨fun I hI => h.2 I (hI.trans hsub), fun I hI hc => ?_⟩
  rw [compl_compl] at hc
  exact h.1 (insert v I) (insert_subset hv (hI.trans hsub))
    (hc.insert fun b hb => (mem_near.mp (hI hb)).2)

theorem good_one {G : SimpleGraph V} {s t : ℕ} {S : Finset V} (h : Good G s t S)
    (hst : s = 1 ∨ t = 1) : S = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rcases hst with rfl | rfl
  · exact h.1 {x} (singleton_subset_iff.mpr hx) (by simp [SimpleGraph.isNClique_iff])
  · exact h.2 {x} (singleton_subset_iff.mpr hx) (by simp [SimpleGraph.isNClique_iff])

/-- Table values from this size on mean that no such set exists. -/
def inf : ℤ := 1000000

/-- `T s t n`: a lower bound for `arcs` on `n` vertices without `s`-clique and independent `t`-set. -/
def T (s t n : ℕ) : ℤ := ((table s t).getD n (inf, 0, 0, 0)).1

/-- One table entry `(T, c, l, m)` follows from the entries for smaller sets. -/
def Entry (s t n : ℕ) (e : ℤ × ℤ × ℤ × ℤ) : Prop :=
  e.1 ≤ 0 ∨ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2.1 ∧ e.2.2.1 * (e.1 - 1) < e.2.2.2 * n ∧ ∀ d < n,
    e.2.1 * (n * d - d * d - d - T s (t - 1) (n - 1 - d) - T t (s - 1) d) ≤ e.2.2.1 * d - e.2.2.2

instance (s t n : ℕ) (e : ℤ × ℤ × ℤ × ℤ) : Decidable (Entry s t n e) := by
  unfold Entry; infer_instance

/-- The table is closed under the recursion and every entry is justified. -/
theorem table_ok : ∀ p ∈ pairs, T p.1 p.2 0 = 0 ∧ (p.1 = 1 ∨ p.2 = 1 ∨
    2 ≤ p.1 ∧ 2 ≤ p.2 ∧ (p.1, p.2 - 1) ∈ pairs ∧ (p.2, p.1 - 1) ∈ pairs ∧
    2 ≤ (table p.1 p.2).length ∧ (table p.1 p.2).length ≤ 100 ∧
    T p.1 p.2 ((table p.1 p.2).length - 1) = inf ∧
    ∀ n < (table p.1 p.2).length, 0 < n →
      Entry p.1 p.2 n ((table p.1 p.2).getD n (inf, 0, 0, 0))) := by
  decide +kernel

/-- One step of the recursion: the entry for `n = #S` from the bounds for all smaller sets. -/
theorem step (G : SimpleGraph V) {s t : ℕ} {S : Finset V} (h : Good G (s + 1) (t + 1) S)
    (far_bound : ∀ F, Good G (s + 1) t F → T (s + 1) t #F ≤ arcs G F F)
    (near_bound : ∀ N, Good Gᶜ (t + 1) s N → T (t + 1) s #N ≤ arcs Gᶜ N N)
    (e : ℤ × ℤ × ℤ × ℤ) (he : Entry (s + 1) (t + 1) #S e) : e.1 ≤ arcs G S S := by
  rcases he with he | ⟨hc, hl, hr, hd⟩
  · exact he.trans (arcs_nonneg G S S)
  have hD : arcs G S S = ∑ v ∈ S, (#(near G S v) : ℤ) := sum_congr rfl fun v hv => row_sum G hv
  have hid : ∑ v ∈ S, (arcs G (far G S v) (far G S v) - arcs G (near G S v) (near G S v)
      + 2 * (#(near G S v) : ℤ) ^ 2 - #S * #(near G S v)) = 0 := by
    have h1 : ∑ v ∈ S, (arcs G (far G S v) (far G S v) + 2 * arcs G (near G S v) S) =
        ∑ v ∈ S, (arcs G S S + arcs G (near G S v) (near G S v)) :=
      sum_congr rfl fun v hv => vertex_identity G hv
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_near, sum_const, nsmul_eq_mul]
      at h1 ⊢
    rw [← hD]
    linarith
  have hw : ∀ v ∈ S, e.2.1 * (arcs G (far G S v) (far G S v) - arcs G (near G S v) (near G S v)
      + 2 * (#(near G S v) : ℤ) ^ 2 - #S * #(near G S v)) ≥ e.2.2.2 - e.2.2.1 * #(near G S v) := by
    intro v hv
    obtain ⟨hF, hN⟩ := card_split G hv
    have h1 := far_bound _ (good_far h hv)
    have h2 := near_bound _ (good_near h hv)
    have h3 := arcs_compl G (near G S v)
    have h4 := hd _ hN
    rw [hF] at h1
    simp only [Nat.add_sub_cancel] at h4
    nlinarith
  have h5 := sum_le_sum hw
  rw [← mul_sum, hid, sum_sub_distrib, ← mul_sum, ← hD] at h5
  simp only [sum_const, nsmul_eq_mul, mul_zero] at h5
  by_contra hlt
  have h6 : arcs G S S ≤ e.1 - 1 := by omega
  have h7 := mul_le_mul_of_nonneg_left h6 hl
  linarith

/-- Every table value is a true lower bound. -/
theorem arcs_ge : ∀ k s t : ℕ, s + t ≤ k → (s, t) ∈ pairs → ∀ (G : SimpleGraph V) (S : Finset V),
    Good G s t S → T s t #S ≤ arcs G S S := by
  intro k
  induction k with
  | zero =>
    intro s t hk hp G S h
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
    have := table_ok _ hp
    simp at this
  | succ k ih =>
    intro s t hk hp G S h
    obtain ⟨h0, h1⟩ := table_ok _ hp
    dsimp only at h0 h1
    by_cases hst : s = 1 ∨ t = 1
    · rw [good_one h hst, card_empty, h0]
      exact arcs_nonneg G _ _
    obtain ⟨hs, ht, hp1, hp2, hlen, hlen', hlast, hentry⟩ :=
      (h1.resolve_left fun e => hst (Or.inl e)).resolve_left fun e => hst (Or.inr e)
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hp1 hp2
    have small (S : Finset V) (h : Good G (s + 1) (t + 1) S)
        (hn : #S < (table (s + 1) (t + 1)).length) : T (s + 1) (t + 1) #S ≤ arcs G S S := by
      rcases Nat.eq_zero_or_pos #S with h0' | hpos
      · rw [h0', h0]; exact arcs_nonneg G _ _
      · exact step G h (fun F hF => ih _ _ (by omega) hp1 G F hF)
          (fun N hN => ih _ _ (by omega) hp2 Gᶜ N hN) _ (hentry _ hn hpos)
    by_cases hn : #S < (table (s + 1) (t + 1)).length
    · exact small S h hn
    · obtain ⟨S', hS', hcard⟩ := exists_subset_card_eq
        (show (table (s + 1) (t + 1)).length - 1 ≤ #S by omega)
      have h2 := small S' ⟨fun I hI => h.1 I (hI.trans hS'), fun I hI => h.2 I (hI.trans hS')⟩
        (by omega)
      rw [hcard, hlast] at h2
      have h3 := arcs_compl G S'
      have h4 := arcs_nonneg Gᶜ S' S'
      have h5 : (#S' : ℤ) ≤ 99 := by omega
      have h6 : (0 : ℤ) ≤ #S' := by positivity
      unfold inf at h2
      nlinarith

/-- `arcs` counts every edge of the induced subgraph twice. -/
theorem two_mul_ncard (G : SimpleGraph V) (X : Set V) (F : Finset V) (hF : ∀ x, x ∈ F ↔ x ∈ X) :
    2 * ((G.induce X).edgeSet.ncard : ℤ) = arcs G F F := by
  classical
  have : Fintype X := Fintype.ofFinset F hF
  have h1 := (G.induce X).sum_degrees_eq_twice_card_edges
  have h2 : (G.induce X).edgeSet.ncard = #(G.induce X).edgeFinset := by
    rw [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]
  rw [h2]
  have h3 : arcs G F F = ∑ x : X, ((G.induce X).degree x : ℤ) := by
    unfold arcs
    rw [sum_subtype F hF]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_subtype F hF, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
    push_cast
    exact sum_congr rfl fun y _ => by simp [adj]
  rw [h3]
  exact_mod_cast h1.symm

theorem clique_image {W : Type} (H : SimpleGraph W) (G : SimpleGraph V) (f : W ↪ V)
    (hf : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) {k : ℕ} {t : Finset W} (ht : H.IsNClique k t) :
    G.IsNClique k (t.map f) := by
  refine ⟨?_, (card_map _).trans ht.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  exact hf i j (ht.isClique hi hj fun he => hxy (congrArg f he))

/-- `R(3,6) ≤ 18`: counting forces 45 edges, so all degrees are 5, which is impossible. -/
theorem no_eighteen (G : SimpleGraph V) (N : Finset V) (h : Good G 3 6 N) (hn : #N = 18) :
    False := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 18) (s := N) (by simp [hn])
  let H := G.comap f
  have sub (t : Finset (Fin 18)) : t.map f ⊆ N := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hf ⟨i, rfl⟩
  have tri : H.CliqueFree 3 := fun t ht => h.1 _ (sub t) (clique_image H G f (fun _ _ e => e) ht)
  have ind : Hᶜ.CliqueFree 6 := fun t ht => h.2 _ (sub t) (clique_image Hᶜ Gᶜ f
    (fun x y e => (G.compl_adj _ _).mpr ⟨fun he => e.1 (f.injective he), e.2⟩) ht)
  have lb := arcs_ge 9 3 6 (by decide) (by decide) H univ ⟨fun I _ => tri I, fun I _ => ind I⟩
  have value : T 3 6 18 = 90 := by decide +kernel
  rw [card_univ, Fintype.card_fin, value] at lb
  have deg (x : Fin 18) : ∑ y, adj H x y = (H.degree x : ℤ) := by
    rw [row_sum H (mem_univ x), ← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter]
    congr!
  have cap (x : Fin 18) : H.degree x ≤ 5 :=
    Nat.le_of_lt_succ (OMA.Ramsey36Aux.degree_lt H tri ind x)
  refine OMA.Ramsey36Canonical.regular_impossible H tri (fun v => ?_) ind
  by_contra ne
  have strict := sum_lt_sum (s := univ) (fun x _ => cap x) ⟨v, mem_univ _, lt_of_le_of_ne (cap v) ne⟩
  unfold arcs at lb
  rw [sum_congr rfl fun x _ => deg x] at lb
  norm_num at strict
  have : (∑ x, H.degree x : ℤ) < 90 := by exact_mod_cast strict
  linarith

/-- For these degrees the table values for the `35 - d` non-neighbours and, in the complement, for
the `d` neighbours leave no room for a vertex with few edges far away and many nearby. -/
theorem table_small : ∀ d : ℕ, d < 36 → d ≤ 10 ∨ 19 ≤ d →
    36 * (d : ℤ) + d * (d - 1) < T 4 5 (35 - d) + T 6 3 d + 2 * d ^ 2 := by decide +kernel

end OMA.RamseyCount

open OMA.RamseyCount in
theorem OMA.solution : OMA.R_the_exact_value_of_the_ramsey_number_r_4_6_p_0058_R1_H2_R1.H4 := by
  intro G hG hGc v hd
  have good : Good G (3 + 1) (5 + 1) Finset.univ := ⟨fun I _ => hG I, fun I _ => hGc I⟩
  have good_nbr := good_near good (Finset.mem_univ v)
  have far_bound := arcs_ge 9 4 5 (by decide) (by decide) G _ (good_far good (Finset.mem_univ v))
  have near_bound := arcs_ge 9 6 3 (by decide) (by decide) Gᶜ _ good_nbr
  have pairs := arcs_compl G (near G Finset.univ v)
  have near_eq : G.neighborSet v = near G Finset.univ v := by ext x; simp [mem_near]
  have far_edges := two_mul_ncard G {x | x ≠ v ∧ ¬ G.Adj v x} (far G Finset.univ v)
    fun x => by simp [mem_far]
  have near_edges := two_mul_ncard G {x | G.Adj v x} (near G Finset.univ v)
    fun x => by simp [mem_near]
  obtain ⟨far_card, near_lt⟩ := card_split G (Finset.mem_univ v)
  have not_eighteen : (near G Finset.univ v).card ≠ 18 :=
    no_eighteen G _ ⟨fun I hI => by simpa using good_nbr.2 I hI, good_nbr.1⟩
  rw [near_eq, Set.ncard_coe_finset] at hd ⊢
  rw [Finset.card_univ, Fintype.card_fin] at far_card near_lt
  rw [far_card, ← far_edges] at far_bound
  rw [← near_edges] at pairs
  generalize (near G Finset.univ v).card = d at *
  have small := table_small d near_lt (by omega)
  have : 36 - 1 - d = 35 - d := by omega
  rw [this] at far_bound
  zify
  linarith
