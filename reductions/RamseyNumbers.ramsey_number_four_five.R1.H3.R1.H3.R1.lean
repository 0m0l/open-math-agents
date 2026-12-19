import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H3.R1.H3.R1 of step RamseyNumbers.ramsey_number_four_five.R1.H3.R1.H3
-- Credit: @Pampasgras

/-!
# Degree 12, regime 3: six or eight vertices of internal degree three

The neighbourhood `T` of the deleted vertex is a triangle-free twelve-vertex graph without five
independent vertices, with every internal degree 3 or 4 and six or eight vertices of degree 3.
H1 classifies these graphs. There are three up to relabelling: one with eight vertices of degree 3
(20 edges) and two with six (21 edges). The twelve (3,5,12)-graphs are listed in Gauthier and Brown,
A Formal Proof of R(4,5)=25, ITP 2024, Table 1. H2, H3 and H4 rule out each of the three graphs,
placed on the vertices `0..11` of `Fin 24`, next to a block `12..23` without four independent
vertices. Graph words use the graph6 column order: edge `(i,j)` with `i < j` is bit `j*(j-1)/2+i`.
The structure follows the degree-8 reduction R1.H1.R1, with the roles of the two blocks exchanged.
-/

open Finset SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1_H3_R1

/-- Move the two labelled blocks to `0..11` and `12..23`. -/
private theorem exclude_of_labels {G : SimpleGraph (Fin 24)}
    (hG : G.CliqueFree 4) (hC : Gᶜ.CliqueFree 5)
    (inner : Fin 12 ↪ Fin 24) (outer : Fin 12 ↪ Fin 24)
    (apart : Disjoint (Set.range inner) (Set.range outer))
    (outerFree : (G.comap outer)ᶜ.CliqueFree 4) (word : Nat)
    (fixed : ∀ i j : Fin 12, i < j →
      (G.Adj (inner i) (inner j) ↔ word.testBit (j.val*(j.val-1)/2+i.val) = true))
    (exclude : ∀ K : SimpleGraph (Fin 24), K.CliqueFree 4 → Kᶜ.CliqueFree 5 →
      (∀ i j : Fin 12, i < j →
        (K.Adj (Fin.castAdd 12 i) (Fin.castAdd 12 j) ↔
          word.testBit (j.val*(j.val-1)/2+i.val) = true)) →
      (K.comap (Fin.natAdd 12 : Fin 12 → Fin 24))ᶜ.CliqueFree 4 → False) : False := by
  let joined := Fin.Embedding.append apart
  let e : Fin 24 ≃ Fin 24 := Equiv.ofBijective joined
    ⟨joined.injective, Finite.surjective_of_injective joined.injective⟩
  have el (i : Fin 12) : e (Fin.castAdd 12 i) = inner i := Fin.append_left inner outer i
  have er (i : Fin 12) : e (Fin.natAdd 12 i) = outer i := Fin.append_right inner outer i
  let K := G.comap e
  have iso : K ≃g G := SimpleGraph.Iso.comap e G
  have hK : K.CliqueFree 4 := hG.comap iso.toEmbedding.isContained
  have hKC : Kᶜ.CliqueFree 5 :=
    hC.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  have block : K.comap (Fin.natAdd 12 : Fin 12 → Fin 24) = G.comap outer := by
    ext i j
    change G.Adj (e (Fin.natAdd 12 i)) (e (Fin.natAdd 12 j)) ↔ G.Adj (outer i) (outer j)
    rw [er, er]
  refine exclude K hK hKC ?_ (by rw [block]; exact outerFree)
  intro i j hij
  change G.Adj (e (Fin.castAdd 12 i)) (e (Fin.castAdd 12 j)) ↔ _
  rw [el, el]
  exact fixed i j hij

open Classical in
/-- The regime-3 neighbourhood graphs, up to relabelling. -/
def H1 : Prop :=
  ∀ L : SimpleGraph (Fin 12), L.CliqueFree 3 → Lᶜ.CliqueFree 5 →
    (∀ v, 3 ≤ (univ.filter (L.Adj v)).card ∧ (univ.filter (L.Adj v)).card ≤ 4) →
    ((univ.filter (fun v => (univ.filter (L.Adj v)).card = 3)).card = 6 ∨
      (univ.filter (fun v => (univ.filter (L.Adj v)).card = 3)).card = 8) →
    ∃ word : Nat, (word = 0x18c64803c00a544a0 ∨ word = 0x24488cd1e20841680 ∨
        word = 0xc2d12464aa1044a0) ∧
      ∃ e : Fin 12 ≃ Fin 12, ∀ i j : Fin 12, i < j →
        (L.Adj (e i) (e j) ↔ word.testBit (j.val*(j.val-1)/2+i.val) = true)

/-- The graph with eight vertices of degree 3 admits no gluing. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ i j : Fin 12, i < j →
      (G.Adj (Fin.castAdd 12 i) (Fin.castAdd 12 j) ↔
        (0x18c64803c00a544a0 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    (G.comap (Fin.natAdd 12 : Fin 12 → Fin 24))ᶜ.CliqueFree 4 → False

/-- The first graph with six vertices of degree 3 admits no gluing. -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ i j : Fin 12, i < j →
      (G.Adj (Fin.castAdd 12 i) (Fin.castAdd 12 j) ↔
        (0x24488cd1e20841680 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    (G.comap (Fin.natAdd 12 : Fin 12 → Fin 24))ᶜ.CliqueFree 4 → False

/-- The second graph with six vertices of degree 3 admits no gluing. -/
def H4 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ i j : Fin 12, i < j →
      (G.Adj (Fin.castAdd 12 i) (Fin.castAdd 12 j) ↔
        (0xc2d12464aa1044a0 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    (G.comap (Fin.natAdd 12 : Fin 12 → Fin 24))ᶜ.CliqueFree 4 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1.H3 := by
  classical
  intro classify first second third H noK noInd T hT noTri out hdegT _hdegU hc3
  have hTc : Tᶜ.card = 12 := by rw [Finset.card_compl, Fintype.card_fin, hT]
  let inner : Fin 12 ↪ Fin 24 :=
    (T.equivFinOfCardEq hT).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))
  let outer : Fin 12 ↪ Fin 24 :=
    (Tᶜ.equivFinOfCardEq hTc).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Tᶜ))
  have hin (i : Fin 12) : inner i ∈ T := ((T.equivFinOfCardEq hT).symm i).property
  have hout (i : Fin 12) : outer i ∉ T :=
    Finset.mem_compl.mp ((Tᶜ.equivFinOfCardEq hTc).symm i).property
  have onto (x : Fin 24) (hx : x ∈ T) : ∃ i, inner i = x := by
    refine ⟨T.equivFinOfCardEq hT ⟨x, hx⟩, ?_⟩
    change (((T.equivFinOfCardEq hT).symm (T.equivFinOfCardEq hT ⟨x, hx⟩)) : Fin 24) = x
    rw [Equiv.symm_apply_apply]
  let L := H.comap inner
  have L3 : L.CliqueFree 3 := by
    intro S clique
    refine noTri (S.map inner) ?_ (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
      (SimpleGraph.Embedding.comap inner H) clique)
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    exact hin i
  have L5 : Lᶜ.CliqueFree 5 :=
    noInd.comap (SimpleGraph.Embedding.complEquiv (SimpleGraph.Embedding.comap inner H)).isContained
  have mapDeg (i : Fin 12) :
      (univ.filter (L.Adj i)).map inner = T.filter (H.Adj (inner i)) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hin j, hj⟩
    · rintro ⟨hx, hadj⟩
      obtain ⟨j, rfl⟩ := onto x hx
      exact ⟨j, hadj, rfl⟩
  have deg (i : Fin 12) :
      (univ.filter (L.Adj i)).card = (T.filter (H.Adj (inner i))).card := by
    rw [← mapDeg i, card_map]
  have hdegL : ∀ v, 3 ≤ (univ.filter (L.Adj v)).card ∧ (univ.filter (L.Adj v)).card ≤ 4 := by
    intro v
    rw [deg v]
    exact ⟨(hdegT (inner v) (hin v)).1, (hdegT (inner v) (hin v)).2.1⟩
  have mapC3 : (univ.filter (fun v => (univ.filter (L.Adj v)).card = 3)).map inner =
      T.filter (fun v => (T.filter (H.Adj v)).card = 3) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hin j, (deg j).symm.trans hj⟩
    · rintro ⟨hx, h3⟩
      obtain ⟨j, rfl⟩ := onto x hx
      exact ⟨j, (deg j).trans h3, rfl⟩
  have count : (univ.filter (fun v => (univ.filter (L.Adj v)).card = 3)).card =
      (T.filter (fun v => (T.filter (H.Adj v)).card = 3)).card := by
    rw [← mapC3, card_map]
  have hc3L : (univ.filter (fun v => (univ.filter (L.Adj v)).card = 3)).card = 6 ∨
      (univ.filter (fun v => (univ.filter (L.Adj v)).card = 3)).card = 8 := by
    rw [count]
    exact hc3
  obtain ⟨word, cases, e, fixed⟩ := classify L L3 L5 hdegL hc3L
  let inner' : Fin 12 ↪ Fin 24 := e.toEmbedding.trans inner
  have apart : Disjoint (Set.range inner') (Set.range outer) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨i, rfl⟩ ⟨j, he⟩
    exact hout j (by rw [he]; exact hin (e i))
  have edges (i j : Fin 12) (hij : i < j) :
      H.Adj (inner' i) (inner' j) ↔ word.testBit (j.val*(j.val-1)/2+i.val) = true :=
    fixed i j hij
  have outerFree : (H.comap outer)ᶜ.CliqueFree 4 := by
    intro S clique
    have mapped : Hᶜ.IsNClique 4 (S.map outer) :=
      OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv (SimpleGraph.Embedding.comap outer H)) clique
    refine out (S.map outer) (Finset.disjoint_left.mpr ?_) mapped
    intro w hw ht
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    exact hout i ht
  rcases cases with rfl | rfl | rfl
  · exact exclude_of_labels noK noInd inner' outer apart outerFree _ edges first
  · exact exclude_of_labels noK noInd inner' outer apart outerFree _ edges second
  · exact exclude_of_labels noK noInd inner' outer apart outerFree _ edges third

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1_H3_R1
