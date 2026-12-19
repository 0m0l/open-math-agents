import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# A vertex of degree six in the dense minimum-degree-two regime, pivot with r0 >= 5

Put the deleted vertex back: it is adjacent to all of `L = {0..9}`. A vertex `x` of `L` of degree
`6` then has degree `7`, and its `17` non-neighbours (all outside `{x} ∪ N(x)`, the deleted vertex
excluded) contain no `K4` and no independent `4`-set (with `x` that would be an independent
`5`-set). So they form a Ramsey `(4,4;17)` graph, which is the Paley graph on `ZMod 17` (`H1`, word
in graph6 column order: edge `(i,j)`, `i < j`, at bit `j*(j-1)/2+i` iff `j - i` is a nonzero square
mod `17`). Relabelling `x` to `0`, its neighbours to `1..6` and its non-neighbours to `7..23` in
Paley order leaves a labelled gluing problem (`H2`): `L` becomes any triangle-free ten-set through
`0` whose complement has no independent four-set, in which `0` has at least two neighbours. `H2`
uses no edge count, so it serves every minimum-degree-two regime; it contains the pivot case `r0 = 4`. `H3` is the rest of this step
(pivot with at least five outside neighbours): every vertex of `L` has degree at least `7`.
Statements and proof of `main` adapted from fleet worker r45-a3 (stage-2 draft for `R1.H2.R1.H1.R1.H3`),
as re-targeted by r45-a2 for `R1.H2.R1.H1.R1.H2.R1.H3`.
-/

open SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H4_R1_H3_R1

/-- Every Ramsey `(4,4;17)` graph is the Paley graph on `ZMod 17`, up to relabelling. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 17), G.CliqueFree 4 → Gᶜ.CliqueFree 4 →
    ∃ e : Fin 17 ≃ Fin 17, ∀ i j : Fin 17, i < j →
      (G.Adj (e i) (e j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)

/-- A vertex of degree six with at least two neighbours in `L`, whose non-neighbours carry Paley 17,
lies in no admissible ten-set. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ L : Finset (Fin 24), 0 ∈ L → L.card = 10 →
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ Finset.univ \ L, ¬ Gᶜ.IsNClique 4 S) →
    2 ≤ (L.filter (G.Adj 0)).card →
    False

/-- The rest of the step: the pivot has at least five outside neighbours and every vertex of `L`
has degree at least seven. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (5 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card; s = 32 ∨ s = 34 ∨ s = 36) →
    False

lemma split24 (v : Fin 24) :
    (∃ i : Fin 7, v = Fin.castAdd 17 i) ∨ (∃ k : Fin 17, v = Fin.natAdd 7 k) := by
  by_cases h : v.val < 7
  · exact Or.inl ⟨⟨v.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨v.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩

lemma split7 (i : Fin 7) :
    (∃ a : Fin 1, i = Fin.castAdd 6 a) ∨ (∃ b : Fin 6, i = Fin.natAdd 1 b) := by
  by_cases h : i.val < 1
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩

/-- A vertex of `L` of degree six, in plain hypotheses. -/
lemma slice (classify : H1) (glue : H2) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (hTri : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S)
    (hInd : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S)
    (x : Fin 24) (hx : x.val < 10) (h6 : G.degree x = 6)
    (hdeg : 2 ≤ ((Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj x)).card) :
    False := by
  classical
  set N := G.neighborFinset x with hNdef
  have hN : N.card = 6 := by rw [hNdef, SimpleGraph.card_neighborFinset_eq_degree, h6]
  have memN (v : Fin 24) : v ∈ N ↔ G.Adj x v := by rw [hNdef, SimpleGraph.mem_neighborFinset]
  have xN : x ∉ N := fun h => G.irrefl ((memN x).mp h)
  set X := (Finset.univ.erase x) \ N with hXdef
  have memX (v : Fin 24) : v ∈ X ↔ v ≠ x ∧ ¬ G.Adj x v := by
    rw [hXdef, Finset.mem_sdiff, Finset.mem_erase, memN]; simp
  have hX : X.card = 17 := by
    have hsub : N ⊆ Finset.univ.erase x := by
      intro v hv; rw [Finset.mem_erase]; exact ⟨fun h => xN (h ▸ hv), Finset.mem_univ v⟩
    rw [hXdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Finset.card_erase_of_mem (Finset.mem_univ x), hN]
    simp
  let first : Fin 1 ↪ Fin 24 := ⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩
  let enumN : Fin 6 ↪ Fin 24 :=
    (N.equivFinOfCardEq hN).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ N))
  have hNm (b : Fin 6) : enumN b ∈ N := ((N.equivFinOfCardEq hN).symm b).property
  let enumX : Fin 17 ↪ Fin 24 :=
    (X.equivFinOfCardEq hX).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ X))
  have hXm (k : Fin 17) : enumX k ∈ X := ((X.equivFinOfCardEq hX).symm k).property
  -- the Paley order on the non-neighbours
  let O := G.comap enumX
  let embO : O ↪g G := SimpleGraph.Embedding.comap enumX G
  have oFree : O.CliqueFree 4 := hK.comap embO.isContained
  have oCompFree : Oᶜ.CliqueFree 4 := by
    intro S hS
    have mapped : Gᶜ.IsNClique 4 (S.map enumX) :=
      OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embO) hS
    apply hI (insert x (S.map enumX))
    refine mapped.insert ?_
    intro w hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hne, hna⟩ := (memX _).mp (hXm k)
    exact ⟨fun h => hne h.symm, hna⟩
  obtain ⟨e, paley⟩ := classify O oFree oCompFree
  let outer : Fin 17 ↪ Fin 24 := e.toEmbedding.trans enumX
  have hOut (k : Fin 17) : outer k ∈ X := hXm (e k)
  have apart1 : Disjoint (Set.range first) (Set.range enumN) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 : enumN b = x := hb
    exact xN (h1 ▸ hNm b)
  let inner : Fin (1 + 6) ↪ Fin 24 := Fin.Embedding.append apart1
  have inner_first (a : Fin 1) : inner (Fin.castAdd 6 a) = x := Fin.append_left first enumN a
  have inner_N (b : Fin 6) : inner (Fin.natAdd 1 b) = enumN b := Fin.append_right first enumN b
  have innerNotX (i : Fin 7) : inner i ∉ X := by
    rcases split7 i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [inner_first]; intro hx'; exact ((memX _).mp hx').1 rfl
    · rw [inner_N]; intro hx'; exact ((memX _).mp hx').2 ((memN _).mp (hNm b))
  have apart : Disjoint (Set.range inner) (Set.range outer) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨i, rfl⟩ ⟨k, hk⟩
    exact innerNotX i (hk ▸ hOut k)
  let joined : Fin (7 + 17) ↪ Fin 24 := Fin.Embedding.append apart
  let σ : Fin 24 ≃ Fin 24 := Equiv.ofBijective joined
    ⟨joined.injective, Finite.surjective_of_injective joined.injective⟩
  have σl (i : Fin 7) : σ (Fin.castAdd 17 i) = inner i := Fin.append_left inner outer i
  have σr (k : Fin 17) : σ (Fin.natAdd 7 k) = outer k := Fin.append_right inner outer k
  let K := G.comap σ
  let embK : K ↪g G := SimpleGraph.Embedding.comap σ.toEmbedding G
  have iso : K ≃g G := SimpleGraph.Iso.comap σ G
  have hK' : K.CliqueFree 4 := hK.comap iso.toEmbedding.isContained
  have hI' : Kᶜ.CliqueFree 5 :=
    hI.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  have σ0 : σ 0 = x := by
    have h : (0 : Fin 24) = Fin.castAdd 17 (Fin.castAdd 6 (0 : Fin 1)) := Fin.ext rfl
    rw [h, σl, inner_first]
  have adj0 : ∀ v : Fin 24, K.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6 := by
    intro v
    change G.Adj (σ 0) (σ v) ↔ _
    rw [σ0]
    rcases split24 v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · rcases split7 i with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [σl, inner_first]
        have hv : (Fin.castAdd 17 (Fin.castAdd 6 a)).val = a.val := rfl
        have ha : a.val = 0 := by omega
        rw [hv, ha]
        constructor
        · intro h; exact absurd h G.irrefl
        · intro h; omega
      · rw [σl, inner_N]
        have hv : (Fin.castAdd 17 (Fin.natAdd 1 b)).val = 1 + b.val := rfl
        rw [hv]
        have hb := b.isLt
        constructor
        · intro _; omega
        · intro _; exact (memN _).mp (hNm b)
    · rw [σr]
      have hv : (Fin.natAdd 7 k).val = 7 + k.val := rfl
      rw [hv]
      constructor
      · intro h; exact absurd h ((memX _).mp (hOut k)).2
      · intro h; omega
  have block : ∀ i j : Fin 17, i < j →
      (K.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true) := by
    intro i j hij
    change G.Adj (σ (Fin.natAdd 7 i)) (σ (Fin.natAdd 7 j)) ↔ _
    rw [σr, σr]
    exact paley i j hij
  let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
  let L' := L.map σ.symm.toEmbedding
  have memL' (v : Fin 24) : v ∈ L' ↔ (σ v).val < 10 := by
    constructor
    · intro hv
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hv
      simpa [L] using hm
    · intro hv
      exact Finset.mem_map.mpr ⟨σ v, by simpa [L] using hv, by simp⟩
  have h0 : (0 : Fin 24) ∈ L' := by rw [memL', σ0]; exact hx
  have hcard : L'.card = 10 := by rw [Finset.card_map]; decide
  have tri : ∀ S ⊆ L', ¬ K.IsNClique 3 S := by
    intro S hS hcl
    apply hTri (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique embK hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (memL' v).mp (hS hv)
  have ind : ∀ S ⊆ Finset.univ \ L', ¬ Kᶜ.IsNClique 4 S := by
    intro S hS hcl
    apply hInd (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embK) hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hnot : v ∉ L' := (Finset.mem_sdiff.mp (hS hv)).2
    rw [memL'] at hnot
    change 10 ≤ (σ v).val
    omega
  have hdegK : 2 ≤ (L'.filter (K.Adj 0)).card := by
    have heq : L'.filter (K.Adj 0) = (L.filter (G.Adj x)).map σ.symm.toEmbedding := by
      ext v
      constructor
      · intro hv
        obtain ⟨hvL, hadj⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_map.mpr ⟨σ v, Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
        · simpa [L] using (memL' v).mp hvL
        · have h' : G.Adj (σ 0) (σ v) := hadj
          rwa [σ0] at h'
      · intro hv
        obtain ⟨a, ha, hav⟩ := Finset.mem_map.mp hv
        obtain ⟨haL, hadj⟩ := Finset.mem_filter.mp ha
        subst hav
        refine Finset.mem_filter.mpr ⟨(memL' _).mpr ?_, ?_⟩
        · simpa [L] using haL
        · change G.Adj (σ 0) (σ (σ.symm a))
          rw [σ0]; simpa using hadj
    rw [heq, Finset.card_map]; exact hdeg
  exact glue K hK' hI' adj0 block L' h0 hcard tri ind hdegK

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro classify glue rest G inst hK hI L M7 R hTri hInd h01 h02 hn12 hM7 hLdeg hR0 hLR hM7deg
    hRdeg hRLdeg hsum
  by_cases h7 : ∀ v ∈ L, 7 ≤ G.degree v
  · exact rest G hK hI hTri hInd h01 h02 hn12 hM7 hLdeg hR0
      (fun v hv => ⟨(hLR v hv).1, (hLR v hv).2.1, h7 v hv⟩) hM7deg hRdeg hRLdeg hsum
  · push Not at h7
    obtain ⟨x, hx, hlt⟩ := h7
    have h6 : G.degree x = 6 := by have := (hLR x hx).2.2; omega
    have hxv : x.val < 10 := by simpa [L] using hx
    exact slice classify glue G hK hI hTri hInd x hxv h6 (hLdeg x hx).1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H4_R1_H3_R1
