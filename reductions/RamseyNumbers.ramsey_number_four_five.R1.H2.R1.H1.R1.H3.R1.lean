import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H3.R1 of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H3
-- Credit: @Pampasgras
-- Relabelling pattern adapted from exclude_of_labels in reductions/RamseyNumbers.ramsey_number_four_five.R1.H1.R1.lean

/-!
# The Paley-17 slice of the middle minimum-degree-two regime

Put the deleted vertex back: it is adjacent to all of `L = {0..9}`. The pivot `0` then has
neighbours `1`, `2` and the `r0 = |N(0) ∩ R|` outside neighbours, and its non-neighbours
`M7 ∪ (R \ N(0))` (`21 - r0` vertices) contain no `K4` and no independent `4`-set (with `0` that
would be an independent `5`-set). For `r0 = 4` they form a Ramsey `(4,4;17)` graph, which is the
Paley graph on `ZMod 17` (`H1`, word in graph6 column order: edge `(i,j)`, `i < j`, at bit
`j*(j-1)/2+i` iff `j - i` is a nonzero square mod `17`). Relabelling the pivot to `0`, its two
`L`-neighbours to `1, 2`, its four outside neighbours to `3..6` and the `17` non-neighbours to
`7..23` in Paley order leaves a labelled gluing problem (`H2`) in which only the position `M` of
`M7` inside the Paley block is unknown; it uses no edge count, so it serves every
minimum-degree-two regime. `H3` is the rest of the leaf, `r0 ≥ 5`.
-/

open SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H3_R1

/-- Every Ramsey `(4,4;17)` graph is the Paley graph on `ZMod 17`, up to relabelling. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 17), G.CliqueFree 4 → Gᶜ.CliqueFree 4 →
    ∃ e : Fin 17 ≃ Fin 17, ∀ i j : Fin 17, i < j →
      (G.Adj (e i) (e j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)

/-- The labelled gluing problem of the slice `r0 = 4` has no solution. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 7 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 3 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 3 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    False

/-- The rest of the leaf: the pivot has at least five outside neighbours. -/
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
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 30 →
    False

lemma split24 (v : Fin 24) :
    (∃ i : Fin 7, v = Fin.castAdd 17 i) ∨ (∃ k : Fin 17, v = Fin.natAdd 7 k) := by
  by_cases h : v.val < 7
  · exact Or.inl ⟨⟨v.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨v.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩

lemma split7 (i : Fin 7) :
    (∃ a : Fin 3, i = Fin.castAdd 4 a) ∨ (∃ b : Fin 4, i = Fin.natAdd 3 b) := by
  by_cases h : i.val < 3
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - 3, by omega⟩, Fin.ext (by simp; omega)⟩

/-- The slice `r0 = 4`, in plain hypotheses. -/
lemma slice (classify : H1) (glue : H2) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (hTri : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S)
    (hInd : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S)
    (h01 : G.Adj 0 1) (h02 : G.Adj 0 2)
    (hM7 : ∀ x ∈ Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10), ¬ G.Adj 0 x)
    (h4 : ((Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj 0)).card = 4) :
    False := by
  classical
  set A := (Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj 0) with hAdef
  have memA (v : Fin 24) : v ∈ A ↔ 10 ≤ v.val ∧ G.Adj 0 v := by
    rw [hAdef]; simp
  -- the seventeen non-neighbours of the pivot
  set X := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v ∉ A) with hXdef
  have memX (v : Fin 24) : v ∈ X ↔ 3 ≤ v.val ∧ v ∉ A := by
    rw [hXdef]; simp
  have hX : X.card = 17 := by
    have hsplit : (Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val)) = X ∪ A := by
      ext v
      simp only [Finset.mem_union, memX, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; by_cases hv : v ∈ A
        · exact Or.inr hv
        · exact Or.inl ⟨h, hv⟩
      · rintro (h | h)
        · exact h.1
        · have := ((memA v).mp h).1; omega
    have hdisj : Disjoint X A := by
      rw [Finset.disjoint_left]; intro v hv hA; exact ((memX v).mp hv).2 hA
    have h21 : (Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val)).card = 21 := by decide
    rw [hsplit, Finset.card_union_of_disjoint hdisj, h4] at h21
    omega
  have notAdjX (v : Fin 24) (hv : v ∈ X) : ¬ G.Adj 0 v := by
    obtain ⟨h3, hnA⟩ := (memX v).mp hv
    by_cases h10 : 10 ≤ v.val
    · exact fun hadj => hnA ((memA v).mpr ⟨h10, hadj⟩)
    · exact hM7 v (by simp; omega)
  -- enumerations
  let first : Fin 3 ↪ Fin 24 :=
    ⟨fun a => ⟨a.val, by omega⟩, by intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hfirst (a : Fin 3) : (first a).val = a.val := rfl
  let enumA : Fin 4 ↪ Fin 24 :=
    (A.equivFinOfCardEq h4).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have hA (b : Fin 4) : enumA b ∈ A := ((A.equivFinOfCardEq h4).symm b).property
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
    -- add the pivot: an independent 5-set
    apply hI (insert 0 (S.map enumX))
    refine mapped.insert ?_
    intro w hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hw
    refine ⟨?_, notAdjX _ (hXm k)⟩
    intro h0
    have := ((memX _).mp (hXm k)).1
    rw [← h0] at this
    simp at this
  obtain ⟨e, paley⟩ := classify O oFree oCompFree
  let outer : Fin 17 ↪ Fin 24 := e.toEmbedding.trans enumX
  have hOut (k : Fin 17) : outer k ∈ X := hXm (e k)
  have apart1 : Disjoint (Set.range first) (Set.range enumA) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨a, rfl⟩ ⟨b, hb⟩
    have h10 := ((memA _).mp (hA b)).1
    rw [hb, hfirst] at h10
    omega
  let inner : Fin (3 + 4) ↪ Fin 24 := Fin.Embedding.append apart1
  have inner_first (a : Fin 3) : inner (Fin.castAdd 4 a) = first a := Fin.append_left first enumA a
  have inner_A (b : Fin 4) : inner (Fin.natAdd 3 b) = enumA b := Fin.append_right first enumA b
  have innerNotX (i : Fin 7) : inner i ∉ X := by
    rcases split7 i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [inner_first]; intro hx; have := ((memX _).mp hx).1; rw [hfirst] at this; omega
    · rw [inner_A]; intro hx; exact ((memX _).mp hx).2 (hA b)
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
  -- facts about the relabelling
  have σlow (v : Fin 24) (hv : v.val < 3) : (σ v).val = v.val := by
    rcases split24 v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · rcases split7 i with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [σl, inner_first, hfirst]; rfl
      · simp at hv
    · simp at hv; omega
  have σA (v : Fin 24) (h3 : 3 ≤ v.val) (h6 : v.val ≤ 6) : σ v ∈ A := by
    rcases split24 v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · rcases split7 i with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · simp at h3; omega
      · rw [σl, inner_A]; exact hA b
    · simp at h6; omega
  have σX (v : Fin 24) (h7 : 7 ≤ v.val) : σ v ∈ X := by
    rcases split24 v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · simp at h7; omega
    · rw [σr]; exact hOut k
  have σ0 : σ 0 = 0 := Fin.ext (by rw [σlow 0 (by decide)])
  have adj0 : ∀ v : Fin 24, K.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6 := by
    intro v
    change G.Adj (σ 0) (σ v) ↔ _
    rw [σ0]
    by_cases h3 : v.val < 3
    · have hv := σlow v h3
      have : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
      rcases this with h | h | h
      · have : σ v = 0 := Fin.ext (by rw [hv, h]; rfl)
        rw [this]; simp [h]
      · have : σ v = 1 := Fin.ext (by rw [hv, h]; rfl)
        rw [this]; simp [h, h01]
      · have : σ v = 2 := Fin.ext (by rw [hv, h]; rfl)
        rw [this]; simp [h, h02]
    · by_cases h6 : v.val ≤ 6
      · have := ((memA _).mp (σA v (by omega) h6)).2
        simp only [this, true_iff]; omega
      · have := notAdjX _ (σX v (by omega))
        simp only [this, false_iff]; omega
  have block : ∀ i j : Fin 17, i < j →
      (K.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true) := by
    intro i j hij
    change G.Adj (σ (Fin.natAdd 7 i)) (σ (Fin.natAdd 7 j)) ↔ _
    rw [σr, σr]
    exact paley i j hij
  -- the position of M7
  let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
  let M := M7.map σ.symm.toEmbedding
  have memM (v : Fin 24) : v ∈ M ↔ σ v ∈ M7 := by
    constructor
    · intro hv
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hv
      simpa using hm
    · intro hv
      exact Finset.mem_map.mpr ⟨σ v, hv, by simp⟩
  have hMpos : ∀ v ∈ M, 7 ≤ v.val := by
    intro v hv
    have hm := (memM v).mp hv
    simp only [M7, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    by_contra hlt
    by_cases h3 : v.val < 3
    · rw [σlow v h3] at hm; omega
    · have := ((memA _).mp (σA v (by omega) (by omega))).1; omega
  have hMcard : M.card = 7 := by
    rw [Finset.card_map]; decide
  have tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 3 ∨ v ∈ M) → ¬ K.IsNClique 3 S := by
    intro S hS hcl
    apply hTri (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique embK hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hS v hv with h | h
    · change (σ v).val < 10; rw [σlow v h]; omega
    · have hm := (memM v).mp h
      simp only [M7, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.2
  have ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 3 ≤ v.val ∧ v ∉ M) → ¬ Kᶜ.IsNClique 4 S := by
    intro S hS hcl
    apply hInd (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embK) hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨h3, hnM⟩ := hS v hv
    by_cases h6 : v.val ≤ 6
    · exact ((memA _).mp (σA v h3 h6)).1
    · have hx := (memX _).mp (σX v (by omega))
      have hn7 : σ v ∉ M7 := fun h => hnM ((memM v).mpr h)
      simp only [M7, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hn7
      exact hn7 hx.1
  exact glue K hK' hI' adj0 block M hMpos hMcard tri ind

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1.H3 := by
  intro classify glue rest G inst hK hI L M7 R hTri hInd h01 h02 hn12 hM7 hLdeg hR0 hLR hM7deg
    hRdeg hRLdeg hsum
  by_cases h5 : 5 ≤ (R.filter (G.Adj 0)).card
  · exact rest G hK hI hTri hInd h01 h02 hn12 hM7 hLdeg ⟨h5, hR0.2⟩ hLR hM7deg hRdeg hRLdeg hsum
  · have h4 : (R.filter (G.Adj 0)).card = 4 := by have := hR0.1; omega
    exact slice classify glue G hK hI hTri hInd h01 h02 hM7 h4

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H3_R1
