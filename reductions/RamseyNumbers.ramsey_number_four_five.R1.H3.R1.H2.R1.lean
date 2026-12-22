import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H3.R1.H2.R1 of step RamseyNumbers.ramsey_number_four_five.R1.H3.R1.H2
-- Credit: @Pampasgras
-- The relabelling in `slice` follows the Paley-17 slice reduction drafted for the degree-10 leaves (Pampasgras fleet).

/-!
# The Paley-17 slice of the degree-12 leaf with two or four internal degree-3 vertices

Put the deleted vertex `v` back: it is adjacent exactly to `T`. A vertex `x ∈ T` with three
neighbours in `T` and three outside has degree `7` in the 25-vertex graph, so its `17`
non-neighbours (all in `Fin 24`) contain no `K4` and no independent `4`-set (with `x` that would be an
independent `5`-set). They form a Ramsey `(4,4;17)` graph, which is the Paley graph on `ZMod 17`
(`H1`, word in graph6 column order: edge `(i,j)`, `i < j`, at bit `j*(j-1)/2+i` iff `j - i` is a
nonzero square mod `17`; the statement is the one of the degree-10 slices). Relabelling `x` to `0`,
its three `T`-neighbours to `1, 2, 3`, its three outside neighbours to `4, 5, 6` and the `17`
non-neighbours to `7..23` in Paley order leaves a labelled gluing problem (`H2`) in which only the
position `M` of the other eight vertices of `T` inside the Paley block is unknown; it uses no degree
or edge count, so it serves every degree-12 regime with such a vertex. `H3` is the rest of the leaf.
-/

open SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1_H2_R1

/-- Every Ramsey `(4,4;17)` graph is the Paley graph on `ZMod 17`, up to relabelling. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 17), G.CliqueFree 4 → Gᶜ.CliqueFree 4 →
    ∃ e : Fin 17 ≃ Fin 17, ∀ i j : Fin 17, i < j →
      (G.Adj (e i) (e j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)

/-- The labelled gluing problem of the slice: pivot `0`, `T`-neighbours `1..3`, outside
neighbours `4..6`, Paley block `7..23`, the rest of `T` an eight-set `M` of the block. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 8 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    False

open Classical in
/-- The rest of the leaf: no vertex of `T` has three neighbours in `T` and three outside. -/
def H3 : Prop :=
  ∀ (H : SimpleGraph (Fin 24)), H.CliqueFree 4 → Hᶜ.CliqueFree 5 →
    ∀ T : Finset (Fin 24), T.card = 12 →
    (∀ S ⊆ T, ¬ H.IsNClique 3 S) → (∀ S, Disjoint S T → ¬ Hᶜ.IsNClique 4 S) →
    (∀ v ∈ T, 3 ≤ (T.filter (H.Adj v)).card ∧ (T.filter (H.Adj v)).card ≤ 4 ∧
      ((univ \ T).filter (H.Adj v)).card ≤ 8) →
    (∀ u ∈ univ \ T, 4 ≤ (T.filter (H.Adj u)).card ∧
      3 ≤ ((univ \ T).filter (H.Adj u)).card ∧ ((univ \ T).filter (H.Adj u)).card ≤ 8) →
    ((T.filter (fun v => (T.filter (H.Adj v)).card = 3)).card = 2 ∨
     (T.filter (fun v => (T.filter (H.Adj v)).card = 3)).card = 4) →
    (∀ v ∈ T, (T.filter (H.Adj v)).card = 3 → ((univ \ T).filter (H.Adj v)).card ≠ 3) →
    False

lemma low24 (v : Fin 24) (h : v.val < 7) : v = Fin.castAdd 17 (⟨v.val, h⟩ : Fin 7) := Fin.ext rfl

lemma high24 (v : Fin 24) (h : 7 ≤ v.val) :
    v = Fin.natAdd 7 (⟨v.val - 7, by omega⟩ : Fin 17) := Fin.ext (by simp; omega)

lemma low7 (i : Fin 7) (h : i.val < 4) : i = Fin.castAdd 3 (⟨i.val, h⟩ : Fin 4) := Fin.ext rfl

lemma high7 (i : Fin 7) (h : 4 ≤ i.val) :
    i = Fin.natAdd 4 (⟨i.val - 4, by omega⟩ : Fin 3) := Fin.ext (by simp; omega)

lemma zero4 (j : Fin 4) (h : j.val = 0) : j = Fin.castAdd 3 (0 : Fin 1) := Fin.ext (by simp [h])

lemma high4 (j : Fin 4) (h : 1 ≤ j.val) :
    j = Fin.natAdd 1 (⟨j.val - 1, by omega⟩ : Fin 3) := Fin.ext (by simp; omega)

open Classical in
/-- The slice: a vertex of `T` with three neighbours in `T` and three outside. -/
lemma slice (classify : H1) (glue : H2) (H : SimpleGraph (Fin 24))
    (hK : H.CliqueFree 4) (hI : Hᶜ.CliqueFree 5) (T : Finset (Fin 24)) (hT : T.card = 12)
    (hTri : ∀ S ⊆ T, ¬ H.IsNClique 3 S) (hInd : ∀ S, Disjoint S T → ¬ Hᶜ.IsNClique 4 S)
    (x : Fin 24) (hx : x ∈ T) (h3 : (T.filter (H.Adj x)).card = 3)
    (h3' : ((univ \ T).filter (H.Adj x)).card = 3) : False := by
  set A := T.filter (H.Adj x) with hAdef
  set B := (univ \ T).filter (H.Adj x) with hBdef
  have memA (v : Fin 24) : v ∈ A ↔ v ∈ T ∧ H.Adj x v := by rw [hAdef]; simp
  have memB (v : Fin 24) : v ∈ B ↔ v ∉ T ∧ H.Adj x v := by rw [hBdef]; simp
  set X := univ.filter (fun v : Fin 24 => v ≠ x ∧ ¬ H.Adj x v) with hXdef
  have memX (v : Fin 24) : v ∈ X ↔ v ≠ x ∧ ¬ H.Adj x v := by rw [hXdef]; simp
  have xA : x ∉ A := fun h => H.irrefl ((memA x).mp h).2
  have xB : x ∉ B := fun h => H.irrefl ((memB x).mp h).2
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro v hA hB; exact ((memB v).mp hB).1 ((memA v).mp hA).1
  have hXeq : X = (insert x (A ∪ B))ᶜ := by
    ext v
    simp only [memX, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_union, memA, memB]
    constructor
    · rintro ⟨hne, hn⟩; push Not; exact ⟨hne, fun _ h => hn h, fun _ h => hn h⟩
    · intro h; push Not at h
      refine ⟨h.1, fun hadj => ?_⟩
      by_cases hvT : v ∈ T
      · exact h.2.1 hvT hadj
      · exact h.2.2 hvT hadj
  have hP : (insert x (A ∪ B)).card = 7 := by
    rw [Finset.card_insert_of_notMem (by simp [xA, xB]), Finset.card_union_of_disjoint hAB, h3, h3']
  have hX : X.card = 17 := by
    rw [hXeq, Finset.card_compl, hP, Fintype.card_fin]
  have notAdjX (v : Fin 24) (hv : v ∈ X) : ¬ H.Adj x v := ((memX v).mp hv).2
  -- the rest of `T` lies in `X`
  have hTX : (T ∩ X).card = 8 := by
    have hsplit : T = insert x A ∪ (T ∩ X) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, memA, Finset.mem_inter, memX]
      constructor
      · intro hv
        by_cases hvx : v = x
        · exact Or.inl (Or.inl hvx)
        · by_cases hadj : H.Adj x v
          · exact Or.inl (Or.inr ⟨hv, hadj⟩)
          · exact Or.inr ⟨hv, hvx, hadj⟩
      · rintro ((rfl | ⟨hv, _⟩) | ⟨hv, _⟩)
        · exact hx
        · exact hv
        · exact hv
    have hdisj : Disjoint (insert x A) (T ∩ X) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      have hvX := ((memX v).mp (Finset.mem_inter.mp hv').2)
      rcases Finset.mem_insert.mp hv with rfl | hA
      · exact hvX.1 rfl
      · exact hvX.2 ((memA v).mp hA).2
    have hc := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem xA, h3, hT] at hc
    omega
  -- enumerations
  let one : Fin 1 ↪ Fin 24 := ⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩
  let enumA : Fin 3 ↪ Fin 24 :=
    (A.equivFinOfCardEq h3).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have hAm (a : Fin 3) : enumA a ∈ A := ((A.equivFinOfCardEq h3).symm a).property
  let enumB : Fin 3 ↪ Fin 24 :=
    (B.equivFinOfCardEq h3').symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  have hBm (b : Fin 3) : enumB b ∈ B := ((B.equivFinOfCardEq h3').symm b).property
  let enumX : Fin 17 ↪ Fin 24 :=
    (X.equivFinOfCardEq hX).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ X))
  have hXm (k : Fin 17) : enumX k ∈ X := ((X.equivFinOfCardEq hX).symm k).property
  -- the Paley order on the non-neighbours
  let O := H.comap enumX
  let embO : O ↪g H := SimpleGraph.Embedding.comap enumX H
  have oFree : O.CliqueFree 4 := hK.comap embO.isContained
  have oCompFree : Oᶜ.CliqueFree 4 := by
    intro S hS
    have mapped : Hᶜ.IsNClique 4 (S.map enumX) :=
      OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embO) hS
    apply hI (insert x (S.map enumX))
    refine mapped.insert ?_
    intro w hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hw
    have hk := (memX _).mp (hXm k)
    exact ⟨fun h => hk.1 h.symm, hk.2⟩
  obtain ⟨e, paley⟩ := classify O oFree oCompFree
  let outer : Fin 17 ↪ Fin 24 := e.toEmbedding.trans enumX
  have hOut (k : Fin 17) : outer k ∈ X := hXm (e k)
  have apart1 : Disjoint (Set.range one) (Set.range enumA) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨z, rfl⟩ ⟨a, ha⟩
    have hax : enumA a = x := ha
    exact xA (hax ▸ hAm a)
  let in1 : Fin (1 + 3) ↪ Fin 24 := Fin.Embedding.append apart1
  have in1_x (z : Fin 1) : in1 (Fin.castAdd 3 z) = x := Fin.append_left one enumA z
  have in1_A (a : Fin 3) : in1 (Fin.natAdd 1 a) = enumA a := Fin.append_right one enumA a
  have in1_mem (j : Fin 4) : in1 j = x ∨ in1 j ∈ A := by
    by_cases h : j.val = 0
    · rw [zero4 j h, in1_x]; exact Or.inl rfl
    · rw [high4 j (by omega), in1_A]; exact Or.inr (hAm _)
  have apart2 : Disjoint (Set.range in1) (Set.range enumB) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨j, rfl⟩ ⟨b, hb⟩
    rcases in1_mem j with h | h
    · rw [h] at hb; exact xB (hb ▸ hBm b)
    · exact Finset.disjoint_left.mp hAB h (hb ▸ hBm b)
  let inner : Fin (4 + 3) ↪ Fin 24 := Fin.Embedding.append apart2
  have inner_1 (j : Fin 4) : inner (Fin.castAdd 3 j) = in1 j := Fin.append_left in1 enumB j
  have inner_B (b : Fin 3) : inner (Fin.natAdd 4 b) = enumB b := Fin.append_right in1 enumB b
  have innerNotX (i : Fin 7) : inner i ∉ X := by
    intro hX'
    have hX'' := (memX _).mp hX'
    by_cases h : i.val < 4
    · rw [low7 i h, inner_1] at hX''
      rcases in1_mem ⟨i.val, h⟩ with h' | h'
      · exact hX''.1 h'
      · exact hX''.2 ((memA _).mp h').2
    · rw [high7 i (by omega), inner_B] at hX''
      exact hX''.2 ((memB _).mp (hBm _)).2
  have apart : Disjoint (Set.range inner) (Set.range outer) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨i, rfl⟩ ⟨k, hk⟩
    exact innerNotX i (hk ▸ hOut k)
  let joined : Fin (7 + 17) ↪ Fin 24 := Fin.Embedding.append apart
  let σ : Fin 24 ≃ Fin 24 := Equiv.ofBijective joined
    ⟨joined.injective, Finite.surjective_of_injective joined.injective⟩
  have σl (i : Fin 7) : σ (Fin.castAdd 17 i) = inner i := Fin.append_left inner outer i
  have σr (k : Fin 17) : σ (Fin.natAdd 7 k) = outer k := Fin.append_right inner outer k
  let K := H.comap σ
  let embK : K ↪g H := SimpleGraph.Embedding.comap σ.toEmbedding H
  have iso : K ≃g H := SimpleGraph.Iso.comap σ H
  have hK' : K.CliqueFree 4 := hK.comap iso.toEmbedding.isContained
  have hI' : Kᶜ.CliqueFree 5 :=
    hI.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  -- facts about the relabelling
  have σ0 (v : Fin 24) (h : v.val = 0) : σ v = x := by
    have hv : v = Fin.castAdd 17 (Fin.castAdd 3 (Fin.castAdd 3 (0 : Fin 1))) := Fin.ext (by simp [h])
    rw [hv, σl, inner_1, in1_x]
  have σA (v : Fin 24) (h1 : 1 ≤ v.val) (h3 : v.val ≤ 3) : σ v ∈ A := by
    have hv : v = Fin.castAdd 17 (Fin.castAdd 3 (Fin.natAdd 1 (⟨v.val - 1, by omega⟩ : Fin 3))) :=
      Fin.ext (by simp; omega)
    rw [hv, σl, inner_1, in1_A]
    exact hAm _
  have σB (v : Fin 24) (h4 : 4 ≤ v.val) (h6 : v.val ≤ 6) : σ v ∈ B := by
    have hv : v = Fin.castAdd 17 (Fin.natAdd 4 (⟨v.val - 4, by omega⟩ : Fin 3)) :=
      Fin.ext (by simp; omega)
    rw [hv, σl, inner_B]
    exact hBm _
  have σX (v : Fin 24) (h7 : 7 ≤ v.val) : σ v ∈ X := by
    rw [high24 v h7, σr]; exact hOut _
  have σXinv (v : Fin 24) (h : σ v ∈ X) : 7 ≤ v.val := by
    by_contra hlt
    have hX' := (memX _).mp h
    by_cases h0 : v.val = 0
    · exact hX'.1 (σ0 v h0)
    · by_cases h3 : v.val ≤ 3
      · exact hX'.2 ((memA _).mp (σA v (by omega) h3)).2
      · exact hX'.2 ((memB _).mp (σB v (by omega) (by omega))).2
  have adj0 : ∀ v : Fin 24, K.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6 := by
    intro v
    change H.Adj (σ 0) (σ v) ↔ _
    rw [σ0 0 rfl]
    by_cases h0 : v.val = 0
    · rw [σ0 v h0]; simp only [SimpleGraph.irrefl, false_iff]; omega
    · by_cases h3 : v.val ≤ 3
      · simp only [((memA _).mp (σA v (by omega) h3)).2, true_iff]; omega
      · by_cases h6 : v.val ≤ 6
        · simp only [((memB _).mp (σB v (by omega) h6)).2, true_iff]; omega
        · simp only [notAdjX _ (σX v (by omega)), false_iff]; omega
  have block : ∀ i j : Fin 17, i < j →
      (K.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true) := by
    intro i j hij
    change H.Adj (σ (Fin.natAdd 7 i)) (σ (Fin.natAdd 7 j)) ↔ _
    rw [σr, σr]
    exact paley i j hij
  -- the position of the rest of `T`
  let M := univ.filter (fun v : Fin 24 => 7 ≤ v.val ∧ σ v ∈ T)
  have memM (v : Fin 24) : v ∈ M ↔ 7 ≤ v.val ∧ σ v ∈ T := by simp [M]
  have hMpos : ∀ v ∈ M, 7 ≤ v.val := fun v hv => ((memM v).mp hv).1
  have hMcard : M.card = 8 := by
    have hmap : M.map σ.toEmbedding = T ∩ X := by
      ext w
      simp only [Finset.mem_map, Finset.mem_inter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨h7, hT'⟩ := (memM v).mp hv
        exact ⟨hT', σX v h7⟩
      · rintro ⟨hT', hX'⟩
        refine ⟨σ.symm w, (memM _).mpr ⟨σXinv _ (by simpa using hX'), by simpa using hT'⟩, by simp⟩
    rw [← Finset.card_map σ.toEmbedding, hmap, hTX]
  have tri : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ K.IsNClique 3 S := by
    intro S hS hcl
    apply hTri (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique embK hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    rcases hS v hv with h | h
    · by_cases h0 : v.val = 0
      · change σ v ∈ T; rw [σ0 v h0]; exact hx
      · exact ((memA _).mp (σA v (by omega) (by omega))).1
    · exact ((memM v).mp h).2
  have ind : ∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Kᶜ.IsNClique 4 S := by
    intro S hS hcl
    apply hInd (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embK) hcl)
    rw [Finset.disjoint_left]
    intro w hw hwT
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨h4, hnM⟩ := hS v hv
    by_cases h6 : v.val ≤ 6
    · exact ((memB _).mp (σB v h4 h6)).1 hwT
    · exact hnM ((memM v).mpr ⟨by omega, hwT⟩)
  exact glue K hK' hI' adj0 block M hMpos hMcard tri ind

open Classical in
theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1.H2 := by
  intro classify glue rest H hK hI T hT hTri hInd hTdeg hUdeg hc3
  by_cases hs : ∃ x ∈ T, (T.filter (H.Adj x)).card = 3 ∧ ((univ \ T).filter (H.Adj x)).card = 3
  · obtain ⟨x, hx, h3, h3'⟩ := hs
    exact slice classify glue H hK hI T hT hTri hInd x hx h3 h3'
  · exact rest H hK hI T hT hTri hInd hTdeg hUdeg hc3
      (fun x hx h3 h3' => hs ⟨x, hx, h3, h3'⟩)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1_H2_R1
