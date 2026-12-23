import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# A vertex of degree six in the degree-one regime, pivot with `a ≥ 7`

Put the deleted vertex back: it is adjacent to all of `L = {0..9}`. A vertex `x` of `L` of degree
`6` then has degree `7`, and its `17` non-neighbours (the deleted vertex excluded) contain no `K4`
and no independent `4`-set (with `x` that would be an independent `5`-set). So they form a Ramsey
`(4,4;17)` graph, which is the Paley graph on `ZMod 17` (`H1`, word in graph6 column order: edge
`(i,j)`, `i < j`, at bit `j*(j-1)/2+i` iff `j - i` is a nonzero square mod `17`). In this step
every vertex of `L` has a neighbour in `L`.
* If `x` has at least two, relabelling `x` to `0`, its neighbours to `1..6` and its non-neighbours
  to `7..23` in Paley order leaves the general labelled gluing problem `H2` (the statement of the
  stage-2 slices of the minimum-degree-two regimes).
* If `x` has exactly one, `y`, relabelling `x` to `0`, `y` to `1`, its other five neighbours to
  `2..6` and its non-neighbours to `7..23` leaves the `a = 5` gluing problem `H3` (the statement `H2`
  of the reduction `R1.H2.R1.H1.R1.H1.R1`, verbatim).
`H4` is the rest of this step (`7 ≤ |N_R(0)| ≤ 8`): every vertex of `L` has degree at least `7`.
`H1`, `H2` and the lemma `slice` are copied from fleet worker r45-a3 (stage-2 slice of
`R1.H2.R1.H1.R1.H3.R1.H3`); `slice1` follows the same relabelling.
-/

open SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1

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

/-- The `a = 5` gluing problem in the Paley frame (a vertex of degree six with one neighbour in `L`):
`0 ~ 1`, `0 ~ 2..6`, `0 ≁ 7..23`, the block `7..23` is `P17`, and `M` (eight block vertices)
closes a triangle-free `{0, 1} ∪ M` and a `{2..23} \ M` without independent 4-sets. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (G.Adj i j ↔ (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit
        ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true)) →
    G.Adj 0 1 → (∀ y : Fin 24, 2 ≤ y.val → y.val < 7 → G.Adj 0 y) →
    (∀ y : Fin 24, 7 ≤ y.val → ¬ G.Adj 0 y) →
    ∀ M : Finset (Fin 24), M.card = 8 → (∀ v ∈ M, 7 ≤ v.val) →
      (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 2 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
      (∀ S : Finset (Fin 24), (∀ v ∈ S, 2 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
      False

/-- The rest of the step: every vertex of `L` has degree at least seven. -/
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M8 := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (7 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
    (20 ≤ ∑ x ∈ M8, (M8.filter (G.Adj x)).card ∧ ∑ x ∈ M8, (M8.filter (G.Adj x)).card ≤ 24) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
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

lemma split7b (i : Fin 7) :
    (∃ a : Fin 2, i = Fin.castAdd 5 a) ∨ (∃ b : Fin 5, i = Fin.natAdd 2 b) := by
  by_cases h : i.val < 2
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩

/-- A vertex of `L` of degree six with a single neighbour in `L`, in plain hypotheses. -/
lemma slice1 (classify : H1) (glue1 : H3) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (hTri : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S)
    (hInd : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S)
    (x : Fin 24) (hx : x.val < 10) (h6 : G.degree x = 6)
    (hdeg : ((Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj x)).card = 1) :
    False := by
  classical
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdeg
  have hyL : y.val < 10 ∧ G.Adj x y := by
    have : y ∈ (Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj x) := by
      rw [hy]; exact Finset.mem_singleton_self y
    simpa using this
  have huniq : ∀ z : Fin 24, z.val < 10 → G.Adj x z → z = y := by
    intro z hz hadj
    have : z ∈ (Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj x) := by
      simp [hz, hadj]
    rw [hy] at this
    exact Finset.mem_singleton.mp this
  have hxy : x ≠ y := by
    rintro rfl
    exact G.irrefl hyL.2
  set N := G.neighborFinset x with hNdef
  have hN : N.card = 6 := by rw [hNdef, SimpleGraph.card_neighborFinset_eq_degree, h6]
  have memN (v : Fin 24) : v ∈ N ↔ G.Adj x v := by rw [hNdef, SimpleGraph.mem_neighborFinset]
  have xN : x ∉ N := fun h => G.irrefl ((memN x).mp h)
  have yN : y ∈ N := (memN y).mpr hyL.2
  set N5 := N.erase y with hN5def
  have hN5 : N5.card = 5 := by rw [hN5def, Finset.card_erase_of_mem yN, hN]
  have memN5 (v : Fin 24) : v ∈ N5 ↔ v ≠ y ∧ G.Adj x v := by
    rw [hN5def, Finset.mem_erase, memN]
  set X := (Finset.univ.erase x) \ N with hXdef
  have memX (v : Fin 24) : v ∈ X ↔ v ≠ x ∧ ¬ G.Adj x v := by
    rw [hXdef, Finset.mem_sdiff, Finset.mem_erase, memN]; simp
  have hX : X.card = 17 := by
    have hsub : N ⊆ Finset.univ.erase x := by
      intro v hv; rw [Finset.mem_erase]; exact ⟨fun h => xN (h ▸ hv), Finset.mem_univ v⟩
    rw [hXdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Finset.card_erase_of_mem (Finset.mem_univ x), hN]
    simp
  let first2 : Fin 2 ↪ Fin 24 :=
    ⟨fun a => if a.val = 0 then x else y, by
      intro a b h
      have ha := a.isLt
      have hb := b.isLt
      simp only at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact absurd h hxy
      · exact absurd h.symm hxy
      · exact Fin.ext (by omega)⟩
  have hf0 : first2 0 = x :=
    show (if (0 : Fin 2).val = 0 then x else y) = x from if_pos rfl
  have hf1 : first2 1 = y :=
    show (if (1 : Fin 2).val = 0 then x else y) = y from if_neg (by decide)
  have hfa (a : Fin 2) : first2 a = x ∨ first2 a = y := by
    by_cases ha : a.val = 0
    · exact Or.inl (show (if a.val = 0 then x else y) = x from if_pos ha)
    · exact Or.inr (show (if a.val = 0 then x else y) = y from if_neg ha)
  let enumN5 : Fin 5 ↪ Fin 24 :=
    (N5.equivFinOfCardEq hN5).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ N5))
  have hN5m (b : Fin 5) : enumN5 b ∈ N5 := ((N5.equivFinOfCardEq hN5).symm b).property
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
  have apart1 : Disjoint (Set.range first2) (Set.range enumN5) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨a, rfl⟩ ⟨b, hb⟩
    obtain ⟨hne, hadj⟩ := (memN5 _).mp (hN5m b)
    rw [hb] at hne hadj
    rcases hfa a with h | h
    · rw [h] at hadj; exact G.irrefl hadj
    · exact hne h
  let inner : Fin (2 + 5) ↪ Fin 24 := Fin.Embedding.append apart1
  have inner_first (a : Fin 2) : inner (Fin.castAdd 5 a) = first2 a :=
    Fin.append_left first2 enumN5 a
  have inner_N (b : Fin 5) : inner (Fin.natAdd 2 b) = enumN5 b := Fin.append_right first2 enumN5 b
  have innerNotX (i : Fin 7) : inner i ∉ X := by
    rcases split7b i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [inner_first]
      intro hx'
      obtain ⟨hne, hna⟩ := (memX _).mp hx'
      rcases hfa a with h | h
      · exact hne h
      · rw [h] at hna; exact hna hyL.2
    · rw [inner_N]; intro hx'; exact ((memX _).mp hx').2 ((memN5 _).mp (hN5m b)).2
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
    have h : (0 : Fin 24) = Fin.castAdd 17 (Fin.castAdd 5 (0 : Fin 2)) := Fin.ext rfl
    rw [h, σl, inner_first]; exact hf0
  have σ1 : σ 1 = y := by
    have h : (1 : Fin 24) = Fin.castAdd 17 (Fin.castAdd 5 (1 : Fin 2)) := Fin.ext rfl
    rw [h, σl, inner_first]; exact hf1
  have block : ∀ i j : Fin 24, 7 ≤ i.val → i < j →
      (K.Adj i j ↔ (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit
        ((j.val - 7) * (j.val - 7 - 1) / 2 + (i.val - 7)) = true) := by
    intro i j hi hij
    have hij' : i.val < j.val := hij
    obtain ⟨a, rfl⟩ : ∃ a : Fin 17, i = Fin.natAdd 7 a :=
      ⟨⟨i.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin 17, j = Fin.natAdd 7 b :=
      ⟨⟨j.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
    change G.Adj (σ (Fin.natAdd 7 a)) (σ (Fin.natAdd 7 b)) ↔ _
    rw [σr, σr]
    have hab : a < b := by
      rw [Fin.lt_def]
      simp only [Fin.val_natAdd] at hij'
      omega
    have hval : ((Fin.natAdd 7 b).val - 7) * ((Fin.natAdd 7 b).val - 7 - 1) / 2 +
        ((Fin.natAdd 7 a).val - 7) = b.val * (b.val - 1) / 2 + a.val := by
      simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
    rw [hval]
    exact paley a b hab
  have adj01 : K.Adj 0 1 := by
    change G.Adj (σ 0) (σ 1)
    rw [σ0, σ1]; exact hyL.2
  have adjA : ∀ v : Fin 24, 2 ≤ v.val → v.val < 7 → K.Adj 0 v := by
    intro v h2 h7
    change G.Adj (σ 0) (σ v)
    obtain ⟨b, rfl⟩ : ∃ b : Fin 5, v = Fin.castAdd 17 (Fin.natAdd 2 b) :=
      ⟨⟨v.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [σ0, σl, inner_N]
    exact ((memN5 _).mp (hN5m b)).2
  have nonX : ∀ v : Fin 24, 7 ≤ v.val → ¬ K.Adj 0 v := by
    intro v h7
    change ¬ G.Adj (σ 0) (σ v)
    obtain ⟨k, rfl⟩ : ∃ k : Fin 17, v = Fin.natAdd 7 k :=
      ⟨⟨v.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [σ0, σr]
    exact ((memX _).mp (hOut k)).2
  let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
  let L' := L.map σ.symm.toEmbedding
  have memL' (v : Fin 24) : v ∈ L' ↔ (σ v).val < 10 := by
    constructor
    · intro hv
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hv
      simpa [L] using hm
    · intro hv
      exact Finset.mem_map.mpr ⟨σ v, by simpa [L] using hv, by simp⟩
  have hcard : L'.card = 10 := by rw [Finset.card_map]; decide
  have low : L'.filter (fun v : Fin 24 => v.val < 7) = {0, 1} := by
    ext v
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, memL']
    constructor
    · rintro ⟨hvL, hv7⟩
      by_contra hne
      have h0 : v.val ≠ 0 := fun h => hne (Or.inl (Fin.ext h))
      have h1 : v.val ≠ 1 := fun h => hne (Or.inr (Fin.ext h))
      obtain ⟨b, rfl⟩ : ∃ b : Fin 5, v = Fin.castAdd 17 (Fin.natAdd 2 b) :=
        ⟨⟨v.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [σl, inner_N] at hvL
      obtain ⟨hne', hadj⟩ := (memN5 _).mp (hN5m b)
      exact hne' (huniq _ hvL hadj)
    · rintro (rfl | rfl)
      · rw [σ0]; exact ⟨hx, by decide⟩
      · rw [σ1]; exact ⟨hyL.1, by decide⟩
  have hsplit : (L'.filter (fun v : Fin 24 => v.val < 7)).card +
      (L'.filter (fun v : Fin 24 => ¬ v.val < 7)).card = L'.card :=
    Finset.card_filter_add_card_filter_not _
  rw [low, hcard] at hsplit
  have h01card : ({0, 1} : Finset (Fin 24)).card = 2 := by decide
  rw [h01card] at hsplit
  have hMcard : (L'.filter (fun v : Fin 24 => ¬ v.val < 7)).card = 8 := by omega
  have hM7 : ∀ v ∈ L'.filter (fun v : Fin 24 => ¬ v.val < 7), 7 ≤ v.val := by
    intro v hv
    have := (Finset.mem_filter.mp hv).2
    omega
  have inL' : ∀ v : Fin 24, v.val < 2 ∨ v ∈ L'.filter (fun v : Fin 24 => ¬ v.val < 7) →
      v ∈ L' := by
    rintro v (h | h)
    · have hv' : v ∈ L'.filter (fun v : Fin 24 => v.val < 7) := by
        rw [low]
        rcases (show v.val = 0 ∨ v.val = 1 by omega) with h0 | h1
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h1)))
      exact (Finset.mem_filter.mp hv').1
    · exact (Finset.mem_filter.mp h).1
  have tri : ∀ S : Finset (Fin 24),
      (∀ v ∈ S, v.val < 2 ∨ v ∈ L'.filter (fun v : Fin 24 => ¬ v.val < 7)) →
      ¬ K.IsNClique 3 S := by
    intro S hS hcl
    apply hTri (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique embK hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (memL' v).mp (inL' v (hS v hv))
  have ind : ∀ S : Finset (Fin 24),
      (∀ v ∈ S, 2 ≤ v.val ∧ v ∉ L'.filter (fun v : Fin 24 => ¬ v.val < 7)) →
      ¬ Kᶜ.IsNClique 4 S := by
    intro S hS hcl
    apply hInd (S.map σ.toEmbedding) _
      (OMA.R_RamseyNumbers_ramsey_number_four_five_R1.map_clique
        (SimpleGraph.Embedding.complEquiv embK) hcl)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨h2, hnM⟩ := hS v hv
    have hnot : v ∉ L' := by
      intro hvL
      by_cases h7 : v.val < 7
      · have hv' : v ∈ L'.filter (fun v : Fin 24 => v.val < 7) :=
          Finset.mem_filter.mpr ⟨hvL, h7⟩
        rw [low] at hv'
        rcases Finset.mem_insert.mp hv' with h0 | h1
        · rw [h0] at h2; exact absurd h2 (by decide)
        · rw [Finset.mem_singleton.mp h1] at h2; exact absurd h2 (by decide)
      · exact hnM (Finset.mem_filter.mpr ⟨hvL, h7⟩)
    rw [memL'] at hnot
    change 10 ≤ (σ v).val
    omega
  exact glue1 K hK' hI' block adj01 adjA nonX _ hMcard hM7 tri ind

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro classify glue glue1 rest G inst hK hI L M8 R hTri hInd h01 hM8 hLdeg hA hLR hMdeg hMsum
    hRdeg hRL
  by_cases h7 : ∀ v ∈ L, 7 ≤ G.degree v
  · exact rest G hK hI hTri hInd h01 hM8 hLdeg hA (fun v hv => ⟨(hLR v hv).1, h7 v hv⟩) hMdeg
      hMsum hRdeg hRL
  · push Not at h7
    obtain ⟨x, hx, hlt⟩ := h7
    have h6 : G.degree x = 6 := by have := (hLR x hx).2; omega
    have hxv : x.val < 10 := by simpa [L] using hx
    by_cases h2 : 2 ≤ (L.filter (G.Adj x)).card
    · exact slice classify glue G hK hI hTri hInd x hxv h6 h2
    · have h1 : (L.filter (G.Adj x)).card = 1 := by have := (hLdeg x hx).1; omega
      exact slice1 classify glue1 G hK hI hTri hInd x hxv h6 h1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1
