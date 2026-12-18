import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# The Paley-17 slice of the sparse minimum-degree-three regime (degrees 3^8 4^2, degree sum 32)

Copied from the r45-b2 reduction of the degree-sum-34 leaf (same fleet), with the rest part
adapted to this step (outside degree at least 8, degree sum 32).
Credit: the slice, the Paley-17 statement `H1` and the relabelling in `slice3`/`slice4` follow
@Pampasgras fleet worker r45-a3 (draft for the minimum-degree-two leaves); the gluing statements follow
the form of r45-a3's and r45-a4's gluing part, extended by the minimum internal degree three.

Put the deleted vertex back: it is adjacent to all of `L = {0..9}`. A vertex `x` of `L` of degree
`6` then has degree `7`, and its `17` non-neighbours contain no `K4` and no independent `4`-set
(with `x` that would be an independent `5`-set), so they form a Ramsey `(4,4;17)` graph, which is
the Paley graph on `ZMod 17` (`H1`, edge `(i,j)`, `i < j`, at bit `j*(j-1)/2+i` iff `j - i` is a
nonzero square mod `17`). Relabel `x` to `0`, its `k` neighbours inside `L` (`k` is `3` or `4`) to
`1..k`, its other neighbours to `k+1..6` and its non-neighbours to `7..23` in Paley order. Then `L`
becomes `{0..k}` plus a set `M` of `9 - k` block vertices; `L` is triangle-free, its complement has
no independent four-set, and every vertex of `L` has a neighbour in every seven other vertices of `L`
(minimum internal degree three). `H2` (`k = 3`) and `H3` (`k = 4`) say that no such gluing exists;
they use no edge count, so they serve every minimum-degree-three regime. `H4` is the rest of the
leaf: every vertex of `L` has degree at least `7`.
-/

open SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-- Every Ramsey `(4,4;17)` graph is the Paley graph on `ZMod 17`, up to relabelling. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 17), G.CliqueFree 4 → Gᶜ.CliqueFree 4 →
    ∃ e : Fin 17 ≃ Fin 17, ∀ i j : Fin 17, i < j →
      (G.Adj (e i) (e j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)

/-- Paley-17 gluing, pivot with three neighbours in `L = {0..3} ∪ M`: impossible. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 6 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    (∀ v : Fin 24, (v.val < 4 ∨ v ∈ M) → ∀ S : Finset (Fin 24), (∀ w ∈ S, w.val < 4 ∨ w ∈ M) →
      v ∉ S → S.card = 7 → ∃ w ∈ S, G.Adj v w) →
    False

/-- Paley-17 gluing, pivot with four neighbours in `L = {0..4} ∪ M`: impossible. -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 5 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    (∀ v : Fin 24, (v.val < 5 ∨ v ∈ M) → ∀ S : Finset (Fin 24), (∀ w ∈ S, w.val < 5 ∨ w ∈ M) →
      v ∉ S → S.card = 7 → ∃ w ∈ S, G.Adj v w) →
    False

/-- The rest of the step: every vertex of `L` has degree at least seven. -/
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 32 →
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

lemma split33 (i : Fin 6) :
    (∃ a : Fin 3, i = Fin.castAdd 3 a) ∨ (∃ b : Fin 3, i = Fin.natAdd 3 b) := by
  by_cases h : i.val < 3
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - 3, by omega⟩, Fin.ext (by simp; omega)⟩

lemma split42 (i : Fin 6) :
    (∃ a : Fin 4, i = Fin.castAdd 2 a) ∨ (∃ b : Fin 2, i = Fin.natAdd 4 b) := by
  by_cases h : i.val < 4
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩

/-- A vertex of `L` of degree six with 3 neighbours in `L`, in plain hypotheses. -/
lemma slice3 (classify : H1) (glue : H2) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (hTri : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S)
    (hInd : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S)
    (hDeg : ∀ v ∈ Finset.univ.filter (fun v : Fin 24 => v.val < 10),
      3 ≤ ((Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj v)).card)
    (x : Fin 24) (hx : x.val < 10) (h6 : G.degree x = 6)
    (hxK : ((Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj x)).card = 3) : False := by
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
  set NL := (Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj x) with hNLdef
  have memNL (v : Fin 24) : v ∈ NL ↔ v.val < 10 ∧ G.Adj x v := by
    rw [hNLdef, Finset.mem_filter]; simp
  set NR := N \ NL with hNRdef
  have memNR (v : Fin 24) : v ∈ NR ↔ G.Adj x v ∧ ¬ v.val < 10 := by
    rw [hNRdef, Finset.mem_sdiff, memN, memNL]; tauto
  have hNLsub : NL ⊆ N := fun v hv => (memN v).mpr ((memNL v).mp hv).2
  have hNR : NR.card = 3 := by
    rw [hNRdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hNLsub, hN, hxK]
  let enumNL : Fin 3 ↪ Fin 24 :=
    (NL.equivFinOfCardEq hxK).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ NL))
  have hNLm (a : Fin 3) : enumNL a ∈ NL := ((NL.equivFinOfCardEq hxK).symm a).property
  let enumNR : Fin 3 ↪ Fin 24 :=
    (NR.equivFinOfCardEq hNR).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ NR))
  have hNRm (b : Fin 3) : enumNR b ∈ NR := ((NR.equivFinOfCardEq hNR).symm b).property
  have apartN : Disjoint (Set.range enumNL) (Set.range enumNR) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 : enumNL a ∈ NR := hb ▸ hNRm b
    exact ((memNR _).mp h1).2 ((memNL _).mp (hNLm a)).1
  let enumN : Fin 6 ↪ Fin 24 := Fin.Embedding.append apartN
  have enumN_L (a : Fin 3) : enumN (Fin.castAdd 3 a) = enumNL a := Fin.append_left enumNL enumNR a
  have enumN_R (b : Fin 3) : enumN (Fin.natAdd 3 b) = enumNR b := Fin.append_right enumNL enumNR b
  have hNm (b : Fin 6) : enumN b ∈ N := by
    rcases split33 b with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · rw [enumN_L]; exact (memN _).mpr ((memNL _).mp (hNLm a)).2
    · rw [enumN_R]; exact (memN _).mpr ((memNR _).mp (hNRm c)).1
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
  have deg3 : ∀ v ∈ L', 3 ≤ (L'.filter (K.Adj v)).card := by
    intro v hv
    have hvL : σ v ∈ L := by simpa [L] using (memL' v).mp hv
    have hm : (L'.filter (K.Adj v)).map σ.toEmbedding = L.filter (G.Adj (σ v)) := by
      ext w
      simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨u, ⟨huL, hadj⟩, rfl⟩
        exact ⟨by simpa [L] using (memL' u).mp huL, hadj⟩
      · rintro ⟨hwL, hadj⟩
        refine ⟨σ.symm w, ⟨(memL' _).mpr (by simpa [L] using hwL), ?_⟩, by simp⟩
        change G.Adj (σ v) (σ (σ.symm w))
        simpa using hadj
    rw [← Finset.card_map σ.toEmbedding, hm]
    exact hDeg (σ v) hvL
  have σsmall (v : Fin 24) (hv : v.val < 7) : ((σ v).val < 10 ↔ v.val < 4) := by
    rcases split24 v with ⟨i, rfl⟩ | ⟨q, rfl⟩
    · rcases split7 i with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [σl, inner_first]
        have hv' : (Fin.castAdd 17 (Fin.castAdd 6 a)).val = a.val := rfl
        rw [hv']
        have ha := a.isLt
        exact ⟨fun _ => by omega, fun _ => hx⟩
      · rw [σl, inner_N]
        have hv' : (Fin.castAdd 17 (Fin.natAdd 1 b)).val = 1 + b.val := rfl
        rw [hv']
        rcases split33 b with ⟨a, rfl⟩ | ⟨c, rfl⟩
        · rw [enumN_L]
          have ha' : (Fin.castAdd 3 a).val = a.val := rfl
          rw [ha']
          have ha := a.isLt
          exact ⟨fun _ => by omega, fun _ => ((memNL _).mp (hNLm a)).1⟩
        · rw [enumN_R]
          have hc' : (Fin.natAdd 3 c).val = 3 + c.val := rfl
          rw [hc']
          exact ⟨fun h => absurd h ((memNR _).mp (hNRm c)).2, fun h => by omega⟩
    · exfalso
      have hq : (Fin.natAdd 7 q).val = 7 + q.val := rfl
      omega
  let M' := L'.filter (fun v : Fin 24 => 7 ≤ v.val)
  have memM' (v : Fin 24) : v ∈ M' ↔ v ∈ L' ∧ 7 ≤ v.val := Finset.mem_filter
  have L'iff (v : Fin 24) : v ∈ L' ↔ v.val < 4 ∨ v ∈ M' := by
    by_cases hv : v.val < 7
    · rw [memL', σsmall v hv]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · have := ((memM' v).mp h).2
          omega
    · constructor
      · intro h
        exact Or.inr ((memM' v).mpr ⟨h, by omega⟩)
      · rintro (h | h)
        · omega
        · exact ((memM' v).mp h).1
  have hM' : ∀ v ∈ M', 7 ≤ v.val := fun v hv => ((memM' v).mp hv).2
  have hcM' : M'.card = 6 := by
    have hunion : L' = (Finset.univ.filter (fun v : Fin 24 => v.val < 4)) ∪ M' := by
      ext v
      rw [Finset.mem_union, L'iff]
      simp
    have hdisj : Disjoint (Finset.univ.filter (fun v : Fin 24 => v.val < 4)) M' := by
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      have := ((memM' v).mp h2).2
      simp at h1
      omega
    have hsmall : (Finset.univ.filter (fun v : Fin 24 => v.val < 4)).card = 4 := by decide
    rw [hunion, Finset.card_union_of_disjoint hdisj, hsmall] at hcard
    omega
  have tri' : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M') → ¬ K.IsNClique 3 S :=
    fun S hS => tri S (fun v hv => (L'iff v).mpr (hS v hv))
  have ind' : ∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M') → ¬ Kᶜ.IsNClique 4 S := by
    intro S hS
    apply ind S
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => ?_⟩
    rcases (L'iff v).mp h with h1 | h1
    · have := (hS v hv).1
      omega
    · exact (hS v hv).2 h1
  have deg' : ∀ v : Fin 24, (v.val < 4 ∨ v ∈ M') → ∀ S : Finset (Fin 24),
      (∀ w ∈ S, w.val < 4 ∨ w ∈ M') → v ∉ S → S.card = 7 → ∃ w ∈ S, K.Adj v w := by
    intro v hv S hS hvS hS7
    by_contra hno
    push Not at hno
    have hvL' : v ∈ L' := (L'iff v).mpr hv
    have h3 := deg3 v hvL'
    have hSsub : S ⊆ L' := fun w hw => (L'iff w).mpr (hS w hw)
    have hsub : L'.filter (K.Adj v) ⊆ (L' \ S).erase v := by
      intro w hw
      obtain ⟨hwL, hadj⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_sdiff.mpr ⟨hwL, fun hwS => hno w hwS hadj⟩⟩
      subst h
      exact K.irrefl hadj
    have hc1 := Finset.card_le_card hsub
    have hc2 : ((L' \ S).erase v).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hvL', hvS⟩), Finset.card_sdiff,
        Finset.inter_eq_left.mpr hSsub, hcard, hS7]
    omega
  exact glue K hK' hI' adj0 block M' hM' hcM' tri' ind' deg'

/-- A vertex of `L` of degree six with 4 neighbours in `L`, in plain hypotheses. -/
lemma slice4 (classify : H1) (glue : H3) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5)
    (hTri : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S)
    (hInd : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S)
    (hDeg : ∀ v ∈ Finset.univ.filter (fun v : Fin 24 => v.val < 10),
      3 ≤ ((Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj v)).card)
    (x : Fin 24) (hx : x.val < 10) (h6 : G.degree x = 6)
    (hxK : ((Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj x)).card = 4) : False := by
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
  set NL := (Finset.univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj x) with hNLdef
  have memNL (v : Fin 24) : v ∈ NL ↔ v.val < 10 ∧ G.Adj x v := by
    rw [hNLdef, Finset.mem_filter]; simp
  set NR := N \ NL with hNRdef
  have memNR (v : Fin 24) : v ∈ NR ↔ G.Adj x v ∧ ¬ v.val < 10 := by
    rw [hNRdef, Finset.mem_sdiff, memN, memNL]; tauto
  have hNLsub : NL ⊆ N := fun v hv => (memN v).mpr ((memNL v).mp hv).2
  have hNR : NR.card = 2 := by
    rw [hNRdef, Finset.card_sdiff, Finset.inter_eq_left.mpr hNLsub, hN, hxK]
  let enumNL : Fin 4 ↪ Fin 24 :=
    (NL.equivFinOfCardEq hxK).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ NL))
  have hNLm (a : Fin 4) : enumNL a ∈ NL := ((NL.equivFinOfCardEq hxK).symm a).property
  let enumNR : Fin 2 ↪ Fin 24 :=
    (NR.equivFinOfCardEq hNR).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ NR))
  have hNRm (b : Fin 2) : enumNR b ∈ NR := ((NR.equivFinOfCardEq hNR).symm b).property
  have apartN : Disjoint (Set.range enumNL) (Set.range enumNR) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 : enumNL a ∈ NR := hb ▸ hNRm b
    exact ((memNR _).mp h1).2 ((memNL _).mp (hNLm a)).1
  let enumN : Fin 6 ↪ Fin 24 := Fin.Embedding.append apartN
  have enumN_L (a : Fin 4) : enumN (Fin.castAdd 2 a) = enumNL a := Fin.append_left enumNL enumNR a
  have enumN_R (b : Fin 2) : enumN (Fin.natAdd 4 b) = enumNR b := Fin.append_right enumNL enumNR b
  have hNm (b : Fin 6) : enumN b ∈ N := by
    rcases split42 b with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · rw [enumN_L]; exact (memN _).mpr ((memNL _).mp (hNLm a)).2
    · rw [enumN_R]; exact (memN _).mpr ((memNR _).mp (hNRm c)).1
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
  have deg3 : ∀ v ∈ L', 3 ≤ (L'.filter (K.Adj v)).card := by
    intro v hv
    have hvL : σ v ∈ L := by simpa [L] using (memL' v).mp hv
    have hm : (L'.filter (K.Adj v)).map σ.toEmbedding = L.filter (G.Adj (σ v)) := by
      ext w
      simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨u, ⟨huL, hadj⟩, rfl⟩
        exact ⟨by simpa [L] using (memL' u).mp huL, hadj⟩
      · rintro ⟨hwL, hadj⟩
        refine ⟨σ.symm w, ⟨(memL' _).mpr (by simpa [L] using hwL), ?_⟩, by simp⟩
        change G.Adj (σ v) (σ (σ.symm w))
        simpa using hadj
    rw [← Finset.card_map σ.toEmbedding, hm]
    exact hDeg (σ v) hvL
  have σsmall (v : Fin 24) (hv : v.val < 7) : ((σ v).val < 10 ↔ v.val < 5) := by
    rcases split24 v with ⟨i, rfl⟩ | ⟨q, rfl⟩
    · rcases split7 i with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [σl, inner_first]
        have hv' : (Fin.castAdd 17 (Fin.castAdd 6 a)).val = a.val := rfl
        rw [hv']
        have ha := a.isLt
        exact ⟨fun _ => by omega, fun _ => hx⟩
      · rw [σl, inner_N]
        have hv' : (Fin.castAdd 17 (Fin.natAdd 1 b)).val = 1 + b.val := rfl
        rw [hv']
        rcases split42 b with ⟨a, rfl⟩ | ⟨c, rfl⟩
        · rw [enumN_L]
          have ha' : (Fin.castAdd 2 a).val = a.val := rfl
          rw [ha']
          have ha := a.isLt
          exact ⟨fun _ => by omega, fun _ => ((memNL _).mp (hNLm a)).1⟩
        · rw [enumN_R]
          have hc' : (Fin.natAdd 4 c).val = 4 + c.val := rfl
          rw [hc']
          exact ⟨fun h => absurd h ((memNR _).mp (hNRm c)).2, fun h => by omega⟩
    · exfalso
      have hq : (Fin.natAdd 7 q).val = 7 + q.val := rfl
      omega
  let M' := L'.filter (fun v : Fin 24 => 7 ≤ v.val)
  have memM' (v : Fin 24) : v ∈ M' ↔ v ∈ L' ∧ 7 ≤ v.val := Finset.mem_filter
  have L'iff (v : Fin 24) : v ∈ L' ↔ v.val < 5 ∨ v ∈ M' := by
    by_cases hv : v.val < 7
    · rw [memL', σsmall v hv]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · have := ((memM' v).mp h).2
          omega
    · constructor
      · intro h
        exact Or.inr ((memM' v).mpr ⟨h, by omega⟩)
      · rintro (h | h)
        · omega
        · exact ((memM' v).mp h).1
  have hM' : ∀ v ∈ M', 7 ≤ v.val := fun v hv => ((memM' v).mp hv).2
  have hcM' : M'.card = 5 := by
    have hunion : L' = (Finset.univ.filter (fun v : Fin 24 => v.val < 5)) ∪ M' := by
      ext v
      rw [Finset.mem_union, L'iff]
      simp
    have hdisj : Disjoint (Finset.univ.filter (fun v : Fin 24 => v.val < 5)) M' := by
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      have := ((memM' v).mp h2).2
      simp at h1
      omega
    have hsmall : (Finset.univ.filter (fun v : Fin 24 => v.val < 5)).card = 5 := by decide
    rw [hunion, Finset.card_union_of_disjoint hdisj, hsmall] at hcard
    omega
  have tri' : ∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 5 ∨ v ∈ M') → ¬ K.IsNClique 3 S :=
    fun S hS => tri S (fun v hv => (L'iff v).mpr (hS v hv))
  have ind' : ∀ S : Finset (Fin 24), (∀ v ∈ S, 5 ≤ v.val ∧ v ∉ M') → ¬ Kᶜ.IsNClique 4 S := by
    intro S hS
    apply ind S
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => ?_⟩
    rcases (L'iff v).mp h with h1 | h1
    · have := (hS v hv).1
      omega
    · exact (hS v hv).2 h1
  have deg' : ∀ v : Fin 24, (v.val < 5 ∨ v ∈ M') → ∀ S : Finset (Fin 24),
      (∀ w ∈ S, w.val < 5 ∨ w ∈ M') → v ∉ S → S.card = 7 → ∃ w ∈ S, K.Adj v w := by
    intro v hv S hS hvS hS7
    by_contra hno
    push Not at hno
    have hvL' : v ∈ L' := (L'iff v).mpr hv
    have h3 := deg3 v hvL'
    have hSsub : S ⊆ L' := fun w hw => (L'iff w).mpr (hS w hw)
    have hsub : L'.filter (K.Adj v) ⊆ (L' \ S).erase v := by
      intro w hw
      obtain ⟨hwL, hadj⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_sdiff.mpr ⟨hwL, fun hwS => hno w hwS hadj⟩⟩
      subst h
      exact K.irrefl hadj
    have hc1 := Finset.card_le_card hsub
    have hc2 : ((L' \ S).erase v).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hvL', hvS⟩), Finset.card_sdiff,
        Finset.inter_eq_left.mpr hSsub, hcard, hS7]
    omega
  exact glue K hK' hI' adj0 block M' hM' hcM' tri' ind' deg'

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro classify glue3 glue4 rest G inst hK hI L R hTri hInd hdegL hcrossL hdegR hcrossR hsum
  by_cases h7 : ∀ v ∈ L, 7 ≤ G.degree v
  · exact rest G hK hI hTri hInd hdegL
      (fun v hv => ⟨(hcrossL v hv).1, (hcrossL v hv).2.1, h7 v hv⟩) hdegR hcrossR hsum
  · push Not at h7
    obtain ⟨x, hx, hlt⟩ := h7
    have h6 : G.degree x = 6 := by have := (hcrossL x hx).2.2; omega
    have hxv : x.val < 10 := by simpa [L] using hx
    have hx34 : 3 ≤ (L.filter (G.Adj x)).card ∧ (L.filter (G.Adj x)).card ≤ 4 := hdegL x hx
    rcases (show (L.filter (G.Adj x)).card = 3 ∨ (L.filter (G.Adj x)).card = 4 by omega) with h3 | h4
    · exact slice3 classify glue3 G hK hI hTri hInd (fun v hv => (hdegL v hv).1) x hxv h6 h3
    · exact slice4 classify glue4 G hK hI hTri hInd (fun v hv => (hdegL v hv).1) x hxv h6 h4

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H2_R1
