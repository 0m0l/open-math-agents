import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1
import Mathlib

/-!
# The Paley-17 slice of the sparse minimum-degree-two regime

Put the deleted vertex back: it is adjacent to all of `L = {0..9}`. The pivot `0` then has
neighbours `1`, `2` and the `r0 = |N(0) ∩ R|` outside neighbours, and its non-neighbours
`M7 ∪ (R \ N(0))` (`21 - r0` vertices) contain no `K4` and no independent `4`-set (with `0` that
would be an independent `5`-set). For `r0 = 4` they form a Ramsey `(4,4;17)` graph, which is the
Paley graph on `ZMod 17` (`H1`, word in graph6 column order: edge `(i,j)`, `i < j`, at bit
`j*(j-1)/2+i` iff `j - i` is a nonzero square mod `17`). Relabelling the pivot to `0`, its two
`L`-neighbours to `1, 2`, its four outside neighbours to `3..6` and the `17` non-neighbours to
`7..23` in Paley order leaves a labelled gluing problem (`H2`) in which only the position `M` of
`M7` inside the Paley block is unknown; it uses no edge count, so it serves every
minimum-degree-two regime. `H3` is the rest of the leaf, `r0 ≥ 5`. `H1` and `H2` are stated as in
the slice of the middle regime `R1.H2.R1.H1.R1.H3` (shared statements, worker r45-a3).
-/

open RamseyNumbers SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1

open OMA.R_RamseyNumbers_ramsey_number_four_five_R1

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

/-- The rest of the sparse regime: the pivot has at least five outside neighbours. -/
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
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card
     s = 20 ∨ s = 22 ∨ s = 24 ∨ s = 26 ∨ s = 28) →
    False

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1.H2 := by
  intro uniq slice rest G _ hK4 hI5 L M7 R noTri noInd h01 h02 h12 h0M hdegL hR0 hLR hM7 hRR hRL hs
  by_cases h5 : 5 ≤ (R.filter (G.Adj 0)).card
  · exact rest G hK4 hI5 noTri noInd h01 h02 h12 h0M hdegL ⟨h5, hR0.2⟩ hLR hM7 hRR hRL hs
  have h4 : (R.filter (G.Adj 0)).card = 4 := by omega
  have memL (x : Fin 24) : x ∈ L ↔ x.val < 10 := by simp [L]
  have memR (x : Fin 24) : x ∈ R ↔ 10 ≤ x.val := by simp [R]
  have memM7 (x : Fin 24) : x ∈ M7 ↔ 3 ≤ x.val ∧ x.val < 10 := by simp [M7]
  let N0 := R.filter (G.Adj 0)
  have memN0 (x : Fin 24) : x ∈ N0 ↔ 10 ≤ x.val ∧ G.Adj 0 x := by simp [N0, R]
  -- neighbours of the pivot inside `L`
  have adjL (x : Fin 24) (hx : x.val < 10) : G.Adj 0 x ↔ (x.val = 1 ∨ x.val = 2) := by
    constructor
    · intro h
      by_contra hne
      by_cases h0 : x.val = 0
      · exact h.ne (Fin.ext (by rw [h0]; rfl))
      · exact h0M x ((memM7 x).mpr ⟨by omega, hx⟩) h
    · rintro (h | h)
      · have e : x = 1 := Fin.ext (by rw [h]; rfl)
        rw [e]; exact h01
      · have e : x = 2 := Fin.ext (by rw [h]; rfl)
        rw [e]; exact h02
  -- the non-neighbours of the pivot
  let P := (Finset.univ : Finset (Fin 24)).filter (fun x => x ≠ 0 ∧ ¬ G.Adj 0 x)
  have memP (x : Fin 24) : x ∈ P ↔ x ≠ 0 ∧ ¬ G.Adj 0 x := by simp [P]
  have memP' (x : Fin 24) : x ∈ P ↔ (x ∈ M7 ∨ (x ∈ R ∧ ¬ G.Adj 0 x)) := by
    rw [memP, memM7, memR]
    by_cases hx : x.val < 10
    · rw [adjL x hx]
      have hne : x ≠ 0 ↔ x.val ≠ 0 := ⟨fun h e => h (Fin.ext (by rw [e]; rfl)), fun h e => h (by rw [e]; rfl)⟩
      rw [hne]
      omega
    · have hne : x ≠ 0 := fun e => hx (by rw [e]; decide)
      constructor
      · rintro ⟨_, h⟩; exact Or.inr ⟨by omega, h⟩
      · rintro (h | h)
        · omega
        · exact ⟨hne, h.2⟩
  have hM7c : M7.card = 7 := by simp only [M7]; decide
  have hRc : R.card = 14 := by simp only [R]; decide
  have hP : P.card = 17 := by
    have split : P = M7 ∪ R.filter (fun x => ¬ G.Adj 0 x) := by
      ext x; rw [memP', mem_union, Finset.mem_filter (s := R)]
    have dis : Disjoint M7 (R.filter (fun x => ¬ G.Adj 0 x)) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      have a := ((memM7 x).mp h1).2
      have b := (memR x).mp (mem_filter.mp h2).1
      omega
    have parts := Finset.card_filter_add_card_filter_not (s := R) (p := G.Adj 0)
    rw [split, card_union_of_disjoint dis, hM7c]
    omega
  -- a labelling of the seventeen non-neighbours
  let eP := P.equivFinOfCardEq hP
  let f : Fin 17 ↪ Fin 24 := eP.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ P))
  have hfP (i : Fin 17) : f i ∈ P := (eP.symm i).property
  have hfsurj (x : Fin 24) (hx : x ∈ P) : ∃ i, f i = x :=
    ⟨eP ⟨x, hx⟩, by simp [f]⟩
  let Q := G.comap f
  let eQ : Q ↪g G := SimpleGraph.Embedding.comap f G
  have hQ4 : Q.CliqueFree 4 := hK4.comap eQ.isContained
  have hQc4 : Qᶜ.CliqueFree 4 := by
    intro T hT
    have hm := map_clique (SimpleGraph.Embedding.complEquiv eQ) hT
    apply hI5 _ (hm.insert (a := (0 : Fin 24)) ?_)
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    have := (memP _).mp (hfP i)
    exact (G.compl_adj 0 (f i)).mpr ⟨this.1.symm, this.2⟩
  obtain ⟨σ, hσ⟩ := uniq Q hQ4 hQc4
  -- a labelling of the four outside neighbours
  let eN := N0.equivFinOfCardEq h4
  let n : Fin 4 → Fin 24 := fun t => (eN.symm t).val
  have hnN0 (t : Fin 4) : n t ∈ N0 := (eN.symm t).property
  have hninj : Function.Injective n := fun a b h => eN.symm.injective (Subtype.ext h)
  let p : Fin 17 → Fin 24 := fun i => f (σ i)
  have hpP (i : Fin 17) : p i ∈ P := hfP (σ i)
  have hpinj : Function.Injective p := fun a b h => σ.injective (f.injective h)
  let g : Fin 24 → Fin 24 := fun x =>
    if h : x.val < 3 then x else if h' : x.val < 7 then n ⟨x.val - 3, by omega⟩
    else p ⟨x.val - 7, by have := x.isLt; omega⟩
  have g_lo (x : Fin 24) (h : x.val < 3) : g x = x := by simp only [g, dif_pos h]
  have g_mid (x : Fin 24) (h1 : 3 ≤ x.val) (h2 : x.val < 7) :
      g x = n ⟨x.val - 3, by omega⟩ := by
    simp only [g, dif_neg (show ¬ x.val < 3 by omega), dif_pos h2]
  have g_hi (x : Fin 24) (h : 7 ≤ x.val) : g x = p ⟨x.val - 7, by have := x.isLt; omega⟩ := by
    simp only [g, dif_neg (show ¬ x.val < 3 by omega), dif_neg (show ¬ x.val < 7 by omega)]
  have nAdj (t : Fin 4) : G.Adj 0 (n t) ∧ 10 ≤ (n t).val := by
    have := (memN0 _).mp (hnN0 t); exact ⟨this.2, this.1⟩
  have pNot (i : Fin 17) : p i ≠ 0 ∧ ¬ G.Adj 0 (p i) := (memP _).mp (hpP i)
  have ginj : Function.Injective g := by
    intro x y hxy
    rcases lt_or_ge x.val 3 with hx | hx <;> rcases lt_or_ge y.val 3 with hy | hy
    · rwa [g_lo x hx, g_lo y hy] at hxy
    · rcases lt_or_ge y.val 7 with hy' | hy'
      · rw [g_lo x hx, g_mid y hy hy'] at hxy
        have := (nAdj ⟨y.val - 3, by omega⟩).2; rw [← hxy] at this; omega
      · rw [g_lo x hx, g_hi y hy'] at hxy
        have := pNot ⟨y.val - 7, by have := y.isLt; omega⟩
        rw [← hxy] at this
        have hx0 : x.val ≠ 0 := fun e => this.1 (Fin.ext (by rw [e]; rfl))
        exact (this.2 ((adjL x (by omega)).mpr (by omega))).elim
    · rcases lt_or_ge x.val 7 with hx' | hx'
      · rw [g_lo y hy, g_mid x hx hx'] at hxy
        have := (nAdj ⟨x.val - 3, by omega⟩).2; rw [hxy] at this; omega
      · rw [g_lo y hy, g_hi x hx'] at hxy
        have := pNot ⟨x.val - 7, by have := x.isLt; omega⟩
        rw [hxy] at this
        have hy0 : y.val ≠ 0 := fun e => this.1 (Fin.ext (by rw [e]; rfl))
        exact (this.2 ((adjL y (by omega)).mpr (by omega))).elim
    · rcases lt_or_ge x.val 7 with hx' | hx' <;> rcases lt_or_ge y.val 7 with hy' | hy'
      · rw [g_mid x hx hx', g_mid y hy hy'] at hxy
        have := congrArg Fin.val (hninj hxy)
        simp only at this
        exact Fin.ext (by omega)
      · rw [g_mid x hx hx', g_hi y hy'] at hxy
        exact absurd ((nAdj _).1) (by rw [hxy]; exact (pNot _).2)
      · rw [g_hi x hx', g_mid y hy hy'] at hxy
        exact absurd ((nAdj _).1) (by rw [← hxy]; exact (pNot _).2)
      · rw [g_hi x hx', g_hi y hy'] at hxy
        have := congrArg Fin.val (hpinj hxy)
        simp only at this
        exact Fin.ext (by omega)
  let π : Fin 24 ≃ Fin 24 := Equiv.ofBijective g ⟨ginj, Finite.surjective_of_injective ginj⟩
  let G' := G.comap π
  let iso : G' ≃g G := SimpleGraph.Iso.comap π G
  have hπ (x : Fin 24) : π x = g x := rfl
  have g_nat (i : Fin 17) : g (Fin.natAdd 7 i) = p i := by
    have h7 : 7 ≤ (Fin.natAdd 7 i).val := by simp
    rw [g_hi _ h7]
    congr 1
    ext
    simp
  let M := (Finset.univ : Finset (Fin 24)).filter (fun v => 7 ≤ v.val ∧ g v ∈ M7)
  have memM (v : Fin 24) : v ∈ M ↔ 7 ≤ v.val ∧ g v ∈ M7 := by simp [M]
  have hMmap : M.map ⟨g, ginj⟩ = M7 := by
    ext y
    rw [mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ((memM v).mp hv).2
    · intro hy
      obtain ⟨i, rfl⟩ := hfsurj y ((memP' y).mpr (Or.inl hy))
      refine ⟨Fin.natAdd 7 (σ.symm i), (memM _).mpr ⟨by simp, ?_⟩, ?_⟩
      · rw [g_nat]; change f (σ (σ.symm i)) ∈ M7; rw [Equiv.apply_symm_apply]; exact hy
      · change g (Fin.natAdd 7 (σ.symm i)) = f i
        rw [g_nat]; change f (σ (σ.symm i)) = f i; rw [Equiv.apply_symm_apply]
  have hMcard : M.card = 7 := by rw [← card_map ⟨g, ginj⟩, hMmap, hM7c]
  apply slice G' (hK4.comap iso.toEmbedding.isContained)
    (hI5.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained) ?_ ?_ M
    (fun v hv => ((memM v).mp hv).1) hMcard ?_ ?_
  · intro x
    change G.Adj (g 0) (g x) ↔ _
    rw [g_lo 0 (by decide)]
    rcases lt_or_ge x.val 3 with hx | hx
    · rw [g_lo x hx, adjL x (by omega)]; omega
    · rcases lt_or_ge x.val 7 with hx' | hx'
      · rw [g_mid x hx hx']
        exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => (nAdj _).1⟩
      · rw [g_hi x hx']
        exact ⟨fun h => absurd h (pNot _).2, fun h => by omega⟩
  · intro i j hij
    change G.Adj (g (Fin.natAdd 7 i)) (g (Fin.natAdd 7 j)) ↔ _
    rw [g_nat i, g_nat j]
    exact hσ i j hij
  · intro S hS hc
    apply noTri (S.map iso.toEmbedding.toEmbedding) ?_ (map_clique iso.toEmbedding hc)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    change g x ∈ L
    rcases hS x hx with h | h
    · rw [g_lo x h]; exact (memL x).mpr (by omega)
    · exact (memL _).mpr ((memM7 _).mp ((memM x).mp h).2).2
  · intro S hS hc
    apply noInd (S.map (SimpleGraph.Embedding.complEquiv iso.toEmbedding).toEmbedding) ?_
      (map_clique (SimpleGraph.Embedding.complEquiv iso.toEmbedding) hc)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    change g x ∈ R
    obtain ⟨h3, hnM⟩ := hS x hx
    rcases lt_or_ge x.val 7 with h7 | h7
    · rw [g_mid x h3 h7]; exact (memR _).mpr (nAdj _).2
    · have hnot : g x ∉ M7 := fun h => hnM ((memM x).mpr ⟨h7, h⟩)
      have hgP : g x ∈ P := by rw [g_hi x h7]; exact hpP _
      rcases (memP' _).mp hgP with h | h
      · exact absurd h hnot
      · exact h.1

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1
