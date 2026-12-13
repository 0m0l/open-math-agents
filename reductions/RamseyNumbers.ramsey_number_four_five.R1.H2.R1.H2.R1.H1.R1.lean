import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H2.R1.H1.R1 of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H2.R1.H1
-- Credit: @Pampasgras

/-!
# Sparse degree-10 neighbourhoods: no outside vertex of degree 7

Setting of the step: `L = {0..9}` is a triangle-free block with internal degrees 3 or 4 and
internal degree sum 30 or 32, `R = {10..23}` has no independent 4-set, and the 24-vertex graph has
no `K4` and no independent 5-set.

`main` proves that no `u ∈ R` has degree 7, by counting alone. Let `M` be the non-neighbours of `u`
in `R` and `N` the non-neighbours of `u` in `L`.
1. `M` has no independent triple (with `u` it would be an independent 4-set of `R`) and no `K4`, so
   `|M| ≤ 8` by `R(4,3) = 9`. With degree 7 and at least two neighbours in `L`, this forces
   `|N(u) ∩ L| = 2`, `|N(u) ∩ R| = 5`, `|M| = |N| = 8`.
2. In `M`, the non-neighbours of a vertex form a clique, so each vertex of `M` has at least 4
   neighbours in `M`.
3. Each vertex of `M` has at most 8 neighbours in `N ∪ M` (they span no triangle, and no independent
   4-set because `u` sees none of them), so at most 4 in `N`: at most 32 edges between `N` and `M`.
4. Each vertex `y` of `N` has at most 8 non-neighbours in `N ∪ M` (no `K4`, and no independent triple,
   which would give an independent 5-set with `y` and `u`), so at least 7 neighbours there.
   `N` spans at most 11 edges (degree sum at most 32, the two vertices of `L` adjacent to `u` have
   degree at least 3), so at least `56 - 22 = 34` edges go from `N` to `M`. Contradiction.

The two parts are the step with the outside degree bound raised from 7 to 8, split by the internal
degree sum: 30 (the cubic blocks, 4 graphs up to isomorphism) and 32 (degrees `3^8 4^2`, 12 graphs).
-/

open RamseyNumbers SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1

open OMA.R_RamseyNumbers_ramsey_number_four_five_R1

/-- Cubic sparse block (internal degree sum 30), every outside vertex of degree at least 8. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 30 →
    False

/-- Block with degrees `3^8 4^2` (internal degree sum 32), every outside vertex of degree at least 8. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 32 →
    False

/-- A set of at least `m` vertices contains an `r`-clique or an independent `k`-set. -/
lemma ramsey_in_set {m r k : ℕ} (hr : IsGraphRamsey m r k) (G : SimpleGraph (Fin 24))
    (X : Finset (Fin 24)) (hX : m ≤ X.card) :
    (∃ S ⊆ X, G.IsNClique r S) ∨ (∃ S ⊆ X, Gᶜ.IsNClique k S) := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin m) (s := X)
    (by simpa using hX)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have hsub (t : Finset (Fin m)) : t.map f ⊆ X := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hf ⟨i, rfl⟩
  exact hr H ⟨fun t ht => h.1 _ (hsub t) (map_clique e ht),
    fun t ht => h.2 _ (hsub t) (map_clique ec ht)⟩

lemma four_two : IsGraphRamsey 4 4 2 := by
  classical
  rintro G ⟨h4, h2⟩
  apply h4 Finset.univ
  refine ⟨?_, by simp⟩
  intro x _ y _ hxy
  by_contra hn
  apply h2 {x, y}
  refine ⟨?_, Finset.card_pair hxy⟩
  rw [Finset.coe_pair, SimpleGraph.isClique_pair]
  intro _
  exact (G.compl_adj x y).mpr ⟨hxy, hn⟩

-- Adapted from `bip_sum_comm` in reductions/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H2.R1.lean
-- (@Goodideax).
lemma cross_sum_comm (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (A W : Finset (Fin 24)) :
    (∑ a ∈ A, (W.filter (G.Adj a)).card) = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
  calc ∑ a ∈ A, (W.filter (G.Adj a)).card
      = ∑ a ∈ A, ∑ w ∈ W, if G.Adj a w then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
    _ = ∑ w ∈ W, ∑ a ∈ A, if G.Adj a w then 1 else 0 := Finset.sum_comm
    _ = ∑ w ∈ W, ∑ a ∈ A, if G.Adj w a then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
        by_cases h : G.Adj a w
        · simp [h, h.symm]
        · have h' : ¬ G.Adj w a := fun hwa => h hwa.symm
          simp [h, h']
    _ = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.card_filter]

/-- Splitting a neighbourhood count along a predicate. -/
lemma filter_split (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (S : Finset (Fin 24))
    (p : Fin 24 → Prop) [DecidablePred p] (y : Fin 24) :
    (S.filter (G.Adj y)).card =
      ((S.filter p).filter (G.Adj y)).card + ((S.filter (fun x => ¬ p x)).filter (G.Adj y)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := S.filter (G.Adj y)) (p := p),
    Finset.filter_comm p (G.Adj y) S, Finset.filter_comm (fun x => ¬ p x) (G.Adj y) S]

/-- No vertex outside the sparse neighbourhood block has degree 7. -/
lemma no_outer_seven (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (hI5 : Gᶜ.CliqueFree 5)
    (L R : Finset (Fin 24)) (hLc : L.card = 10) (hRc : R.card = 14)
    (hdis : Disjoint L R) (hcov : L ∪ R = Finset.univ)
    (outR : ∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S)
    (hdegL : ∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card)
    (hcross : ∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card)
    (hs : ∑ v ∈ L, (L.filter (G.Adj v)).card ≤ 32)
    (u : Fin 24) (hu : u ∈ R) (h7 : G.degree u = 7) : False := by
  classical
  have r43 : IsGraphRamsey 9 4 3 := (IsGraphRamsey.symm 9 3 4).mp nine_works
  let A := L.filter (G.Adj u)
  let N := L.filter (fun x => ¬ G.Adj u x)
  let B := R.filter (G.Adj u)
  let M := (R.erase u).filter (fun x => ¬ G.Adj u x)
  have hmemN {x : Fin 24} (hx : x ∈ N) : x ∈ L ∧ ¬ G.Adj u x := Finset.mem_filter.mp hx
  have hmemM {x : Fin 24} (hx : x ∈ M) : x ∈ R ∧ x ≠ u ∧ ¬ G.Adj u x := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h1
    exact ⟨h4, h3, h2⟩
  have hLu : u ∉ L := fun h => Finset.disjoint_left.mp hdis h hu
  -- u is non-adjacent to every vertex of N ∪ M
  have uNon : ∀ x ∈ N ∪ M, Gᶜ.Adj u x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hxL, hna⟩ := hmemN hx
      exact (G.compl_adj u x).mpr ⟨fun h => hLu (h ▸ hxL), hna⟩
    · obtain ⟨_, hne, hna⟩ := hmemM hx
      exact (G.compl_adj u x).mpr ⟨fun h => hne h.symm, hna⟩
  have hdisNM : Disjoint N M := by
    refine Finset.disjoint_left.mpr fun x hxN hxM => ?_
    exact Finset.disjoint_left.mp hdis (hmemN hxN).1 (hmemM hxM).1
  -- cardinalities
  have hAN : A.card + N.card = 10 := by
    rw [← hLc]; exact Finset.card_filter_add_card_filter_not (s := L) (p := G.Adj u)
  have hBM : B.card + M.card = 13 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := R.erase u) (p := G.Adj u)
    rw [Finset.card_erase_of_mem hu, hRc] at h1
    have h2 : (R.erase u).filter (G.Adj u) = B := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hx⟩, ha⟩; exact ⟨hx, ha⟩
      · rintro ⟨hx, ha⟩; exact ⟨⟨fun h => by subst h; exact G.irrefl ha, hx⟩, ha⟩
    rw [h2] at h1
    exact h1
  have hdegu : G.degree u = A.card + B.card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hm : G.neighborFinset u = A ∪ B := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, Finset.mem_filter]
      have hx : x ∈ L ∪ R := hcov ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hx with hx | hx <;> tauto
    rw [hm, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdis)]
  -- M has no independent triple (with u it would be an independent 4-set of R)
  have hM3 : ∀ S ⊆ M, ¬ Gᶜ.IsNClique 3 S := by
    intro S hS hc
    apply outR (insert u S)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · exact (hmemM (hS hx)).1
    · exact hc.insert fun b hb => uNon b (Finset.mem_union_right _ (hS hb))
  have hMle : M.card ≤ 8 := by
    by_contra! h9
    rcases ramsey_in_set r43 G M h9 with ⟨S, _, hS⟩ | ⟨S, hSM, hS⟩
    · exact hK4 S hS
    · exact hM3 S hSM hS
  have hA2 : 2 ≤ A.card := hcross u hu
  have hA : A.card = 2 := by omega
  have hM8 : M.card = 8 := by omega
  have hN8 : N.card = 8 := by omega
  -- (i) every vertex of M has at least four neighbours in M
  have hdM : ∀ z ∈ M, 4 ≤ (M.filter (G.Adj z)).card := by
    intro z hz
    let Z := (M.erase z).filter (fun x => ¬ G.Adj z x)
    have hsplit := Finset.card_filter_add_card_filter_not (s := M.erase z) (p := G.Adj z)
    rw [Finset.card_erase_of_mem hz, hM8] at hsplit
    have hfe : (M.erase z).filter (G.Adj z) = M.filter (G.Adj z) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem (fun h => G.irrefl (Finset.mem_filter.mp h).2)
    rw [hfe] at hsplit
    have hZ : Z.card ≤ 3 := by
      by_contra! h4
      rcases ramsey_in_set four_two G Z h4 with ⟨S, _, hS⟩ | ⟨S, hSZ, hS⟩
      · exact hK4 S hS
      · apply hM3 (insert z S)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hz
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hSZ hx)).1
        · refine hS.insert fun b hb => ?_
          obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp (hSZ hb)
          exact (G.compl_adj z b).mpr ⟨fun h => (Finset.mem_erase.mp hb1).1 h.symm, hb2⟩
    change (M.filter (G.Adj z)).card + Z.card = _ at hsplit
    omega
  -- (ii) every vertex of M has at most eight neighbours in N ∪ M
  have hzNM : ∀ z ∈ M, (N.filter (G.Adj z)).card + (M.filter (G.Adj z)).card ≤ 8 := by
    intro z hz
    let Y := (N ∪ M).filter (G.Adj z)
    have hY : Y.card = (N.filter (G.Adj z)).card + (M.filter (G.Adj z)).card := by
      change ((N ∪ M).filter (G.Adj z)).card = _
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisNM)]
    rw [← hY]
    by_contra! h9
    rcases ramsey_in_set nine_works G Y h9 with ⟨S, hSY, hS⟩ | ⟨S, hSY, hS⟩
    · exact hK4 _ (hS.insert fun b hb => (Finset.mem_filter.mp (hSY hb)).2)
    · exact hI5 _ (hS.insert fun b hb => uNon b (Finset.mem_filter.mp (hSY hb)).1)
  -- (iii) every vertex of N has at least seven neighbours in N ∪ M
  have hyNM : ∀ y ∈ N, 7 ≤ (N.filter (G.Adj y)).card + (M.filter (G.Adj y)).card := by
    intro y hy
    have hyNM' : y ∈ N ∪ M := Finset.mem_union_left _ hy
    let W := ((N ∪ M).erase y).filter (fun x => ¬ G.Adj y x)
    have hsplit := Finset.card_filter_add_card_filter_not (s := (N ∪ M).erase y) (p := G.Adj y)
    rw [Finset.card_erase_of_mem hyNM', Finset.card_union_of_disjoint hdisNM, hN8, hM8] at hsplit
    have hfe : ((N ∪ M).erase y).filter (G.Adj y) = (N ∪ M).filter (G.Adj y) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem (fun h => G.irrefl (Finset.mem_filter.mp h).2)
    rw [hfe, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisNM)] at hsplit
    have hW : W.card ≤ 8 := by
      by_contra! h9
      rcases ramsey_in_set r43 G W h9 with ⟨S, _, hS⟩ | ⟨S, hSW, hS⟩
      · exact hK4 S hS
      · have h4 : Gᶜ.IsNClique 4 (insert u S) :=
          hS.insert fun b hb => uNon b (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hSW hb)).1)
        apply hI5 _ (h4.insert (a := y) ?_)
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (uNon y hyNM').symm
        · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp (hSW hb)
          exact (G.compl_adj y b).mpr ⟨fun h => (Finset.mem_erase.mp hb1).1 h.symm, hb2⟩
    change _ + W.card = _ at hsplit
    omega
  -- (iv) few edges inside N: the degree sum of L is at most 32 and both cone vertices have degree >= 3
  have hLsplit : ∀ y, (L.filter (G.Adj y)).card =
      (A.filter (G.Adj y)).card + (N.filter (G.Adj y)).card := fun y => filter_split G L (G.Adj u) y
  have hsumL : ∑ v ∈ L, (L.filter (G.Adj v)).card =
      ∑ a ∈ A, (L.filter (G.Adj a)).card + ∑ y ∈ N, (L.filter (G.Adj y)).card :=
    (Finset.sum_filter_add_sum_filter_not L (G.Adj u) _).symm
  have hsumN : ∑ y ∈ N, (L.filter (G.Adj y)).card =
      ∑ y ∈ N, (A.filter (G.Adj y)).card + ∑ y ∈ N, (N.filter (G.Adj y)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => hLsplit y
  have hcomm1 := cross_sum_comm G N A
  have hA_lo : 10 ≤ ∑ a ∈ A, ((L.filter (G.Adj a)).card + (N.filter (G.Adj a)).card) := by
    have hle : ∀ a ∈ A, 5 ≤ (L.filter (G.Adj a)).card + (N.filter (G.Adj a)).card := by
      intro a ha
      have haL : a ∈ L := (Finset.mem_filter.mp ha).1
      have h3 := hdegL a haL
      have hsp := hLsplit a
      have hA1 : (A.filter (G.Adj a)).card ≤ 1 := by
        have hsub : A.filter (G.Adj a) ⊆ A.erase a := by
          intro x hx
          obtain ⟨hxA, hax⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact G.irrefl hax, hxA⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ha, hA] at this
        exact this
      omega
    calc 10 = ∑ _a ∈ A, 5 := by rw [Finset.sum_const, hA]; rfl
      _ ≤ _ := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib] at hA_lo
  have hNN : ∑ y ∈ N, (N.filter (G.Adj y)).card ≤ 22 := by omega
  -- (v) double count the edges between N and M
  have hcomm2 := cross_sum_comm G N M
  have hNtot : 56 ≤ ∑ y ∈ N, ((N.filter (G.Adj y)).card + (M.filter (G.Adj y)).card) := by
    calc 56 = ∑ _y ∈ N, 7 := by rw [Finset.sum_const, hN8]; rfl
      _ ≤ _ := Finset.sum_le_sum hyNM
  have hMtot : ∑ z ∈ M, ((N.filter (G.Adj z)).card + (M.filter (G.Adj z)).card) ≤ 64 := by
    calc ∑ z ∈ M, ((N.filter (G.Adj z)).card + (M.filter (G.Adj z)).card)
        ≤ ∑ _z ∈ M, 8 := Finset.sum_le_sum hzNM
      _ = 64 := by rw [Finset.sum_const, hM8]; rfl
  have hMM : 32 ≤ ∑ z ∈ M, (M.filter (G.Adj z)).card := by
    calc 32 = ∑ _z ∈ M, 4 := by rw [Finset.sum_const, hM8]; rfl
      _ ≤ _ := Finset.sum_le_sum hdM
  rw [Finset.sum_add_distrib] at hNtot hMtot
  omega

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 G _ hK4 hI5 L R noTri outR hdegL hcrossL hdegR hcrossR hs
  have hLc : L.card = 10 := by decide
  have hRc : R.card = 14 := by decide
  have hdis : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun v hvL hvR => ?_
    have h1' := (Finset.mem_filter.mp hvL).2
    have h2' := (Finset.mem_filter.mp hvR).2
    omega
  have hcov : L ∪ R = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, L, R, Finset.mem_filter, true_and]
    omega
  have hs' : (∑ v ∈ L, (L.filter (G.Adj v)).card) = 30 ∨
      (∑ v ∈ L, (L.filter (G.Adj v)).card) = 32 := hs
  have hs32 : ∑ v ∈ L, (L.filter (G.Adj v)).card ≤ 32 := by omega
  have hR8 : ∀ u ∈ R, 8 ≤ G.degree u := by
    intro u hu
    have h7 := (hcrossR u hu).2.2.1
    by_contra hlt
    exact @no_outer_seven G _ hK4 hI5 L R hLc hRc hdis hcov outR (fun v hv => (hdegL v hv).1)
      (fun w hw => (hcrossR w hw).1) hs32 u hu (by omega)
  have hcross8 : ∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13 :=
    fun u hu => ⟨(hcrossR u hu).1, (hcrossR u hu).2.1, hR8 u hu, (hcrossR u hu).2.2.2⟩
  rcases hs' with h30 | h32
  · exact @h1 G _ hK4 hI5 noTri outR hdegL hcrossL hdegR hcross8 h30
  · exact @h2 G _ hK4 hI5 noTri outR hdegL hcrossL hdegR hcross8 h32

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1
