import OMAStatements.S_mo_116884

-- Shorter proof for MO 116884. The finite bound uses a common - neighbour
-- test on each side, with one reference vertex per side. For asymptotic
-- context see Harary and Robinson, Labeled bipartite blocks, section 5.
open Finset OMA.S_mo_116884
open scoped Classical

namespace CutCount
variable {n : ℕ}
private abbrev V (n : ℕ) := Fin (2 * n)
variable (A : Finset (V n))

private def cut (G : SimpleGraph (V n)) :=
  ∀ u v, G.Adj u v → (u ∈ A) ≠ (v ∈ A)

private noncomputable def graphs := univ.filter (cut A)

-- Encode each outside vertex by the subset of non - neighbours inside A.
private noncomputable def row (G : SimpleGraph (V n)) (y : ↥(Aᶜ)) :=
  A.filter fun x => ¬ G.Adj x y

private lemma inj : Set.InjOn (row A) ↑(graphs A) := by
  intro G h H k e
  have t : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y ↔ H.Adj x y := by
    intro x hx y hy
    have z := congrArg (fun s => x ∈ s) (congrFun e ⟨y, mem_compl.mpr hy⟩)
    exact not_iff_not.mp (by simpa [row, hx] using (iff_of_eq z))
  have g := (mem_filter.mp h).2
  have f := (mem_filter.mp k).2
  ext x y
  specialize g x y
  specialize f x y
  rw [ne_eq, eq_iff_iff] at g f
  grind [SimpleGraph.adj_comm]

private lemma count : #(graphs A) = 2 ^ (#A * #(Aᶜ)) := by
  suffices #(graphs A) = #(Fintype.piFinset fun _ : ↥(Aᶜ) => A.powerset) by
    simpa [Fintype.card_piFinset, pow_mul] using this
  refine card_bij (fun G _ => row A G) (fun G _ =>
    Fintype.mem_piFinset.mpr fun y => mem_powerset.mpr (filter_subset _ _))
    (fun _ h _ k => inj A h k) ?_
  intro M hm
  let G := SimpleGraph.fromRel (fun x y => x ∈ A ∧ ∃ h : y ∈ Aᶜ, x ∉ M ⟨y, h⟩)
  refine ⟨G, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · intro u v h
    simp [G, SimpleGraph.fromRel_adj] at h
    grind
  · funext y
    ext x
    have hy := mem_compl.mp y.2
    have hs := mem_powerset.mp (Fintype.mem_piFinset.mp hm y)
    by_cases hx : x ∈ A
    · have hxy : x ≠ y.val := by grind
      simp [row, G, SimpleGraph.fromRel_adj, hx, hy, hxy]
    · simp [row, hx, show x ∉ M y from fun h => hx (hs h)]

private def linked (a x : V n) (G : SimpleGraph (V n)) :=
  ∃ y, G.Adj a y ∧ G.Adj x y

private noncomputable def miss (a x : V n) :=
  (graphs A).filter fun G => ¬linked a x G

-- If two vertices have no common neighbour, each outside vertex has
-- only three choices for the two incidence bits. Clear denominators.
private lemma pair {a x : V n} (ha : a ∈ A) (hx : x ∈ A) (hne : x ≠ a) :
    #(miss A a x) * 4 ^ #(Aᶜ) ≤ 3 ^ #(Aᶜ) * #(graphs A) := by
  let B := (A.erase a).erase x
  let R := A.powerset \ B.powerset
  have hB : B ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have e : #A = #B + 1 + 1 := by
    have u := card_erase_add_one (mem_erase.mpr ⟨hne, hx⟩ : x ∈ A.erase a)
    unfold B
    have v := card_erase_add_one ha
    omega
  have hr : #R * 4 = 3 * 2^#A := by
    have h := card_sdiff_add_card_eq_card (powerset_mono.mpr hB)
    rw [card_powerset, card_powerset, e, pow_succ, pow_succ] at h
    unfold R
    rw [e, pow_succ, pow_succ]
    omega
  have h : #(miss A a x) ≤ #(Fintype.piFinset fun _ : ↥(Aᶜ) => R) := by
    refine card_le_card_of_injOn (row A) ?_ ((inj A).mono (filter_subset _ _))
    intro G hG
    refine Fintype.mem_piFinset.mpr fun y => mem_sdiff.mpr
      ⟨mem_powerset.mpr (filter_subset _ _), fun hb => (mem_filter.mp hG).2 ⟨y, ?_⟩⟩
    have sub := mem_powerset.mp hb
    simp only [row, subset_iff, mem_filter, B, mem_erase] at sub
    grind
  simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe] at h
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← mul_pow, hr, mul_pow, count, pow_mul]

private lemma decay (m : ℕ) (h : 29 ≤ m) :
    20 * (m+2) * 3^m ≤ 4^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ, pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 4 ih)
    -- Associate both sides as a product with the same power.
    nlinarith [show 0 < 3^m by positivity, Nat.mul_le_mul_right (3^m) hm]

-- All vertices in A agree in every proper two-colouring.
private def fixedSide (G : SimpleGraph (V n)) :=
  ∀ B, cut B G → ∀ x ∈ A, ∀ y ∈ A, (x ∈ B) = (y ∈ B)

-- For one fixed reference vertex a, take a union bound over x ≠ a.
-- Each side loses at most one twentieth of the matrices.
private lemma loss (h : 1 < #A) (k : 29 ≤ #(Aᶜ)) (l : #A ≤ #(Aᶜ) + 2) :
    20 * #((graphs A).filter fun G => ¬fixedSide A G) ≤ #(graphs A) := by
  obtain ⟨a, ha, _, _, _⟩ := one_lt_card.mp h
  let I := A.erase a
  have sub : ((graphs A).filter fun G => ¬fixedSide A G) ⊆
      I.biUnion (miss A a) := by
    intro G hg
    obtain ⟨hg, hn⟩ := mem_filter.mp hg
    by_contra hbad
    apply hn
    intro B hc x hx y hy
    have t : ∀ z ∈ A, (z ∈ B) = (a ∈ B) := by
      intro z hz
      by_cases he : z = a
      · rw [he]
      have hh : linked a z G := by
        by_contra H
        exact hbad (mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨he, hz⟩, mem_filter.mpr ⟨hg, H⟩⟩)
      obtain ⟨u, p, q⟩ := hh
      have hp := hc _ _ p
      have hq := hc _ _ q
      grind
    exact (t x hx).trans (t y hy).symm
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4 ^ #(Aᶜ) by positivity)
  calc
    _ ≤ 20 * (∑ x ∈ I, #(miss A a x)) * 4 ^ #(Aᶜ) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le))
    _ ≤ 20 * (∑ _x ∈ I, 3 ^ #(Aᶜ) * #(graphs A)) := by
      rw [mul_assoc, sum_mul]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun x hx =>
        pair A ha (mem_erase.mp hx).2 (mem_erase.mp hx).1)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_comm (#(graphs A))]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 20 ((card_le_card (erase_subset a A)).trans l))).trans (decay _ k))

private noncomputable def rigid := (graphs A).filter fun G => ∀ B, cut B G → B = A ∨ B = Aᶜ

private lemma comp (G : SimpleGraph (V n)) : cut A G → cut Aᶜ G := by
  simp only [cut, mem_compl, ne_eq, eq_iff_iff]
  grind

-- The two tests force uniqueness up to swapping the sides. In particular
-- these graphs cannot admit a balanced cut, even if a new cut is chosen.
private lemma many (hn : 30 ≤ n) (ha : #A = n - 1) :
    9 * 2^((n - 1) * (n + 1)) ≤ 10 * #(rigid A) := by
  have hb : #(Aᶜ) = n + 1 := by rw [card_compl, Fintype.card_fin]; omega
  have hc : graphs Aᶜ = graphs A := by
    ext G
    simp only [graphs, mem_filter]
    exact and_congr_right fun _ => ⟨by simpa using comp Aᶜ G, comp A G⟩
  have u := loss A (by omega) (by omega) (by omega)
  have v := loss Aᶜ (by omega) (by rw [compl_compl]; omega) (by rw [compl_compl]; omega)
  rw [hc] at v
  have sub : graphs A ⊆ rigid A ∪ ((graphs A).filter fun G => ¬fixedSide A G) ∪
      ((graphs A).filter fun G => ¬fixedSide Aᶜ G) := by
    intro G h
    simp only [mem_union, rigid, mem_filter, h, true_and]
    by_cases p : fixedSide A G
    · by_cases q : fixedSide Aᶜ G
      · left; left
        intro B c
        obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < #A by omega)
        -- For an empty graph both sides could not be fixed.
        have d : ¬ cut {x} G := by
          intro e
          have := p _ e x hx y hy
          simp [Ne.symm hne] at this
        unfold cut at d
        push Not at d
        obtain ⟨i, j, hij, _⟩ := d
        have e := (mem_filter.mp h).2 i j hij
        have f := c i j hij
        specialize p B c
        specialize q B c
        simp only [mem_compl] at q
        by_cases b : (i ∈ A) = (i ∈ B)
        · left; ext z; grind
        · right; ext z; rw [mem_compl]; grind
      · exact Or.inr q
    · exact Or.inl (Or.inr p)
  have z := (card_le_card sub).trans (card_union_le _ _)
  have w := card_union_le (rigid A) ((graphs A).filter fun G => ¬fixedSide A G)
  rw [← ha, ← hb, ← count]
  omega

end CutCount
open CutCount

theorem OMA.solution : type_of% @OMA.S_mo_116884.main := by
  intro n hn
  let B := univ.filter (HasBalancedBipartition (n := n))
  let T := univ.filter (IsBipartite (n := n))
  let U := T \ B
  have hb : B ⊆ T := by
    intro G h
    obtain ⟨A, _, e⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, A, e⟩
  have cards : #U + #B = #T := card_sdiff_add_card_eq_card hb
  -- Exclude the side containing v to avoid counting both orientations.
  let v : V n := ⟨0, by omega⟩
  let S := powersetCard n ((univ : Finset (V n)).erase v)
  have b : #B ≤ (2 * n - 1).choose n * 2^(n * n) := by
    have sub : B ⊆ S.biUnion graphs := by
      intro G h
      obtain ⟨A, a, c⟩ := (mem_filter.mp h).2
      suffices ∃ D : Finset (V n), v ∉ D ∧ #D = n ∧ cut D G by
        obtain ⟨D, d, k, l⟩ := this
        exact mem_biUnion.mpr ⟨D, mem_powersetCard.mpr
          ⟨subset_erase.mpr ⟨subset_univ _, d⟩, k⟩, mem_filter.mpr ⟨mem_univ _, l⟩⟩
      by_cases e : v ∈ A
      · exact ⟨Aᶜ, by simpa, by rw [card_compl, Fintype.card_fin, a]; omega, comp A G c⟩
      · exact ⟨A, e, a, c⟩
    apply ((card_le_card sub).trans card_biUnion_le).trans
    have e : #S = (2 * n - 1).choose n := by simp [S, card_erase_of_mem]
    rw [← e]
    apply le_of_eq
    apply sum_const_nat
    intro A h
    have := (mem_powersetCard.mp h).2
    rw [count, card_compl, Fintype.card_fin, this, show 2 * n - n=n by omega]
  -- Count each rigid unbalanced graph by its unique smaller side.
  let I := powersetCard (n - 1) (univ : Finset (V n))
  have u : (2 * n).choose (n - 1) * (9 * 2^((n - 1) * (n + 1))) ≤ 10 * #U := by
    have sub : I.biUnion rigid ⊆ U := by
      intro G h
      obtain ⟨A, a, g⟩ := mem_biUnion.mp h
      have hA := (mem_powersetCard.mp a).2
      obtain ⟨f, r⟩ := mem_filter.mp g
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, A, (mem_filter.mp f).2⟩, ?_⟩
      intro k
      obtain ⟨D, d, c⟩ := (mem_filter.mp k).2
      rcases r D c with h|h <;> simp [h, card_compl, hA] at d <;> omega
    have dis : (I : Set (Finset (V n))).PairwiseDisjoint rigid := by
      intro A a D d ne
      apply disjoint_left.mpr
      intro G g j
      have ha := (mem_powersetCard.mp a).2
      have hd := (mem_powersetCard.mp d).2
      rcases (mem_filter.mp g).2 D (mem_filter.mp (mem_filter.mp j).1).2 with h|h
      · exact ne h.symm
      · rw [h, card_compl, Fintype.card_fin, ha] at hd
        omega
    apply le_trans _ (Nat.mul_le_mul_left 10 (card_le_card sub))
    rw [card_biUnion dis, mul_sum, ← show #I = (2 * n).choose (n - 1) by simp [I],
        ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun A h => many A hn (mem_powersetCard.mp h).2
  have e : (2 * n - 1).choose n * (2 * n) = (2 * n).choose (n - 1) * (n + 1) := by
    have p := Nat.choose_mul_succ_eq (2 * n - 1) n
    have q := Nat.choose_succ_right_eq (2 * n) (n - 1)
    rw [show 2 * n - 1 + 1=2 * n by omega, show 2 * n - n=n by omega] at p
    rw [show n - 1 + 1=n by omega, show 2 * n - (n - 1)=n + 1 by omega] at q
    exact p.trans q
  rw [show n * n = (n - 1) * (n + 1)+1 by
    have h : n - 1 + 1=n := by omega
    nlinarith, pow_succ] at b
  have w := Nat.mul_le_mul_right (2 * n) b
  rw [mul_right_comm, e] at w
  have g := Nat.mul_le_mul_right ((2 * n).choose (n - 1) * 2^((n - 1) * (n + 1)))
    (show 8 * (n + 1) ≤ 9 * n by omega)
  change 9 * #B ≤ 5 * #T
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  nlinarith [Nat.mul_le_mul_right n u, congrArg (· * n) cards]
