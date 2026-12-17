import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1

/-! If marked points are assigned an endpoint of a witness secant, only
two points per other anchor can receive that endpoint. Each rich line
determines an ordered pair of distinct marked points and hence an ordered
pair of distinct anchors. A popular pair of anchors supports linearly many
rich lines between two disjoint cells of size at most twice the anchor count.
There are linearly many such pairs after restricting to one marked multiplicity. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1_H1_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1 (line_through four_points)
open OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2 (cap_secant_card)

private lemma secant_room {V B : Finset ℝ²} (hBV : B ⊆ V)
    (hcap : NonCollinearFor 5 (V : Set ℝ²)) {a b : ℝ²}
    (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) :
    ((V \ B).filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 2 := by
  let S := (V \ B).filter (fun p => p ∈ line[ℝ,a,b])
  have ha' : a ∉ S := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 ha
  have hb' : b ∉ S := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hb
  have sub : insert a (insert b S) ⊆ V.filter (fun p => p ∈ line[ℝ,a,b]) := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_filter.mpr ⟨hBV ha, left_mem_affineSpan_pair ..⟩
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_filter.mpr ⟨hBV hb, right_mem_affineSpan_pair ..⟩
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have bound := (card_le_card sub).trans (cap_secant_card V hcap a b)
  rw [card_insert_of_notMem (by simp [hne,ha']), card_insert_of_notMem hb'] at bound
  change S.card ≤ 2
  omega

/-- The first endpoints of selected witness secants split the marked off-anchor
points into small, geometrically defined cells. -/
private lemma anchor_labels {V B : Finset ℝ²} (hBV : B ⊆ V)
    (hcap : NonCollinearFor 5 (V : Set ℝ²)) (W : ℝ² → Finset ℝ²)
    (hw : ∀ p ∈ V \ B, ∃ a ∈ W p, ∃ b ∈ W p, a ∈ B ∧ b ∈ B ∧ a ≠ b ∧ p ∈ line[ℝ,a,b]) :
    ∃ A : ℝ² → ℝ²,
      (∀ p ∈ V \ B, A p ∈ W p ∧ A p ∈ B ∧ ∃ b ∈ W p, b ∈ B ∧ A p ≠ b ∧ p ∈ line[ℝ,A p,b]) ∧
      ∀ a ∈ B, ((V \ B).filter (fun p => A p = a)).card ≤ 2 * B.card := by
  let A (p : ℝ²) := if h : p ∈ V \ B then (hw p h).choose else 0
  have spec (p : ℝ²) (hp : p ∈ V \ B) :
      A p ∈ W p ∧ A p ∈ B ∧ ∃ b ∈ W p, b ∈ B ∧ A p ≠ b ∧ p ∈ line[ℝ,A p,b] := by
    dsimp [A]
    rw [dif_pos hp]
    obtain ⟨ha,b,hb,haB,hbB,hne,hl⟩ := (hw p hp).choose_spec
    exact ⟨ha,haB,b,hb,hbB,hne,hl⟩
  refine ⟨A,spec,?_⟩
  intro a ha
  let K (b : ℝ²) := (V \ B).filter (fun p => p ∈ line[ℝ,a,b])
  have sub : (V \ B).filter (fun p => A p = a) ⊆ (B.erase a).biUnion K := by
    intro p hp
    obtain ⟨hp,ha'⟩ := mem_filter.mp hp
    obtain ⟨b,_,hb,hne,hl⟩ := (spec p hp).2.2
    rw [ha'] at hne hl
    exact mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hne.symm,hb⟩, mem_filter.mpr ⟨hp,hl⟩⟩
  calc
    _ ≤ ((B.erase a).biUnion K).card := card_le_card sub
    _ ≤ ∑ b ∈ B.erase a, (K b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ B.erase a, 2 := sum_le_sum (fun b hb =>
      secant_room hBV hcap ha (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm)
    _ ≤ 2 * B.card := by
      simp only [sum_const, smul_eq_mul]
      have := card_le_card (erase_subset a B)
      omega

/-- A quadratic family partitioned into O(n) bins, each of linear capacity,
has linearly many bins of linear size. -/
private lemma popular_bins {α β : Type*} [DecidableEq β] {s C n : ℕ}
    (hc : 0 < C) (hn : 0 < n)
    (E : Finset α) (I : Finset β) (f : α → β) (maps : ∀ e ∈ E, f e ∈ I)
    (dense : n^2 ≤ s * E.card) (bins : I.card ≤ C*n)
    (cap : ∀ i ∈ I, (E.filter (fun e => f e = i)).card ≤ 4*C*n) :
    ∃ J ⊆ I, n ≤ 8*C*s*J.card ∧
      ∀ i ∈ J, n ≤ 2*C*s*(E.filter (fun e => f e = i)).card := by
  let w := fun i => (E.filter (fun e => f e = i)).card
  let heavy := fun i => n ≤ 2*C*s*w i
  let J := I.filter heavy
  let K := I.filter fun i => ¬ heavy i
  refine ⟨J, filter_subset .., ?_, fun _ hi => (mem_filter.mp hi).2⟩
  have decomp : J.sum w + K.sum w = E.card :=
    (sum_filter_add_sum_filter_not I heavy w).trans (card_eq_sum_card_fiberwise maps).symm
  have light : (2*C*s) * K.sum w ≤ K.card * n := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _i ∈ K, n := sum_le_sum (fun i hi => le_of_not_ge (mem_filter.mp hi).2)
      _ = _ := by simp
  have big : J.sum w ≤ J.card * (4*C*n) := by
    calc
      _ ≤ ∑ _i ∈ J, 4*C*n := sum_le_sum (fun i hi => cap i (mem_filter.mp hi).1)
      _ = _ := by simp
  have kbd : K.card ≤ C*n := (card_le_card (filter_subset ..)).trans bins
  have low := light.trans (Nat.mul_le_mul_right n kbd)
  have ed : 2*C*n^2 ≤ (2*C*s) * (J.sum w + K.sum w) := by
    rw [decomp, mul_assoc (2*C)]
    exact Nat.mul_le_mul_left _ dense
  rw [Nat.mul_add] at ed
  have big' := Nat.mul_le_mul_left (2*C*s) big
  have hcanc : C*n*n ≤ C*n*(8*C*s*J.card) := by nlinarith only [ed,low,big']
  exact Nat.le_of_mul_le_mul_left hcanc (by positivity)

private lemma anchor_pair_extraction {n s C : ℕ} (hn : 0 < n) (hc : 0 < C)
    {T V B : Finset ℝ²} (hBV : B ⊆ V) (hVT : V ⊆ T)
    (hcap : NonCollinearFor 5 (T : Set ℝ²)) (hB : B.card^2 ≤ C*n)
    (W : ℝ² → Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) (dense : n^2 ≤ s*G.card)
    (hw : ∀ p ∈ V \ B, ∃ a ∈ W p, ∃ b ∈ W p, a ∈ B ∧ b ∈ B ∧ a ≠ b ∧ p ∈ line[ℝ,a,b])
    (marked : ∀ L ∈ G, 3 ≤ (V.filter (fun p => p ∈ L)).card)
    (rich : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (avoid : ∀ L ∈ G, ∀ p ∈ T, p ∈ L → p ∉ B)
    (sep : ∀ L ∈ G, ∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
      ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ,a,b]) :
    ∃ A : ℝ² → ℝ²,
      (∀ p ∈ V \ B, A p ∈ W p ∧ A p ∈ B ∧ ∃ b ∈ W p, b ∈ B ∧ A p ≠ b ∧ p ∈ line[ℝ,A p,b]) ∧
      (∀ a ∈ B, ((V \ B).filter (fun p => A p = a)).card ≤ 2*B.card) ∧
      ∃ F ⊆ B.offDiag, n ≤ 8*C*s*F.card ∧ ∀ u ∈ F,
        n ≤ 2*C*s*(G.filter (fun L => ∃ p ∈ V \ B, ∃ q ∈ V \ B,
          p ∈ L ∧ q ∈ L ∧ A p = u.1 ∧ A q = u.2)).card := by
  obtain ⟨A,anchors,cap⟩ := anchor_labels hBV
    (NonCollinearFor.subset (coe_subset.mpr hVT) hcap) W hw
  refine ⟨A,anchors,cap,?_⟩
  have choosePair (L : AffineSubspace ℝ ℝ²) (hL : L ∈ G) :
      ∃ r : ℝ² × ℝ², r.1 ∈ V \ B ∧ r.2 ∈ V \ B ∧
        r.1 ∈ L ∧ r.2 ∈ L ∧ r.1 ≠ r.2 := by
    have h := marked L hL
    obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp (show 1 < (V.filter (fun p => p ∈ L)).card by omega)
    obtain ⟨hp,hpL⟩ := mem_filter.mp hp
    obtain ⟨hq,hqL⟩ := mem_filter.mp hq
    exact ⟨(p,q),mem_sdiff.mpr ⟨hp,avoid L hL p (hVT hp) hpL⟩,
      mem_sdiff.mpr ⟨hq,avoid L hL q (hVT hq) hqL⟩,hpL,hqL,hne⟩
  let r (L : AffineSubspace ℝ ℝ²) : ℝ² × ℝ² := if h : L ∈ G then (choosePair L h).choose else 0
  have rs (L) (hL : L ∈ G) :
      (r L).1 ∈ V \ B ∧ (r L).2 ∈ V \ B ∧ (r L).1 ∈ L ∧ (r L).2 ∈ L ∧ (r L).1 ≠ (r L).2 := by
    simpa [r,hL] using (choosePair L hL).choose_spec
  let f := fun L => (A (r L).1, A (r L).2)
  have maps (L) (hL : L ∈ G) : f L ∈ B.offDiag := by
    obtain ⟨hp,hq,hpL,hqL,hne⟩ := rs L hL
    obtain ⟨ha,haB,b,hb,_,_,_⟩ := anchors _ hp
    obtain ⟨hz,hzB,_⟩ := anchors _ hq
    refine mem_offDiag.mpr ⟨haB,hzB,?_⟩
    intro eq
    have out := sep L hL _ (hVT (mem_sdiff.mp hp).1) hpL _ (hVT (mem_sdiff.mp hq).1) hqL hne
      _ ha b hb _ hz
    apply out
    change A (r L).1 = A (r L).2 at eq
    rw [← eq]
    exact left_mem_affineSpan_pair ..
  have r_inj : Set.InjOn r (↑G) := by
    intro L hL M hM hr
    obtain ⟨_,_,hp,hq,hn⟩ := rs L hL
    obtain ⟨_,_,hp',hq',hn'⟩ := rs M hM
    rw [← line_through (rich L hL) hp hq hn, ← line_through (rich M hM) hp' hq' hn', hr]
  let cell (a : ℝ²) := (V \ B).filter (fun p => A p = a)
  have capbin (u) (hu : u ∈ B.offDiag) : (G.filter (fun L => f L = u)).card ≤ 4*C*n := by
    let K := G.filter (fun L => f L = u)
    have sub : K.image r ⊆ cell u.1 ×ˢ cell u.2 := by
      intro v hv
      obtain ⟨L,hL,rfl⟩ := mem_image.mp hv
      obtain ⟨hL,heq⟩ := mem_filter.mp hL
      obtain ⟨hp,hq,_⟩ := rs L hL
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hp, congrArg Prod.fst heq⟩,
        mem_filter.mpr ⟨hq, congrArg Prod.snd heq⟩⟩
    calc
      K.card = (K.image r).card := (card_image_of_injOn (r_inj.mono (coe_subset.mpr (filter_subset ..)))).symm
      _ ≤ (cell u.1 ×ˢ cell u.2).card := card_le_card sub
      _ = (cell u.1).card * (cell u.2).card := card_product ..
      _ ≤ (2*B.card) * (2*B.card) := Nat.mul_le_mul (cap _ (mem_offDiag.mp hu).1) (cap _ (mem_offDiag.mp hu).2.1)
      _ ≤ 4*C*n := by nlinarith only [hB]
  have bins : B.offDiag.card ≤ C*n := by
    rw [offDiag_card]
    exact (Nat.sub_le ..).trans (by simpa [sq] using hB)
  obtain ⟨F,hF,hcard,hpop⟩ := popular_bins hc hn G B.offDiag f maps dense bins capbin
  refine ⟨F,hF,hcard,?_⟩
  intro u hu
  apply (hpop u hu).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro L hL
  have hLG : L ∈ G := (mem_filter.mp hL).1
  have heq : f L = u := (mem_filter.mp hL).2
  obtain ⟨hp,hq,hpL,hqL,_⟩ := rs L hLG
  exact mem_filter.mpr ⟨hLG,(r L).1,hp,(r L).2,hq,hpL,hqL,
    congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Curve capture when every retained line has exactly 3 marked points and
many ordered anchor pairs support a linear number of lines between their cells. -/
def H1 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 1 ≤ C → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
  NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
  9 * n ≤ s * V.card → 16 ≤ B.card → 2 * V.card ≤ n →
  ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
  (G : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G.card →
  (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
  ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
  a ≠ b ∧ c' ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c',e] ∧
  p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c',e]) →
  (∀ L ∈ G, (V.filter (fun p => p ∈ L)).card = 3) →
  (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
  (∀ p ∈ T, p ∈ L → p ∉ B) ∧
  (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
  ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ,a,b]) ∧
  ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
  ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i,j)) →
  (∃ A : ℝ² → ℝ²,
      (∀ p ∈ V \ B, A p ∈ W p ∧ A p ∈ B ∧ ∃ b ∈ W p, b ∈ B ∧ A p ≠ b ∧ p ∈ line[ℝ,A p,b]) ∧
      (∀ a ∈ B, ((V \ B).filter (fun p => A p = a)).card ≤ 2*B.card) ∧
      ∃ F ⊆ B.offDiag, n ≤ 8*C*s*F.card ∧ ∀ u ∈ F,
        n ≤ 2*C*s*(G.filter (fun L => ∃ p ∈ V \ B, ∃ q ∈ V \ B,
          p ∈ L ∧ q ∈ L ∧ A p = u.1 ∧ A q = u.2)).card) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
  c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

/-- Curve capture when every retained line has exactly 4 marked points and
many ordered anchor pairs support a linear number of lines between their cells. -/
def H2 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 1 ≤ C → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
  NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
  9 * n ≤ s * V.card → 16 ≤ B.card → 2 * V.card ≤ n →
  ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
  (G : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G.card →
  (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
  ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
  a ≠ b ∧ c' ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c',e] ∧
  p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c',e]) →
  (∀ L ∈ G, (V.filter (fun p => p ∈ L)).card = 4) →
  (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
  (∀ p ∈ T, p ∈ L → p ∉ B) ∧
  (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
  ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ,a,b]) ∧
  ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
  ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i,j)) →
  (∃ A : ℝ² → ℝ²,
      (∀ p ∈ V \ B, A p ∈ W p ∧ A p ∈ B ∧ ∃ b ∈ W p, b ∈ B ∧ A p ≠ b ∧ p ∈ line[ℝ,A p,b]) ∧
      (∀ a ∈ B, ((V \ B).filter (fun p => A p = a)).card ≤ 2*B.card) ∧
      ∃ F ⊆ B.offDiag, n ≤ 8*C*s*F.card ∧ ∀ u ∈ F,
        n ≤ 2*C*s*(G.filter (fun L => ∃ p ∈ V \ B, ∃ q ∈ V \ B,
          p ∈ L ∧ q ∈ L ∧ A p = u.1 ∧ A q = u.2)).card) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
  c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1.H1 := by
  intro tri quad s C hs hc
  obtain ⟨d₃,c₃,hc₃,N₃,h₃⟩ := tri (2*s) C (by omega) hc
  obtain ⟨d₄,c₄,hc₄,N₄,h₄⟩ := quad (2*s) C (by omega) hc
  refine ⟨max d₃ d₄,min c₃ c₄,lt_min hc₃ hc₄,max 1 (max N₃ N₄),?_⟩
  intro n hn T V B hT hBV hVT hcap hB hV hBmin hVmax W χ G dense hw marked rich
  have hnpos : 0 < n := by omega
  have w' (p) (hp : p ∈ V \ B) :
      ∃ a ∈ W p, ∃ b ∈ W p, a ∈ B ∧ b ∈ B ∧ a ≠ b ∧ p ∈ line[ℝ,a,b] := by
    obtain ⟨inV,out⟩ := mem_sdiff.mp hp
    obtain ⟨subset,_hsize,a,ha,b,hb,_,_,_,_,hab,_,_,hl,_⟩ := hw p (hVT inV) out
    exact ⟨a,ha,b,hb,subset ha,subset hb,hab,hl⟩
  have prepare (K : Finset (AffineSubspace ℝ ℝ²)) (hKG : K ⊆ G) (hden : n^2 ≤ (2*s)*K.card) :=
    anchor_pair_extraction hnpos hc hBV hVT hcap hB W K hden w'
      (fun L hL => marked L (hKG hL)) (fun L hL => (rich L (hKG hL)).1)
      (fun L hL => (rich L (hKG hL)).2.1) (fun L hL => (rich L (hKG hL)).2.2.1)
  let three := fun L : AffineSubspace ℝ ℝ² => (V.filter (fun p => p ∈ L)).card = 3
  let K₃ := G.filter three
  let K₄ := G.filter (fun L => ¬ three L)
  have vden : 9*n ≤ (2*s)*V.card := hV.trans (Nat.mul_le_mul_right _ (by omega))
  by_cases den₃ : n^2 ≤ (2*s)*K₃.card
  · have sub : K₃ ⊆ G := filter_subset ..
    obtain ⟨P,hp,hd,roots⟩ := h₃ n (by omega) T V B hT hBV hVT hcap hB vden hBmin hVmax
      W χ K₃ den₃ hw (fun L hL => (mem_filter.mp hL).2) (fun L hL => rich L (sub hL))
      (prepare K₃ sub den₃)
    exact ⟨P,hp,hd.trans (le_max_left ..),
      (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg n)).trans roots⟩
  · have partition : K₃.card + K₄.card = G.card := card_filter_add_card_filter_not ..
    have twice := Nat.mul_le_mul_left 2 dense
    rw [← partition, Nat.mul_add] at twice
    have den₄ : n^2 ≤ (2*s)*K₄.card := by nlinarith only [twice,den₃]
    have sub : K₄ ⊆ G := filter_subset ..
    have exactFour (L) (hL : L ∈ K₄) : (V.filter (fun p => p ∈ L)).card = 4 := by
      have low := marked L (sub hL)
      have neq : (V.filter (fun p => p ∈ L)).card ≠ 3 := (mem_filter.mp hL).2
      have upper := (card_le_card (filter_subset_filter (fun p => p ∈ L) hVT)).trans_eq
        (four_points (rich L (sub hL)).1)
      omega
    obtain ⟨P,hp,hd,roots⟩ := h₄ n (by omega) T V B hT hBV hVT hcap hB vden hBmin hVmax
      W χ K₄ den₄ hw exactFour (fun L hL => rich L (sub hL)) (prepare K₄ sub den₄)
    exact ⟨P,hp,hd.trans (le_max_right ..),
      (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg n)).trans roots⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1_H1_R2
