import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1

/-!
A reduction to configurations with disjoint anchor incidences along each counted line
and a uniform secant condition in the first vertex class.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

private lemma card_biUnion_real {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (r : ℝ)
    (hf : ∀ a ∈ s, ((f a).card : ℝ) ≤ r) :
    ((s.biUnion f).card : ℝ) ≤ (s.card : ℝ) * r := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert a s ha ih =>
      intro hf
      have he : (insert a s).biUnion f = f a ∪ s.biUnion f := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨j, rfl | hj, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨j, hj, hx⟩
        · rintro (hx | ⟨j, hj, hx⟩)
          · exact ⟨a, Or.inl rfl, hx⟩
          · exact ⟨j, Or.inr hj, hx⟩
      rw [he, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hu : ((f a ∪ s.biUnion f).card : ℝ) ≤
          ((f a).card : ℝ) + ((s.biUnion f).card : ℝ) := by
        exact_mod_cast (Finset.card_union_le (f a) (s.biUnion f))
      have ha' := hf a (Finset.mem_insert_self a s)
      have hs' := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      linarith only [hu, ha', hs']

private lemma line_eq_of_two_points {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) {x y : ℝ²}
    (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) :
    line[ℝ, x, y] = L := by
  obtain ⟨p, _, q, _, hpq, he⟩ := hL.1
  have hl : line[ℝ, x, y] ≤ L := affineSpan_le.mpr (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  have hd : (line[ℝ, x, y]).direction ≤ L.direction := AffineSubspace.direction_le hl
  have hxrank : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  have hLrank : Module.finrank ℝ L.direction = 1 := by
    rw [← he, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  exact AffineSubspace.ext_of_direction_eq
    (Submodule.eq_of_le_of_finrank_eq hd (hxrank.trans hLrank.symm))
    ⟨x, left_mem_affineSpan_pair ℝ x y, hx⟩

private lemma point_of_card_one {C : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hc : (C.filter (fun p => p ∈ L)).card = 1) :
    ∃ p ∈ C, p ∈ L ∧ ∀ q ∈ C, q ∈ L → q = p := by
  obtain ⟨p, he⟩ := Finset.card_eq_one.mp hc
  have hp : p ∈ C.filter (fun q => q ∈ L) := by rw [he]; simp
  obtain ⟨hpC, hpL⟩ := Finset.mem_filter.mp hp
  refine ⟨p, hpC, hpL, ?_⟩
  intro q hqC hqL
  have hq : q ∈ C.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hqC, hqL⟩
  rw [he] at hq
  exact Finset.mem_singleton.mp hq

private lemma prune {α β : Type*} (W : Finset α) (F : Finset β)
    (I : α → β → Prop) {d : ℝ} (hd : 0 ≤ d) :
    ∃ U ⊆ W, ∃ S ⊆ F,
      (F.card : ℝ) - (W.card : ℝ) * d ≤ S.card ∧
      (∀ p ∈ U, d ≤ (S.filter (I p)).card) ∧
      (∀ p ∈ W, ∀ e ∈ S, I p e → p ∈ U) := by
  classical
  have aux : ∀ m (W : Finset α) (F : Finset β), W.card ≤ m →
      ∃ U ⊆ W, ∃ S ⊆ F,
        (F.card : ℝ) - (W.card : ℝ) * d ≤ S.card ∧
        (∀ p ∈ U, d ≤ (S.filter (I p)).card) ∧
        (∀ p ∈ W, ∀ e ∈ S, I p e → p ∈ U) := by
    intro m
    induction m with
    | zero =>
        intro W F hW
        have he : W = ∅ := Finset.card_eq_zero.mp (by omega)
        subst W
        exact ⟨∅, fun _ h => h, F, fun _ h => h, by simp, by simp, by simp⟩
    | succ m ih =>
        intro W F hW
        by_cases hb : ∃ p ∈ W, ((F.filter (I p)).card : ℝ) < d
        · obtain ⟨p, hpW, hp⟩ := hb
          let F' := F.filter (fun e => ¬ I p e)
          have hpartition : F' ∪ F.filter (I p) = F := by
            ext e
            by_cases he : I p e <;> simp [F', he]
          have hcut : (F.card : ℝ) ≤ (F'.card : ℝ) + ((F.filter (I p)).card : ℝ) := by
            have h := Finset.card_union_le F' (F.filter (I p))
            rw [hpartition] at h
            exact_mod_cast h
          have herase : (W.erase p).card + 1 = W.card := by
            have hpos : 0 < W.card := Finset.card_pos.mpr ⟨p, hpW⟩
            rw [Finset.card_erase_of_mem hpW]
            omega
          obtain ⟨U, hUW, S, hSF, hcount, hdeg, hclosed⟩ :=
            ih (W.erase p) F' (by omega)
          refine ⟨U, fun x hx => (Finset.mem_erase.mp (hUW hx)).2,
            S, fun e he => (Finset.mem_filter.mp (hSF he)).1, ?_, hdeg, ?_⟩
          · have hcast : ((W.erase p).card : ℝ) + 1 = (W.card : ℝ) := by
              exact_mod_cast herase
            have hcost : (((W.erase p).card : ℝ) + 1) * d = (W.card : ℝ) * d :=
              congrArg (fun x : ℝ => x * d) hcast
            nlinarith only [hcut, hp, hcount, hcost]
          · intro x hx e he hI
            have hxne : x ≠ p := by
              rintro rfl
              exact (Finset.mem_filter.mp (hSF he)).2 hI
            exact hclosed x (Finset.mem_erase.mpr ⟨hxne, hx⟩) e he hI
        · refine ⟨W, fun _ h => h, F, fun _ h => h,
            sub_le_self _ (mul_nonneg (by positivity) hd), ?_, fun _ hp _ _ _ => hp⟩
          intro p hp
          exact le_of_not_gt (fun h => hb ⟨p, hp, h⟩)
  exact aux W.card W F le_rfl

def H1 : Prop :=
  ∀ (K : ℕ) (δ : ℝ), 5 ≤ K → 0 < δ → 7 * δ < 1 →
  ∃ N : ℕ, ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
  NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
  4 * V.card < B.card ^ 2 → B.card ^ 2 ≤ K * V.card →
  (δ / 2) * (V.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (V : Set ℝ²)).ncard →
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
  (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
  ∀ C : Fin 4 → Finset ℝ², (∀ i, C i ⊆ V) →
  Pairwise (fun i j => Disjoint (C i) (C j)) → (∀ i, δ * (V.card : ℝ) ≤ (C i).card) →
  (∀ p ∈ C 0, ¬ ∃ a ∈ B, ∃ b ∈ B, ∃ q ∈ V,
    a ≠ b ∧ q ≠ p ∧ p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, b]) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (V.card : ℝ) ^ 2 ≤ A.card →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    (∀ i, ((C i).filter (fun p => p ∈ L)).card = 1) ∧
    (∀ i : Fin 2, Set.InjOn (fun p : ℝ² => p i) {p | p ∈ V ∧ p ∈ L}) ∧
    (∀ b ∈ B, Set.Subsingleton {p : ℝ² | p ∈ V ∧ p ∈ L ∧
      ∃ a ∈ B, a ≠ b ∧ p ∈ line[ℝ, b, a]})) →
  (∀ i, ∀ p ∈ C i, δ * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) → False

def H2 : Prop :=
  ∀ (K : ℕ) (δ : ℝ), 5 ≤ K → 0 < δ → 7 * δ < 1 →
  ∃ N : ℕ, ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
  NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
  4 * V.card < B.card ^ 2 → B.card ^ 2 ≤ K * V.card →
  (δ / 2) * (V.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (V : Set ℝ²)).ncard →
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
  (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
  ∀ C : Fin 4 → Finset ℝ², (∀ i, C i ⊆ V) →
  Pairwise (fun i j => Disjoint (C i) (C j)) → (∀ i, δ * (V.card : ℝ) ≤ (C i).card) →
  (∀ p ∈ C 0, ∃ a ∈ B, ∃ b ∈ B, ∃ q ∈ V,
    a ≠ b ∧ q ≠ p ∧ p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, b]) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (V.card : ℝ) ^ 2 ≤ A.card →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    (∀ i, ((C i).filter (fun p => p ∈ L)).card = 1) ∧
    (∀ i : Fin 2, Set.InjOn (fun p : ℝ² => p i) {p | p ∈ V ∧ p ∈ L}) ∧
    (∀ b ∈ B, Set.Subsingleton {p : ℝ² | p ∈ V ∧ p ∈ L ∧
      ∃ a ∈ B, a ≠ b ∧ p ∈ line[ℝ, b, a]})) →
  (∀ i, ∀ p ∈ C i, δ * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) → False

theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1.H2 := by
  classical
  intro h1 h2 K η hK hη hη7
  let δ : ℝ := η / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ7 : 7 * δ < 1 := by dsimp [δ]; linarith
  obtain ⟨N₁, hN₁⟩ := h1 K δ hK hδ hδ7
  obtain ⟨N₂, hN₂⟩ := h2 K δ hK hδ hδ7
  let M : ℕ := Nat.ceil (((8 * (K : ℝ)) ^ 2 * (K : ℝ)) / η ^ 2)
  refine ⟨max (max N₁ N₂) (max 1 M), ?_⟩
  intro V B hN hVB hnc hLower hUpper hord hcap hgen
    V0 V1 V2 V3 hsub hd _ _ _ _ A hA hA4 hslope _
  have hN12 : max N₁ N₂ ≤ V.card := (le_max_left _ _).trans hN
  have hNM : max 1 M ≤ V.card := (le_max_right _ _).trans hN
  have hOne : 1 ≤ V.card := (le_max_left _ _).trans hNM
  have hn : (0 : ℝ) < V.card := by
    exact_mod_cast (show 0 < V.card by omega)
  have hM : M ≤ V.card := (le_max_right _ _).trans hNM
  have hsize : (8 * (K : ℝ)) ^ 2 * (K : ℝ) ≤ (V.card : ℝ) * η ^ 2 := by
    have hceil : ((8 * (K : ℝ)) ^ 2 * (K : ℝ)) / η ^ 2 ≤ (M : ℝ) :=
      Nat.le_ceil _
    have hMR : (M : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hM
    exact (div_le_iff₀ (sq_pos_of_pos hη)).mp (hceil.trans hMR)
  have hUpperR : (B.card : ℝ) ^ 2 ≤ (K : ℝ) * (V.card : ℝ) := by
    exact_mod_cast hUpper
  have hsq : (8 * (K : ℝ) * (B.card : ℝ)) ^ 2 ≤ (η * (V.card : ℝ)) ^ 2 := by
    calc
      _ = (8 * (K : ℝ)) ^ 2 * (B.card : ℝ) ^ 2 := by ring
      _ ≤ (8 * (K : ℝ)) ^ 2 * ((K : ℝ) * (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hUpperR (sq_nonneg _)
      _ = ((8 * (K : ℝ)) ^ 2 * (K : ℝ)) * (V.card : ℝ) := by ring
      _ ≤ ((V.card : ℝ) * η ^ 2) * (V.card : ℝ) :=
        mul_le_mul_of_nonneg_right hsize hn.le
      _ = _ := by ring
  have hsmall : 8 * (K : ℝ) * (B.card : ℝ) ≤ η * (V.card : ℝ) := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < 8 * (K : ℝ) * (B.card : ℝ) + η * (V.card : ℝ) by positivity)
    nlinarith only [hsq, hp]
  have hloss : 4 * (B.card : ℝ) ^ 3 ≤ (η / 2) * (V.card : ℝ) ^ 2 := by
    calc
      _ = (4 * (B.card : ℝ)) * (B.card : ℝ) ^ 2 := by ring
      _ ≤ (4 * (B.card : ℝ)) * ((K : ℝ) * (V.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hUpperR (by positivity)
      _ = (8 * (K : ℝ) * (B.card : ℝ)) * ((V.card : ℝ) / 2) := by ring
      _ ≤ (η * (V.card : ℝ)) * ((V.card : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by ring

  let D (b : ℝ²) : Finset ℝ² :=
    B.biUnion (fun a => if a = b then ∅ else V.filter (fun p => p ∈ line[ℝ, b, a]))
  let Bad : Finset (AffineSubspace ℝ ℝ²) :=
    B.biUnion (fun b => (D b ×ˢ D b).image (fun pq => line[ℝ, pq.1, pq.2]))
  have hD (b : ℝ²) (hb : b ∈ B) : ((D b).card : ℝ) ≤ (B.card : ℝ) * 2 := by
    dsimp only [D]
    apply card_biUnion_real
    intro a ha
    by_cases hab : a = b
    · simp [hab]
    · simp only [if_neg hab]
      have hba : b ≠ a := fun he => hab he.symm
      exact_mod_cast (hcap b hb a ha hba)
  have hBad : (Bad.card : ℝ) ≤ 4 * (B.card : ℝ) ^ 3 := by
    calc
      (Bad.card : ℝ) ≤ (B.card : ℝ) * ((B.card : ℝ) * 2) ^ 2 := by
        dsimp only [Bad]
        apply card_biUnion_real
        intro b hb
        have hm : ((D b ×ˢ D b).image (fun pq => line[ℝ, pq.1, pq.2])).card ≤
            (D b).card * (D b).card :=
          Finset.card_image_le.trans (by rw [Finset.card_product])
        have hmR : (((D b ×ˢ D b).image (fun pq => line[ℝ, pq.1, pq.2])).card : ℝ) ≤
            ((D b).card : ℝ) * ((D b).card : ℝ) := by exact_mod_cast hm
        exact hmR.trans (by
          rw [pow_two]
          exact mul_le_mul (hD b hb) (hD b hb) (by positivity) (by positivity))
      _ = _ := by ring
  have hTouch (b p : ℝ²) (hp : p ∈ V)
      (h : ∃ a ∈ B, a ≠ b ∧ p ∈ line[ℝ, b, a]) : p ∈ D b := by
    obtain ⟨a, ha, hab, hpL⟩ := h
    dsimp only [D]
    exact Finset.mem_biUnion.mpr ⟨a, ha, by simp [hab, hp, hpL]⟩
  let G := A \ Bad
  have hClean (L : AffineSubspace ℝ ℝ²) (hL : L ∈ G) :
      ∀ b ∈ B, Set.Subsingleton {p : ℝ² | p ∈ V ∧ p ∈ L ∧
        ∃ a ∈ B, a ≠ b ∧ p ∈ line[ℝ, b, a]} := by
    intro b hb p hp q hq
    rcases hp with ⟨hpV, hpL, hpB⟩
    rcases hq with ⟨hqV, hqL, hqB⟩
    by_contra hpq
    have hbad : L ∈ Bad := by
      dsimp only [Bad]
      refine Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ?_⟩
      exact ⟨(p, q), Finset.mem_product.mpr ⟨hTouch b p hpV hpB, hTouch b q hqV hqB⟩,
        line_eq_of_two_points (hA4 L (Finset.mem_sdiff.mp hL).1).1 hpq hpL hqL⟩
    exact (Finset.mem_sdiff.mp hL).2 hbad
  have hcoverA : A ⊆ G ∪ Bad := by
    intro L hL
    by_cases hb : L ∈ Bad
    · exact Finset.mem_union.mpr (Or.inr hb)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hL, hb⟩))
  have hcoverAR : (A.card : ℝ) ≤ (G.card : ℝ) + (Bad.card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hcoverA).trans (Finset.card_union_le G Bad))
  have hG : (η / 2) * (V.card : ℝ) ^ 2 ≤ G.card := by
    nlinarith only [hA, hcoverAR, hBad.trans hloss]

  let doubleHit (p : ℝ²) : Prop :=
    ∃ a ∈ B, ∃ b ∈ B, ∃ q ∈ V,
      a ≠ b ∧ q ≠ p ∧ p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, b]
  let G₁ := G.filter (fun L => ∀ p ∈ V0, p ∈ L → ¬ doubleHit p)
  let G₂ := G.filter (fun L => ∀ p ∈ V0, p ∈ L → doubleHit p)
  have hcoverG : G ⊆ G₁ ∪ G₂ := by
    intro L hL
    obtain ⟨p, _, _, hunique⟩ :=
      point_of_card_one (hA4 L (Finset.mem_sdiff.mp hL).1).2.1
    by_cases hp : doubleHit p
    · apply Finset.mem_union.mpr
      refine Or.inr (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro q hq hqL
      rw [hunique q hq hqL]
      exact hp
    · apply Finset.mem_union.mpr
      refine Or.inl (Finset.mem_filter.mpr ⟨hL, ?_⟩)
      intro q hq hqL
      rw [hunique q hq hqL]
      exact hp
  have hcoverGR : (G.card : ℝ) ≤ (G₁.card : ℝ) + (G₂.card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hcoverG).trans (Finset.card_union_le G₁ G₂))
  obtain ⟨T, hTG, hT, hTag⟩ :
      ∃ T : Finset (AffineSubspace ℝ ℝ²), T ⊆ G ∧
        2 * δ * (V.card : ℝ) ^ 2 ≤ T.card ∧
        ((∀ L ∈ T, ∀ p ∈ V0, p ∈ L → ¬ doubleHit p) ∨
          (∀ L ∈ T, ∀ p ∈ V0, p ∈ L → doubleHit p)) := by
    by_cases h : 2 * δ * (V.card : ℝ) ^ 2 ≤ G₁.card
    · exact ⟨G₁, fun L hL => (Finset.mem_filter.mp hL).1, h,
        Or.inl (fun L hL => (Finset.mem_filter.mp hL).2)⟩
    · have h' : 2 * δ * (V.card : ℝ) ^ 2 ≤ G₂.card := by
        dsimp only [δ] at h ⊢
        nlinarith only [h, hG, hcoverGR]
      exact ⟨G₂, fun L hL => (Finset.mem_filter.mp hL).1, h',
        Or.inr (fun L hL => (Finset.mem_filter.mp hL).2)⟩

  obtain ⟨U, _, S, hST, hcount, hdeg, hclosed⟩ :=
    prune V T (fun p L => p ∈ L) (d := δ * (V.card : ℝ)) (mul_nonneg hδ.le hn.le)
  have hS : δ * (V.card : ℝ) ^ 2 ≤ S.card := by
    nlinarith only [hT, hcount]
  have hSG : S ⊆ G := hST.trans hTG
  have hSA : S ⊆ A := fun L hL => (Finset.mem_sdiff.mp (hSG hL)).1
  let E : Fin 4 → Finset ℝ² := fun i =>
    if i.val = 0 then V0 else if i.val = 1 then V1 else if i.val = 2 then V2 else V3
  let C : Fin 4 → Finset ℝ² := fun i => E i ∩ U
  have hEsub : ∀ i, E i ⊆ V := by
    intro i
    fin_cases i
    · exact hsub.1
    · exact hsub.2.1
    · exact hsub.2.2.1
    · exact hsub.2.2.2
  obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := hd
  have hEdisj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact hd01
      | exact hd02
      | exact hd03
      | exact hd12
      | exact hd13
      | exact hd23
      | exact hd01.symm
      | exact hd02.symm
      | exact hd03.symm
      | exact hd12.symm
      | exact hd13.symm
      | exact hd23.symm
  have hCsub : ∀ i, C i ⊆ V :=
    fun i _ hp => hEsub i (Finset.mem_inter.mp hp).1
  have hCdisj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact Finset.disjoint_left.mpr (fun p hp hq =>
      Finset.disjoint_left.mp (hEdisj hij) (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1)
  have hCone (L : AffineSubspace ℝ ℝ²) (hL : L ∈ S) :
      ∀ i, ((C i).filter (fun p => p ∈ L)).card = 1 := by
    intro i
    have he : (C i).filter (fun p => p ∈ L) = (E i).filter (fun p => p ∈ L) := by
      ext p
      simp only [C, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hp, _⟩, hpL⟩
        exact ⟨hp, hpL⟩
      · rintro ⟨hp, hpL⟩
        exact ⟨⟨hp, hclosed p (hEsub i hp) L hL hpL⟩, hpL⟩
    rw [he]
    have ha := hA4 L (hSA hL)
    fin_cases i
    · exact ha.2.1
    · exact ha.2.2.1
    · exact ha.2.2.2.1
    · exact ha.2.2.2.2
  have hCsize : ∀ i, δ * (V.card : ℝ) ≤ (C i).card := by
    intro i
    obtain ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j := by
      by_cases hi : i = 0
      · exact ⟨1, by simp [hi]⟩
      · exact ⟨0, hi⟩
    have himage : S ⊆ (C i ×ˢ V).image (fun pq => line[ℝ, pq.1, pq.2]) := by
      intro L hL
      obtain ⟨p, hp, hpL, _⟩ := point_of_card_one (hCone L hL i)
      obtain ⟨q, hq, hqL, _⟩ := point_of_card_one (hCone L hL j)
      have hpq : p ≠ q := by
        rintro rfl
        exact Finset.disjoint_left.mp (hCdisj hij) hp hq
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hCsub j hq⟩,
        line_eq_of_two_points (hA4 L (hSA hL)).1 hpq hpL hqL⟩
    have hpairs : S.card ≤ (C i).card * V.card :=
      (Finset.card_le_card himage).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))
    have hpairsR : (S.card : ℝ) ≤ ((C i).card : ℝ) * (V.card : ℝ) := by
      exact_mod_cast hpairs
    by_contra! hsmallClass
    have hproduct := mul_lt_mul_of_pos_right hsmallClass hn
    nlinarith only [hS, hpairsR, hproduct]
  have hCdeg : ∀ i, ∀ p ∈ C i, δ * (V.card : ℝ) ≤ (S.filter (fun L => p ∈ L)).card :=
    fun i p hp => hdeg p (Finset.mem_inter.mp hp).2
  have hSdata : ∀ L ∈ S, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (∀ i, ((C i).filter (fun p => p ∈ L)).card = 1) ∧
      (∀ i : Fin 2, Set.InjOn (fun p : ℝ² => p i) {p | p ∈ V ∧ p ∈ L}) ∧
      (∀ b ∈ B, Set.Subsingleton {p : ℝ² | p ∈ V ∧ p ∈ L ∧
        ∃ a ∈ B, a ≠ b ∧ p ∈ line[ℝ, b, a]}) := by
    intro L hL
    refine ⟨(hA4 L (hSA hL)).1, hCone L hL, ?_, hClean L (hSG hL)⟩
    intro i p hp q hq he
    by_contra hpq
    have hh := hslope L (hSA hL) p hp.1 q hq.1 hp.2 hq.2 hpq
    fin_cases i
    · exact hh.1 he
    · exact hh.2 he
  have hActive (p : ℝ²) (hp : p ∈ C 0) : ∃ L ∈ T, p ∈ L := by
    have hpos : (0 : ℝ) < (S.filter (fun L => p ∈ L)).card :=
      (mul_pos hδ hn).trans_le (hCdeg 0 p hp)
    have hpos' : 0 < (S.filter (fun L => p ∈ L)).card := by exact_mod_cast hpos
    obtain ⟨L, hL⟩ := Finset.card_pos.mp hpos'
    exact ⟨L, hST (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2⟩
  have hC0 {p : ℝ²} (hp : p ∈ C 0) : p ∈ V0 :=
    (Finset.mem_inter.mp (show p ∈ V0 ∩ U from hp)).1
  have hord' : (δ / 2) * (V.card : ℝ) ^ 2 ≤
      (linesWithPointsFor 2 (V : Set ℝ²)).ncard :=
    (mul_le_mul_of_nonneg_right (show δ / 2 ≤ η / 2 by dsimp [δ]; linarith)
      (sq_nonneg (V.card : ℝ))).trans hord
  rcases hTag with hSingle | hDouble
  · have ht : ∀ p ∈ C 0, ¬ doubleHit p := by
      intro p hp
      obtain ⟨L, hL, hpL⟩ := hActive p hp
      exact hSingle L hL p (hC0 hp) hpL
    exact hN₁ V B ((le_max_left _ _).trans hN12) hVB hnc hLower hUpper hord'
      hcap hgen C hCsub hCdisj hCsize ht S hS hSdata hCdeg
  · have ht : ∀ p ∈ C 0, doubleHit p := by
      intro p hp
      obtain ⟨L, hL, hpL⟩ := hActive p hp
      exact hDouble L hL p (hC0 hp) hpL
    exact hN₂ V B ((le_max_right _ _).trans hN12) hVB hnc hLower hUpper hord'
      hcap hgen C hCsub hCdisj hCsize ht S hS hSdata hCdeg

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1_H2_R1
