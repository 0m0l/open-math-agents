import OMAStatements.S_kagey_130_highly_composite_polyominoes

/-!
# Disproof of `kagey-130-highly-composite-polyominoes`

The answer is **no**. For `n = 10`, the two rectangles up to congruence are `1 × 10`
(which has 4 tiling shapes) and `2 × 5` (which has at most 6 tiling shapes: the monomino,
the domino, the I-, L-, and P-pentominoes, and `2 × 5` itself).

However, the 10-omino
```
##.
###
###
.##
```
has at least 7 distinct tiling shapes:
- the monomino,
- the domino,
- four distinct pentominoes (P, U, N, and W), each tiling the 10-omino together with
  its 180-degree rotation `(x, y) ↦ (2 - x, 3 - y)`, and
- the 10-omino itself.
-/

namespace Kagey130Disproof

open OMA.S_kagey_130_highly_composite_polyominoes

/-! ### Grid graph and isometries -/

private lemma int_covBy_iff (a b : ℤ) : a ⋖ b ↔ b = a + 1 := by
  constructor
  · intro h
    have hlt : a < b := h.lt
    by_contra hne
    exact h.2 (by omega : a < a + 1) (by omega : a + 1 < b)
  · rintro rfl
    exact ⟨by omega, fun c h1 h2 => by omega⟩

private lemma gridGraph_adj_iff (p q : ℤ × ℤ) :
    gridGraph.Adj p q ↔ (|p.1 - q.1| = 1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ |p.2 - q.2| = 1) := by
  change (SimpleGraph.boxProd (SimpleGraph.hasse ℤ) (SimpleGraph.hasse ℤ)).Adj p q ↔ _
  simp only [SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj, int_covBy_iff]
  constructor
  · rintro (⟨h, he⟩ | ⟨h, he⟩)
    · left; refine ⟨?_, he⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
      rcases h with h | h <;> omega
    · right; refine ⟨he, ?_⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
      rcases h with h | h <;> omega
  · rintro (⟨h, he⟩ | ⟨he, h⟩)
    · left; refine ⟨?_, he⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h
      omega
    · right; refine ⟨?_, he⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h
      omega

private lemma units_int_eq (ε : ℤˣ) : (ε : ℤ) = 1 ∨ (ε : ℤ) = -1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

private lemma units_int_mul_self (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases units_int_eq ε with h | h <;> simp [h]

private lemma units_int_abs_mul (ε : ℤˣ) (x : ℤ) : |(ε : ℤ) * x| = |x| := by
  rcases units_int_eq ε with h | h <;> simp [h]

private lemma gridIsometry_injective (swap : Bool) (ε δ : ℤˣ) (t : ℤ × ℤ) :
    Function.Injective (gridIsometry swap ε δ t) := by
  intro p q hpq
  cases swap <;> simp only [gridIsometry, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hpq
  · rcases hpq with ⟨h1, h2⟩
    have hx : p.1 = q.1 := by
      rcases units_int_eq ε with hε | hε <;> simp [hε] at h1 <;> omega
    have hy : p.2 = q.2 := by
      rcases units_int_eq δ with hδ | hδ <;> simp [hδ] at h2 <;> omega
    exact Prod.ext hx hy
  · rcases hpq with ⟨h1, h2⟩
    have hy : p.2 = q.2 := by
      rcases units_int_eq ε with hε | hε <;> simp [hε] at h1 <;> omega
    have hx : p.1 = q.1 := by
      rcases units_int_eq δ with hδ | hδ <;> simp [hδ] at h2 <;> omega
    exact Prod.ext hx hy

private lemma gridIsometry_adj (swap : Bool) (ε δ : ℤˣ) (t p q : ℤ × ℤ) :
    gridGraph.Adj (gridIsometry swap ε δ t p) (gridIsometry swap ε δ t q) ↔
      gridGraph.Adj p q := by
  rw [gridGraph_adj_iff, gridGraph_adj_iff]
  have hε := units_int_eq ε
  have hδ := units_int_eq δ
  cases swap <;> simp only [gridIsometry, Bool.false_eq_true, ↓reduceIte]
  · have h1 : (ε : ℤ) * p.1 + t.1 - ((ε : ℤ) * q.1 + t.1) = (ε : ℤ) * (p.1 - q.1) := by ring
    have h2 : (δ : ℤ) * p.2 + t.2 - ((δ : ℤ) * q.2 + t.2) = (δ : ℤ) * (p.2 - q.2) := by ring
    rw [h1, h2, units_int_abs_mul, units_int_abs_mul]
    constructor <;> rintro (⟨a, b⟩ | ⟨a, b⟩)
    · left; refine ⟨a, ?_⟩; rcases hδ with h | h <;> simp [h] at b <;> omega
    · right; refine ⟨?_, b⟩; rcases hε with h | h <;> simp [h] at a <;> omega
    · left; exact ⟨a, by simp [b]⟩
    · right; exact ⟨by simp [a], b⟩
  · have h1 : (ε : ℤ) * p.2 + t.1 - ((ε : ℤ) * q.2 + t.1) = (ε : ℤ) * (p.2 - q.2) := by ring
    have h2 : (δ : ℤ) * p.1 + t.2 - ((δ : ℤ) * q.1 + t.2) = (δ : ℤ) * (p.1 - q.1) := by ring
    rw [h1, h2, units_int_abs_mul, units_int_abs_mul]
    constructor <;> rintro (⟨a, b⟩ | ⟨a, b⟩)
    · right; refine ⟨?_, a⟩; rcases hδ with h | h <;> simp [h] at b <;> omega
    · left; refine ⟨b, ?_⟩; rcases hε with h | h <;> simp [h] at a <;> omega
    · right; exact ⟨by simp [b], a⟩
    · left; exact ⟨b, by simp [a]⟩

private lemma gridIsometry_id (p : ℤ × ℤ) : gridIsometry false 1 1 (0, 0) p = p := by
  simp [gridIsometry]

private lemma gridIsometry_left_inv (swap : Bool) (ε δ : ℤˣ) (t : ℤ × ℤ) :
    ∃ (swap' : Bool) (ε' δ' : ℤˣ) (t' : ℤ × ℤ),
      ∀ p, gridIsometry swap' ε' δ' t' (gridIsometry swap ε δ t p) = p := by
  cases swap
  · refine ⟨false, ε, δ, (-(ε : ℤ) * t.1, -(δ : ℤ) * t.2), fun p => ?_⟩
    rcases units_int_eq ε with hε | hε <;> rcases units_int_eq δ with hδ | hδ <;>
      ext <;> simp [gridIsometry, hε, hδ]
  · refine ⟨true, δ, ε, (-(δ : ℤ) * t.2, -(ε : ℤ) * t.1), fun p => ?_⟩
    rcases units_int_eq ε with hε | hε <;> rcases units_int_eq δ with hδ | hδ <;>
      ext <;> simp [gridIsometry, hε, hδ]

private lemma gridIsometry_comp (sw1 sw2 : Bool) (ε1 δ1 ε2 δ2 : ℤˣ) (t1 t2 : ℤ × ℤ) :
    ∃ (sw : Bool) (ε δ : ℤˣ) (t : ℤ × ℤ),
      ∀ p, gridIsometry sw2 ε2 δ2 t2 (gridIsometry sw1 ε1 δ1 t1 p) =
        gridIsometry sw ε δ t p := by
  cases sw1 <;> cases sw2
  · refine ⟨false, ε2 * ε1, δ2 * δ1,
      ((ε2 : ℤ) * t1.1 + t2.1, (δ2 : ℤ) * t1.2 + t2.2), fun p => ?_⟩
    ext <;> simp [gridIsometry, Units.val_mul] <;> ring
  · refine ⟨true, ε2 * δ1, δ2 * ε1,
      ((ε2 : ℤ) * t1.2 + t2.1, (δ2 : ℤ) * t1.1 + t2.2), fun p => ?_⟩
    ext <;> simp [gridIsometry, Units.val_mul] <;> ring
  · refine ⟨true, ε2 * ε1, δ2 * δ1,
      ((ε2 : ℤ) * t1.1 + t2.1, (δ2 : ℤ) * t1.2 + t2.2), fun p => ?_⟩
    ext <;> simp [gridIsometry, Units.val_mul] <;> ring
  · refine ⟨false, ε2 * δ1, δ2 * ε1,
      ((ε2 : ℤ) * t1.2 + t2.1, (δ2 : ℤ) * t1.1 + t2.2), fun p => ?_⟩
    ext <;> simp [gridIsometry, Units.val_mul] <;> ring

private lemma congruent_refl (Q : Finset (ℤ × ℤ)) : Congruent Q Q :=
  ⟨false, 1, 1, (0, 0), by
    ext p; simp [gridIsometry_id]⟩

private lemma congruent_symm {Q R : Finset (ℤ × ℤ)} (h : Congruent Q R) : Congruent R Q := by
  rcases h with ⟨sw, ε, δ, t, rfl⟩
  rcases gridIsometry_left_inv sw ε δ t with ⟨sw', ε', δ', t', hinv⟩
  refine ⟨sw', ε', δ', t', ?_⟩
  simp [Finset.image_image, Function.comp_def, hinv]

private lemma congruent_trans {Q R S : Finset (ℤ × ℤ)}
    (h1 : Congruent Q R) (h2 : Congruent R S) : Congruent Q S := by
  rcases h1 with ⟨sw1, ε1, δ1, t1, rfl⟩
  rcases h2 with ⟨sw2, ε2, δ2, t2, rfl⟩
  rcases gridIsometry_comp sw1 sw2 ε1 δ1 ε2 δ2 t1 t2 with ⟨sw, ε, δ, t, hcomp⟩
  refine ⟨sw, ε, δ, t, ?_⟩
  simp [Finset.image_image, Function.comp_def, hcomp]

private lemma freeShape_eq_iff (Q R : Finset (ℤ × ℤ)) :
    freeShape Q = freeShape R ↔ Congruent Q R := by
  constructor
  · intro h
    have hR : R ∈ freeShape R := congruent_refl R
    rw [← h] at hR
    exact hR
  · intro h
    ext S
    exact ⟨fun hQS => congruent_trans (congruent_symm h) hQS,
      fun hRS => congruent_trans h hRS⟩

private lemma congruent_card {Q R : Finset (ℤ × ℤ)} (h : Congruent Q R) : Q.card = R.card := by
  rcases h with ⟨sw, ε, δ, t, rfl⟩
  exact (Finset.card_image_of_injective _ (gridIsometry_injective sw ε δ t)).symm

private lemma isPolyomino_image (sw : Bool) (ε δ : ℤˣ) (t : ℤ × ℤ) {Q : Finset (ℤ × ℤ)}
    (hQ : IsPolyomino Q) : IsPolyomino (Q.image (gridIsometry sw ε δ t)) := by
  let f := gridIsometry sw ε δ t
  let g : (gridGraph.induce (Q : Set (ℤ × ℤ))) →g
      (gridGraph.induce ((Q.image f : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) :=
    { toFun := fun x => ⟨f x.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_coe.mp x.2))⟩
      map_rel' := fun hadj => (gridIsometry_adj sw ε δ t _ _).mpr hadj }
  have hne : Nonempty ↑((Q.image f : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rcases hQ.nonempty with ⟨x⟩
    exact ⟨g x⟩
  refine ⟨fun u v => ?_⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp u.2) with ⟨a, ha, hau⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp v.2) with ⟨b, hb, hbv⟩
  have hreach := hQ.preconnected ⟨a, Finset.mem_coe.mpr ha⟩ ⟨b, Finset.mem_coe.mpr hb⟩
  have hmap : (gridGraph.induce ((Q.image f : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Reachable
      (g ⟨a, Finset.mem_coe.mpr ha⟩) (g ⟨b, Finset.mem_coe.mpr hb⟩) := hreach.map g
  convert hmap using 1
  · exact Subtype.ext hau.symm
  · exact Subtype.ext hbv.symm

private lemma congruent_isPolyomino {Q R : Finset (ℤ × ℤ)} (h : Congruent Q R)
    (hQ : IsPolyomino Q) : IsPolyomino R := by
  rcases h with ⟨sw, ε, δ, t, rfl⟩
  exact isPolyomino_image sw ε δ t hQ

private lemma tiledBy_image {P Q : Finset (ℤ × ℤ)} (sw : Bool) (ε δ : ℤˣ) (t : ℤ × ℤ)
    (ht : TiledBy P Q) : TiledBy (P.image (gridIsometry sw ε δ t)) Q := by
  rcases ht with ⟨T, hT⟩
  let f := gridIsometry sw ε δ t
  have hf : Function.Injective f := gridIsometry_injective sw ε δ t
  let parts' : Finset (Finset (ℤ × ℤ)) := T.parts.image (fun R => R.image f)
  refine ⟨⟨parts', ?_, ?_, ?_⟩, ?_⟩
  · refine Finset.supIndep_iff_pairwiseDisjoint.mpr ?_
    intro R1 hR1 R2 hR2 hne
    rcases Finset.mem_image.mp hR1 with ⟨S1, hS1, rfl⟩
    rcases Finset.mem_image.mp hR2 with ⟨S2, hS2, rfl⟩
    have hSne : S1 ≠ S2 := fun h => hne (by rw [h])
    have hd : Disjoint S1 S2 := T.supIndep.pairwiseDisjoint hS1 hS2 hSne
    exact Finset.disjoint_iff_ne.mpr (by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      have hab : a = b := hf hxy
      exact Finset.disjoint_left.mp hd ha (hab ▸ hb))
  · ext x
    simp only [parts', Finset.mem_sup, id_eq]
    constructor
    · rintro ⟨_, hS, hx⟩
      rcases Finset.mem_image.mp hS with ⟨R, hR, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyP : y ∈ P := by
        rw [← T.sup_parts]
        exact Finset.mem_sup.mpr ⟨R, hR, hy⟩
      exact Finset.mem_image_of_mem f hyP
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, hyP, rfl⟩
      rw [← T.sup_parts] at hyP
      rcases Finset.mem_sup.mp hyP with ⟨R, hR, hyR⟩
      exact ⟨R.image f, Finset.mem_image_of_mem _ hR, Finset.mem_image_of_mem f hyR⟩
  · intro hbot
    rcases Finset.mem_image.mp hbot with ⟨S, hS, hSe⟩
    have hbotS : S = ⊥ := by
      rw [Finset.bot_eq_empty] at hSe ⊢
      exact Finset.image_eq_empty.mp hSe
    exact T.bot_notMem (hbotS ▸ hS)
  · intro R hR
    rcases Finset.mem_image.mp hR with ⟨S, hS, rfl⟩
    exact congruent_trans (hT S hS) ⟨sw, ε, δ, t, rfl⟩

private lemma tiledBy_of_congruent_left {P P' Q : Finset (ℤ × ℤ)}
    (h : Congruent P P') (ht : TiledBy P Q) : TiledBy P' Q := by
  rcases h with ⟨sw, ε, δ, t, rfl⟩
  exact tiledBy_image sw ε δ t ht

private lemma tiledBy_of_congruent_right {P Q Q' : Finset (ℤ × ℤ)}
    (h : Congruent Q Q') (ht : TiledBy P Q) : TiledBy P Q' := by
  rcases ht with ⟨T, hT⟩
  exact ⟨T, fun R hR => congruent_trans (congruent_symm h) (hT R hR)⟩

private lemma numTilingShapes_eq_of_congruent {P P' : Finset (ℤ × ℤ)}
    (h : Congruent P P') : numTilingShapes P = numTilingShapes P' := by
  unfold numTilingShapes
  congr 1
  ext S
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, ⟨hQ, hT⟩, rfl⟩
    exact ⟨Q, ⟨hQ, tiledBy_of_congruent_left h hT⟩, rfl⟩
  · rintro ⟨Q, ⟨hQ, hT⟩, rfl⟩
    exact ⟨Q, ⟨hQ, tiledBy_of_congruent_left (congruent_symm h) hT⟩, rfl⟩

private lemma congruent_rect_swap (a b : ℕ) : Congruent (rect a b) (rect b a) := by
  refine ⟨true, 1, 1, (0, 0), ?_⟩
  ext ⟨x, y⟩
  simp only [rect, Finset.mem_product, Finset.mem_Ico, Finset.mem_image, gridIsometry,
    ↓reduceIte, Units.val_one, one_mul, add_zero, Prod.mk.injEq]
  constructor
  · intro h; exact ⟨(y, x), ⟨h.2, h.1⟩, rfl, rfl⟩
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl, rfl⟩; exact ⟨hv, hu⟩

private lemma finpartition_card_eq_sum {P : Finset (ℤ × ℤ)} (T : Finpartition P) :
    P.card = ∑ R ∈ T.parts, R.card := by
  have hsup : P = T.parts.biUnion id := by
    ext x
    have hx := Finset.ext_iff.mp T.sup_parts x
    simpa [Finset.mem_sup, Finset.mem_biUnion] using hx.symm
  calc P.card = (T.parts.biUnion id).card := congrArg Finset.card hsup
    _ = ∑ R ∈ T.parts, R.card := Finset.card_biUnion T.supIndep.pairwiseDisjoint

private lemma tiledBy_card_dvd {P Q : Finset (ℤ × ℤ)} (ht : TiledBy P Q) :
    Q.card ∣ P.card := by
  rcases ht with ⟨T, hT⟩
  rw [finpartition_card_eq_sum T]
  have heq : ∑ R ∈ T.parts, R.card = ∑ _R ∈ T.parts, Q.card :=
    Finset.sum_congr rfl fun R hR => (congruent_card (hT R hR)).symm
  rw [heq, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left _ _

private lemma tiledBy_self_congruent {P Q : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (hcard : Q.card = P.card) (ht : TiledBy P Q) : Congruent P Q := by
  rcases ht with ⟨T, hT⟩
  have hsum : P.card = T.parts.card * Q.card := by
    have h1 := finpartition_card_eq_sum T
    have h2 : ∑ R ∈ T.parts, R.card = ∑ _R ∈ T.parts, Q.card :=
      Finset.sum_congr rfl fun R hR => (congruent_card (hT R hR)).symm
    rw [h1, h2, Finset.sum_const, smul_eq_mul]
  have hpos : 0 < P.card := Finset.card_pos.mpr hP
  have hparts_card : T.parts.card = 1 := by
    rw [hcard] at hsum
    nlinarith
  rcases Finset.card_eq_one.mp hparts_card with ⟨R, hR⟩
  have hRP : R = P := by
    have hsup := T.sup_parts
    rw [hR, Finset.sup_singleton] at hsup
    exact hsup
  have hmem : P ∈ T.parts := by rw [hR, hRP]; simp
  exact congruent_symm (hT P hmem)

private lemma tiling_set_finite {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) :
    (freeShape '' {Q | IsPolyomino Q ∧ TiledBy P Q}).Finite := by
  refine (P.powerset.finite_toSet.image freeShape).subset ?_
  rintro _ ⟨Q, ⟨_, T, hT⟩, rfl⟩
  have hparts_ne : T.parts.Nonempty := by
    rcases hP with ⟨p, hp⟩
    rw [← T.sup_parts] at hp
    rcases Finset.mem_sup.mp hp with ⟨R, hR, _⟩
    exact ⟨R, hR⟩
  rcases hparts_ne with ⟨R, hR⟩
  have hRsub : R ⊆ P := T.le hR
  refine ⟨R, Finset.mem_coe.mpr (Finset.mem_powerset.mpr hRsub), ?_⟩
  exact (freeShape_eq_iff Q R).mpr (hT R hR) |>.symm

/-! ### Walk / row-interval connectivity lemmas -/

private lemma walk_row_interval {S : Finset (ℤ × ℤ)} {y : ℤ} :
    ∀ {u v : ↑(S : Set (ℤ × ℤ))},
      (gridGraph.induce (S : Set (ℤ × ℤ))).Walk u v →
      u.1.2 ≤ y → y ≤ v.1.2 → ∃ r ∈ S, r.2 = y
  | u, _, .nil, h1, h2 => ⟨u.1, Finset.mem_coe.mp u.2, by omega⟩
  | u, v, @SimpleGraph.Walk.cons _ _ _ w _ hadj rest, h1, h2 => by
    have hstep : |u.1.2 - w.1.2| ≤ 1 := by
      have ha := (gridGraph_adj_iff u.1 w.1).mp hadj
      rcases ha with ⟨_, he⟩ | ⟨_, ha⟩
      · simp [he]
      · omega
    by_cases hwy : y ≤ w.1.2
    · have hu_or : u.1.2 = y ∨ w.1.2 = y := by
        rw [abs_le] at hstep
        omega
      rcases hu_or with hu | hw
      · exact ⟨u.1, Finset.mem_coe.mp u.2, hu⟩
      · exact ⟨w.1, Finset.mem_coe.mp w.2, hw⟩
    · exact walk_row_interval rest (by omega) h2

private lemma row_interval_of_connected {S : Finset (ℤ × ℤ)} (hS : IsPolyomino S)
    {p q : ℤ × ℤ} (hp : p ∈ S) (hq : q ∈ S) {y : ℤ} (h1 : p.2 ≤ y) (h2 : y ≤ q.2) :
    ∃ r ∈ S, r.2 = y := by
  rcases hS.preconnected ⟨p, Finset.mem_coe.mpr hp⟩ ⟨q, Finset.mem_coe.mpr hq⟩ with ⟨w⟩
  exact walk_row_interval w h1 h2

private lemma isPolyomino_of_reach {S : Finset (ℤ × ℤ)} (r : ℤ × ℤ) (hr : r ∈ S)
    (h : ∀ p ∈ S, ∀ (hp : p ∈ S),
      (gridGraph.induce (S : Set (ℤ × ℤ))).Reachable ⟨r, Finset.mem_coe.mpr hr⟩ ⟨p, Finset.mem_coe.mpr hp⟩) :
    IsPolyomino S := by
  have : Nonempty ↑(S : Set (ℤ × ℤ)) := ⟨⟨r, Finset.mem_coe.mpr hr⟩⟩
  refine ⟨fun u v => ?_⟩
  have hu := h u.1 (Finset.mem_coe.mp u.2) (Finset.mem_coe.mp u.2)
  have hv := h v.1 (Finset.mem_coe.mp v.2) (Finset.mem_coe.mp v.2)
  exact hu.symm.trans hv

private lemma step_reach {S : Finset (ℤ × ℤ)} {a b : ℤ × ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (h : (|a.1 - b.1| = 1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ |a.2 - b.2| = 1)) :
    (gridGraph.induce (S : Set (ℤ × ℤ))).Reachable
      ⟨a, Finset.mem_coe.mpr ha⟩ ⟨b, Finset.mem_coe.mpr hb⟩ :=
  SimpleGraph.Adj.reachable ((gridGraph_adj_iff a b).mpr h)

private lemma reach_chain {S : Finset (ℤ × ℤ)} {a b c : ℤ × ℤ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h1 : (gridGraph.induce (S : Set (ℤ × ℤ))).Reachable
      ⟨a, Finset.mem_coe.mpr ha⟩ ⟨b, Finset.mem_coe.mpr hb⟩)
    (h2 : (|b.1 - c.1| = 1 ∧ b.2 = c.2) ∨ (b.1 = c.1 ∧ |b.2 - c.2| = 1)) :
    (gridGraph.induce (S : Set (ℤ × ℤ))).Reachable
      ⟨a, Finset.mem_coe.mpr ha⟩ ⟨c, Finset.mem_coe.mpr hc⟩ :=
  h1.trans (step_reach hb hc h2)

/-! ### The 10-omino counterexample and its 7 tiling shapes -/

private def P : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2), (2, 2), (1, 3), (2, 3)}

private def Q1 : Finset (ℤ × ℤ) := {(0, 0)}
private def Q2 : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
private def QP : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (1, 1), (0, 2)}
private def QU : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (0, 2), (1, 2)}
private def QN : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, 2), (1, 3)}
private def QW : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)}

private lemma P_card : P.card = 10 := by decide

private lemma P_poly : IsPolyomino P := by
  have h11 : ((1, 1) : ℤ × ℤ) ∈ P := by decide
  have h01 : ((0, 1) : ℤ × ℤ) ∈ P := by decide
  have h21 : ((2, 1) : ℤ × ℤ) ∈ P := by decide
  have h10 : ((1, 0) : ℤ × ℤ) ∈ P := by decide
  have h12 : ((1, 2) : ℤ × ℤ) ∈ P := by decide
  have r01 := step_reach h11 h01 (by decide)
  have r21 := step_reach h11 h21 (by decide)
  have r10 := step_reach h11 h10 (by decide)
  have r12 := step_reach h11 h12 (by decide)
  refine isPolyomino_of_reach (1, 1) h11 fun p hp hp' => ?_
  have : p ∈ ({(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2), (2, 2), (1, 3), (2, 3)} : Finset (ℤ × ℤ)) := hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reach_chain h11 h10 hp' r10 (by decide)
  · exact r10
  · exact r01
  · exact SimpleGraph.Reachable.refl _
  · exact r21
  · exact reach_chain h11 h01 hp' r01 (by decide)
  · exact r12
  · exact reach_chain h11 h12 hp' r12 (by decide)
  · exact reach_chain h11 h12 hp' r12 (by decide)
  · exact reach_chain h11 h12 (by decide : ((2, 2) : ℤ × ℤ) ∈ P) r12 (by decide) |>.trans
      (step_reach (by decide) hp' (by decide))

private lemma Q1_poly : IsPolyomino Q1 := by
  refine isPolyomino_of_reach (0, 0) (by decide) fun p hp hp' => ?_
  have : p = (0, 0) := by simpa [Q1] using hp
  subst this; exact SimpleGraph.Reachable.refl _

private lemma Q2_poly : IsPolyomino Q2 := by
  have h00 : ((0, 0) : ℤ × ℤ) ∈ Q2 := by decide
  refine isPolyomino_of_reach (0, 0) h00 fun p hp hp' => ?_
  simp only [Q2, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact step_reach h00 hp' (by decide)

private lemma QP_poly : IsPolyomino QP := by
  have h01 : ((0, 1) : ℤ × ℤ) ∈ QP := by decide
  have h00 : ((0, 0) : ℤ × ℤ) ∈ QP := by decide
  have r00 := step_reach h01 h00 (by decide)
  refine isPolyomino_of_reach (0, 1) h01 fun p hp hp' => ?_
  simp only [QP, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact r00
  · exact reach_chain h01 h00 hp' r00 (by decide)
  · exact SimpleGraph.Reachable.refl _
  · exact step_reach h01 hp' (by decide)
  · exact step_reach h01 hp' (by decide)

private lemma QU_poly : IsPolyomino QU := by
  have h01 : ((0, 1) : ℤ × ℤ) ∈ QU := by decide
  have h00 : ((0, 0) : ℤ × ℤ) ∈ QU := by decide
  have h02 : ((0, 2) : ℤ × ℤ) ∈ QU := by decide
  have r00 := step_reach h01 h00 (by decide)
  have r02 := step_reach h01 h02 (by decide)
  refine isPolyomino_of_reach (0, 1) h01 fun p hp hp' => ?_
  simp only [QU, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact r00
  · exact reach_chain h01 h00 hp' r00 (by decide)
  · exact SimpleGraph.Reachable.refl _
  · exact r02
  · exact reach_chain h01 h02 hp' r02 (by decide)

private lemma QN_poly : IsPolyomino QN := by
  have h02 : ((0, 2) : ℤ × ℤ) ∈ QN := by decide
  have h01 : ((0, 1) : ℤ × ℤ) ∈ QN := by decide
  have h12 : ((1, 2) : ℤ × ℤ) ∈ QN := by decide
  have r01 := step_reach h02 h01 (by decide)
  have r12 := step_reach h02 h12 (by decide)
  refine isPolyomino_of_reach (0, 2) h02 fun p hp hp' => ?_
  simp only [QN, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact reach_chain h02 h01 hp' r01 (by decide)
  · exact r01
  · exact SimpleGraph.Reachable.refl _
  · exact r12
  · exact reach_chain h02 h12 hp' r12 (by decide)

private lemma QW_poly : IsPolyomino QW := by
  have h11 : ((1, 1) : ℤ × ℤ) ∈ QW := by decide
  have h10 : ((1, 0) : ℤ × ℤ) ∈ QW := by decide
  have h21 : ((2, 1) : ℤ × ℤ) ∈ QW := by decide
  have r10 := step_reach h11 h10 (by decide)
  have r21 := step_reach h11 h21 (by decide)
  refine isPolyomino_of_reach (1, 1) h11 fun p hp hp' => ?_
  simp only [QW, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact reach_chain h11 h10 hp' r10 (by decide)
  · exact r10
  · exact SimpleGraph.Reachable.refl _
  · exact r21
  · exact reach_chain h11 h21 hp' r21 (by decide)

private lemma tiledBy_P_Q1 : TiledBy P Q1 := by
  let parts : Finset (Finset (ℤ × ℤ)) := P.image (fun p => {p})
  refine ⟨⟨parts, ?_, ?_, ?_⟩, ?_⟩
  · refine Finset.supIndep_iff_pairwiseDisjoint.mpr ?_
    intro R1 hR1 R2 hR2 hne
    rcases Finset.mem_image.mp hR1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hR2 with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h => hne (by rw [h])
    exact Finset.disjoint_singleton.mpr hab
  · ext x
    simp [parts]
  · intro hbot
    rcases Finset.mem_image.mp hbot with ⟨a, _, ha⟩
    have : ({a} : Finset (ℤ × ℤ)) = ∅ := by simp at ha
    exact Finset.singleton_ne_empty a this
  · intro R hR
    rcases Finset.mem_image.mp hR with ⟨a, _, rfl⟩
    exact ⟨false, 1, 1, a, by simp [Q1, gridIsometry]⟩

private lemma tiledBy_P_Q2 : TiledBy P Q2 := by
  let d1 : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
  let d2 : Finset (ℤ × ℤ) := {(0, 1), (0, 2)}
  let d3 : Finset (ℤ × ℤ) := {(1, 1), (2, 1)}
  let d4 : Finset (ℤ × ℤ) := {(1, 2), (2, 2)}
  let d5 : Finset (ℤ × ℤ) := {(1, 3), (2, 3)}
  let parts : Finset (Finset (ℤ × ℤ)) := {d1, d2, d3, d4, d5}
  refine ⟨⟨parts, ?_, by decide, by decide⟩, ?_⟩
  · refine Finset.supIndep_iff_pairwiseDisjoint.mpr ?_
    intro R1 hR1 R2 hR2 hne
    change R1 ∈ ({d1, d2, d3, d4, d5} : Finset _) at hR1
    change R2 ∈ ({d1, d2, d3, d4, d5} : Finset _) at hR2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR1 hR2
    rcases hR1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases hR2 with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide
  · intro R hR
    simp only [parts, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl
    · exact ⟨false, 1, 1, (0, 0), by decide⟩
    · exact ⟨true, 1, 1, (0, 1), by decide⟩
    · exact ⟨false, 1, 1, (1, 1), by decide⟩
    · exact ⟨false, 1, 1, (1, 2), by decide⟩
    · exact ⟨false, 1, 1, (1, 3), by decide⟩

private lemma tiledBy_of_rot180 (Q : Finset (ℤ × ℤ))
    (hne : Q.Nonempty)
    (hdisj : Disjoint Q (Q.image (gridIsometry false (-1) (-1) (2, 3))))
    (hunion : Q ∪ Q.image (gridIsometry false (-1) (-1) (2, 3)) = P) :
    TiledBy P Q := by
  set B := Q.image (gridIsometry false (-1) (-1) (2, 3))
  have hBne : B.Nonempty := hne.image _
  let parts : Finset (Finset (ℤ × ℤ)) := {Q, B}
  refine ⟨⟨parts, ?_, ?_, ?_⟩, ?_⟩
  · refine Finset.supIndep_iff_pairwiseDisjoint.mpr ?_
    intro R1 hR1 R2 hR2 hRne
    change R1 ∈ ({Q, B} : Finset _) at hR1
    change R2 ∈ ({Q, B} : Finset _) at hR2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR1 hR2
    rcases hR1 with rfl | rfl <;> rcases hR2 with rfl | rfl
    · exact absurd rfl hRne
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hRne
  · simp [parts, hunion]
  · intro hbot
    simp only [parts, Finset.mem_insert, Finset.mem_singleton] at hbot
    rcases hbot with h | h
    · exact hne.ne_empty (by simpa [Finset.bot_eq_empty] using h.symm)
    · exact hBne.ne_empty (by simpa [Finset.bot_eq_empty] using h.symm)
  · intro R hR
    simp only [parts, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl
    · exact congruent_refl R
    · exact ⟨false, -1, -1, (2, 3), rfl⟩

private lemma tiledBy_P_QP : TiledBy P QP := tiledBy_of_rot180 QP (by decide) (by decide) (by decide)
private lemma tiledBy_P_QU : TiledBy P QU := tiledBy_of_rot180 QU (by decide) (by decide) (by decide)
private lemma tiledBy_P_QN : TiledBy P QN := tiledBy_of_rot180 QN (by decide) (by decide) (by decide)
private lemma tiledBy_P_QW : TiledBy P QW := tiledBy_of_rot180 QW (by decide) (by decide) (by decide)

private lemma tiledBy_P_P : TiledBy P P := by
  refine ⟨Finpartition.indiscrete (by decide : P ≠ ⊥), ?_⟩
  intro R hR
  have : R = P := by simpa [Finpartition.indiscrete] using hR
  subst this
  exact congruent_refl P

/-! ### Isometry invariants separating QP, QU, QN, QW -/

private def hasBigDiag (Q : Finset (ℤ × ℤ)) : Prop :=
  ∃ p ∈ Q, ∃ q ∈ Q, 2 ≤ |p.1 - q.1| ∧ 2 ≤ |p.2 - q.2|

private def hasDist3 (Q : Finset (ℤ × ℤ)) : Prop :=
  ∃ p ∈ Q, ∃ q ∈ Q, 3 ≤ |p.1 - q.1| ∨ 3 ≤ |p.2 - q.2|

private def hasDeg3 (Q : Finset (ℤ × ℤ)) : Prop :=
  ∃ p ∈ Q, ∃ q1 ∈ Q, ∃ q2 ∈ Q, ∃ q3 ∈ Q,
    q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧
    gridGraph.Adj p q1 ∧ gridGraph.Adj p q2 ∧ gridGraph.Adj p q3

private lemma gridIsometry_diff_abs (sw : Bool) (ε δ : ℤˣ) (t p q : ℤ × ℤ) :
    if sw then
      |(gridIsometry sw ε δ t p).1 - (gridIsometry sw ε δ t q).1| = |p.2 - q.2| ∧
      |(gridIsometry sw ε δ t p).2 - (gridIsometry sw ε δ t q).2| = |p.1 - q.1|
    else
      |(gridIsometry sw ε δ t p).1 - (gridIsometry sw ε δ t q).1| = |p.1 - q.1| ∧
      |(gridIsometry sw ε δ t p).2 - (gridIsometry sw ε δ t q).2| = |p.2 - q.2| := by
  cases sw <;> simp only [gridIsometry, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨?_, ?_⟩
    · have : (ε : ℤ) * p.1 + t.1 - ((ε : ℤ) * q.1 + t.1) = (ε : ℤ) * (p.1 - q.1) := by ring
      rw [this, units_int_abs_mul]
    · have : (δ : ℤ) * p.2 + t.2 - ((δ : ℤ) * q.2 + t.2) = (δ : ℤ) * (p.2 - q.2) := by ring
      rw [this, units_int_abs_mul]
  · refine ⟨?_, ?_⟩
    · have : (ε : ℤ) * p.2 + t.1 - ((ε : ℤ) * q.2 + t.1) = (ε : ℤ) * (p.2 - q.2) := by ring
      rw [this, units_int_abs_mul]
    · have : (δ : ℤ) * p.1 + t.2 - ((δ : ℤ) * q.1 + t.2) = (δ : ℤ) * (p.1 - q.1) := by ring
      rw [this, units_int_abs_mul]

private lemma hasBigDiag_of_congruent {Q R : Finset (ℤ × ℤ)} (h : Congruent Q R) :
    hasBigDiag Q → hasBigDiag R := by
  rcases h with ⟨sw, ε, δ, t, rfl⟩
  rintro ⟨p, hp, q, hq, h1, h2⟩
  refine ⟨gridIsometry sw ε δ t p, Finset.mem_image_of_mem _ hp,
          gridIsometry sw ε δ t q, Finset.mem_image_of_mem _ hq, ?_⟩
  have hd := gridIsometry_diff_abs sw ε δ t p q
  cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd
  · rw [hd.1, hd.2]; exact ⟨h1, h2⟩
  · rw [hd.1, hd.2]; exact ⟨h2, h1⟩

private lemma hasDist3_of_congruent {Q R : Finset (ℤ × ℤ)} (h : Congruent Q R) :
    hasDist3 Q → hasDist3 R := by
  rcases h with ⟨sw, ε, δ, t, rfl⟩
  rintro ⟨p, hp, q, hq, h12⟩
  refine ⟨gridIsometry sw ε δ t p, Finset.mem_image_of_mem _ hp,
          gridIsometry sw ε δ t q, Finset.mem_image_of_mem _ hq, ?_⟩
  have hd := gridIsometry_diff_abs sw ε δ t p q
  cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd
  · rw [hd.1, hd.2]; exact h12
  · rw [hd.1, hd.2]; exact h12.symm

private lemma hasDeg3_of_congruent {Q R : Finset (ℤ × ℤ)} (h : Congruent Q R) :
    hasDeg3 Q → hasDeg3 R := by
  rcases h with ⟨sw, ε, δ, t, rfl⟩
  have hinj := gridIsometry_injective sw ε δ t
  rintro ⟨p, hp, q1, hq1, q2, hq2, q3, hq3, h12, h13, h23, a1, a2, a3⟩
  exact ⟨_, Finset.mem_image_of_mem _ hp,
    _, Finset.mem_image_of_mem _ hq1,
    _, Finset.mem_image_of_mem _ hq2,
    _, Finset.mem_image_of_mem _ hq3,
    hinj.ne h12, hinj.ne h13, hinj.ne h23,
    (gridIsometry_adj sw ε δ t p q1).mpr a1,
    (gridIsometry_adj sw ε δ t p q2).mpr a2,
    (gridIsometry_adj sw ε δ t p q3).mpr a3⟩

private lemma not_congruent_of_card {Q R : Finset (ℤ × ℤ)} (h : Q.card ≠ R.card) :
    freeShape Q ≠ freeShape R := fun heq => h (congruent_card ((freeShape_eq_iff Q R).mp heq))

private lemma QW_hasBigDiag : hasBigDiag QW := ⟨(0, 0), by decide, (2, 2), by decide, by decide, by decide⟩
private lemma QP_not_hasBigDiag : ¬ hasBigDiag QP := by
  unfold hasBigDiag QP; decide
private lemma QU_not_hasBigDiag : ¬ hasBigDiag QU := by
  unfold hasBigDiag QU; decide
private lemma QN_not_hasBigDiag : ¬ hasBigDiag QN := by
  unfold hasBigDiag QN; decide

private lemma QN_hasDist3 : hasDist3 QN := ⟨(0, 0), by decide, (1, 3), by decide, Or.inr (by decide)⟩
private lemma QP_not_hasDist3 : ¬ hasDist3 QP := by
  unfold hasDist3 QP; decide
private lemma QU_not_hasDist3 : ¬ hasDist3 QU := by
  unfold hasDist3 QU; decide

private lemma QP_hasDeg3 : hasDeg3 QP :=
  ⟨(0, 1), by decide, (0, 0), by decide, (1, 1), by decide, (0, 2), by decide,
    by decide, by decide, by decide,
    (gridGraph_adj_iff _ _).mpr (by decide),
    (gridGraph_adj_iff _ _).mpr (by decide),
    (gridGraph_adj_iff _ _).mpr (by decide)⟩

private lemma QU_not_hasDeg3 : ¬ hasDeg3 QU := by
  simp only [hasDeg3, gridGraph_adj_iff, QU]
  decide

private lemma Q1_card : Q1.card = 1 := by decide
private lemma Q2_card : Q2.card = 2 := by decide
private lemma QP_card : QP.card = 5 := by decide
private lemma QU_card : QU.card = 5 := by decide
private lemma QN_card : QN.card = 5 := by decide
private lemma QW_card : QW.card = 5 := by decide

private lemma seven_le_numTilingShapes_P : 7 ≤ numTilingShapes P := by
  let S : Set (Set (Finset (ℤ × ℤ))) := freeShape '' {Q | IsPolyomino Q ∧ TiledBy P Q}
  have hfin : S.Finite := tiling_set_finite (by decide : P.Nonempty)
  let bases : Finset (Finset (ℤ × ℤ)) := {Q1, Q2, QP, QU, QN, QW, P}
  have hsub : freeShape '' (bases : Set (Finset (ℤ × ℤ))) ⊆ S := by
    rintro _ ⟨Q, hQ, rfl⟩
    simp only [bases, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Q1, ⟨Q1_poly, tiledBy_P_Q1⟩, rfl⟩
    · exact ⟨Q2, ⟨Q2_poly, tiledBy_P_Q2⟩, rfl⟩
    · exact ⟨QP, ⟨QP_poly, tiledBy_P_QP⟩, rfl⟩
    · exact ⟨QU, ⟨QU_poly, tiledBy_P_QU⟩, rfl⟩
    · exact ⟨QN, ⟨QN_poly, tiledBy_P_QN⟩, rfl⟩
    · exact ⟨QW, ⟨QW_poly, tiledBy_P_QW⟩, rfl⟩
    · exact ⟨P, ⟨P_poly, tiledBy_P_P⟩, rfl⟩
  have hinj : Set.InjOn freeShape (bases : Set (Finset (ℤ × ℤ))) := by
    have hne_QP_QU : ¬ Congruent QP QU := fun h => QU_not_hasDeg3 (hasDeg3_of_congruent h QP_hasDeg3)
    have hne_QP_QN : ¬ Congruent QP QN := fun h => QP_not_hasDist3 (hasDist3_of_congruent (congruent_symm h) QN_hasDist3)
    have hne_QP_QW : ¬ Congruent QP QW := fun h => QP_not_hasBigDiag (hasBigDiag_of_congruent (congruent_symm h) QW_hasBigDiag)
    have hne_QU_QN : ¬ Congruent QU QN := fun h => QU_not_hasDist3 (hasDist3_of_congruent (congruent_symm h) QN_hasDist3)
    have hne_QU_QW : ¬ Congruent QU QW := fun h => QU_not_hasBigDiag (hasBigDiag_of_congruent (congruent_symm h) QW_hasBigDiag)
    have hne_QN_QW : ¬ Congruent QN QW := fun h => QN_not_hasBigDiag (hasBigDiag_of_congruent (congruent_symm h) QW_hasBigDiag)
    intro A hA B hB hAB
    have hc : Congruent A B := (freeShape_eq_iff A B).mp hAB
    have hcard_eq : A.card = B.card := congruent_card hc
    simp only [bases, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; rw [Q1_card, Q2_card] at hcard_eq; omega
    · exfalso; rw [Q1_card, QP_card] at hcard_eq; omega
    · exfalso; rw [Q1_card, QU_card] at hcard_eq; omega
    · exfalso; rw [Q1_card, QN_card] at hcard_eq; omega
    · exfalso; rw [Q1_card, QW_card] at hcard_eq; omega
    · exfalso; rw [Q1_card, P_card] at hcard_eq; omega
    · exfalso; rw [Q2_card, Q1_card] at hcard_eq; omega
    · rfl
    · exfalso; rw [Q2_card, QP_card] at hcard_eq; omega
    · exfalso; rw [Q2_card, QU_card] at hcard_eq; omega
    · exfalso; rw [Q2_card, QN_card] at hcard_eq; omega
    · exfalso; rw [Q2_card, QW_card] at hcard_eq; omega
    · exfalso; rw [Q2_card, P_card] at hcard_eq; omega
    · exfalso; rw [QP_card, Q1_card] at hcard_eq; omega
    · exfalso; rw [QP_card, Q2_card] at hcard_eq; omega
    · rfl
    · exact absurd hc hne_QP_QU
    · exact absurd hc hne_QP_QN
    · exact absurd hc hne_QP_QW
    · exfalso; rw [QP_card, P_card] at hcard_eq; omega
    · exfalso; rw [QU_card, Q1_card] at hcard_eq; omega
    · exfalso; rw [QU_card, Q2_card] at hcard_eq; omega
    · exact absurd (congruent_symm hc) hne_QP_QU
    · rfl
    · exact absurd hc hne_QU_QN
    · exact absurd hc hne_QU_QW
    · exfalso; rw [QU_card, P_card] at hcard_eq; omega
    · exfalso; rw [QN_card, Q1_card] at hcard_eq; omega
    · exfalso; rw [QN_card, Q2_card] at hcard_eq; omega
    · exact absurd (congruent_symm hc) hne_QP_QN
    · exact absurd (congruent_symm hc) hne_QU_QN
    · rfl
    · exact absurd hc hne_QN_QW
    · exfalso; rw [QN_card, P_card] at hcard_eq; omega
    · exfalso; rw [QW_card, Q1_card] at hcard_eq; omega
    · exfalso; rw [QW_card, Q2_card] at hcard_eq; omega
    · exact absurd (congruent_symm hc) hne_QP_QW
    · exact absurd (congruent_symm hc) hne_QU_QW
    · exact absurd (congruent_symm hc) hne_QN_QW
    · rfl
    · exfalso; rw [QW_card, P_card] at hcard_eq; omega
    · exfalso; rw [P_card, Q1_card] at hcard_eq; omega
    · exfalso; rw [P_card, Q2_card] at hcard_eq; omega
    · exfalso; rw [P_card, QP_card] at hcard_eq; omega
    · exfalso; rw [P_card, QU_card] at hcard_eq; omega
    · exfalso; rw [P_card, QN_card] at hcard_eq; omega
    · exfalso; rw [P_card, QW_card] at hcard_eq; omega
    · rfl
  have hbases_card : bases.card = 7 := by
    have hnot : ∀ {x : Finset (ℤ × ℤ)} {s : Finset (Finset (ℤ × ℤ))},
        (∀ y ∈ s, x.card ≠ y.card) → x ∉ s := fun h hm => h _ hm rfl
    have hQ1 : Q1 ∉ ({Q2, QP, QU, QN, QW, P} : Finset (Finset (ℤ × ℤ))) := hnot fun y hy => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Q1_card, Q2_card, QP_card, QU_card, QN_card, QW_card, P_card]
    have hQ2 : Q2 ∉ ({QP, QU, QN, QW, P} : Finset (Finset (ℤ × ℤ))) := hnot fun y hy => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        simp [Q2_card, QP_card, QU_card, QN_card, QW_card, P_card]
    have hQP : QP ∉ ({QU, QN, QW, P} : Finset (Finset (ℤ × ℤ))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; exact QU_not_hasDeg3 (h ▸ QP_hasDeg3)
      · intro h; exact QP_not_hasDist3 (h ▸ QN_hasDist3)
      · intro h; exact QP_not_hasBigDiag (h ▸ QW_hasBigDiag)
      · intro h; have := congrArg Finset.card h; simp [QP_card, P_card] at this
    have hQU : QU ∉ ({QN, QW, P} : Finset (Finset (ℤ × ℤ))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h; exact QU_not_hasDist3 (h ▸ QN_hasDist3)
      · intro h; exact QU_not_hasBigDiag (h ▸ QW_hasBigDiag)
      · intro h; have := congrArg Finset.card h; simp [QU_card, P_card] at this
    have hQN : QN ∉ ({QW, P} : Finset (Finset (ℤ × ℤ))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · intro h; exact QN_not_hasBigDiag (h ▸ QW_hasBigDiag)
      · intro h; have := congrArg Finset.card h; simp [QN_card, P_card] at this
    have hQW : QW ∉ ({P} : Finset (Finset (ℤ × ℤ))) := by
      simp only [Finset.mem_singleton]
      intro h; have := congrArg Finset.card h; simp [QW_card, P_card] at this
    simp only [bases, Finset.card_insert_of_notMem hQ1, Finset.card_insert_of_notMem hQ2,
      Finset.card_insert_of_notMem hQP, Finset.card_insert_of_notMem hQU,
      Finset.card_insert_of_notMem hQN, Finset.card_insert_of_notMem hQW, Finset.card_singleton]
  calc 7 = bases.card := hbases_card.symm
    _ = (bases : Set (Finset (ℤ × ℤ))).ncard := (Set.ncard_coe_finset bases).symm
    _ = (freeShape '' (bases : Set (Finset (ℤ × ℤ)))).ncard := (Set.InjOn.ncard_image hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hsub hfin

/-! ### Upper bound for `rect 1 10`: at most 4 tiling shapes -/

private lemma polyomino_in_col_eq_rect {R : Finset (ℤ × ℤ)} (hR : IsPolyomino R)
    (hx : ∀ p ∈ R, p.1 = 0) :
    Congruent R (rect 1 R.card) := by
  have hne : R.Nonempty := by
    rcases hR.nonempty with ⟨p⟩
    exact ⟨p.1, Finset.mem_coe.mp p.2⟩
  let ys := R.image Prod.snd
  have hys_ne : ys.Nonempty := hne.image _
  let y0 := ys.min' hys_ne
  let y1 := ys.max' hys_ne
  have hy0_mem : ∃ p ∈ R, p.2 = y0 := Finset.mem_image.mp (Finset.min'_mem ys hys_ne)
  have hy1_mem : ∃ p ∈ R, p.2 = y1 := Finset.mem_image.mp (Finset.max'_mem ys hys_ne)
  rcases hy0_mem with ⟨p0, hp0, hp0y⟩
  rcases hy1_mem with ⟨p1, hp1, hp1y⟩
  have hR_eq : R = ({0} : Finset ℤ) ×ˢ Finset.Icc y0 y1 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · intro hp
      refine ⟨hx (x, y) hp, ?_, ?_⟩
      · exact Finset.min'_le ys y (Finset.mem_image.mpr ⟨(x, y), hp, rfl⟩)
      · exact Finset.le_max' ys y (Finset.mem_image.mpr ⟨(x, y), hp, rfl⟩)
    · rintro ⟨rfl, hlo, hhi⟩
      rcases row_interval_of_connected hR hp0 hp1 (hp0y.symm ▸ hlo) (hp1y.symm ▸ hhi) with
        ⟨r, hr, hry⟩
      have hrx : r.1 = 0 := hx r hr
      have : r = (0, y) := Prod.ext hrx hry
      exact this ▸ hr
  have hcard : R.card = (y1 - y0 + 1).toNat := by
    rw [hR_eq, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
    congr 1; ring
  have hy_le : y0 ≤ y1 := Finset.min'_le ys y1 (Finset.max'_mem ys hys_ne)
  refine ⟨false, 1, 1, (0, -y0), ?_⟩
  ext ⟨x, y⟩
  simp only [rect, Finset.mem_product, Finset.mem_Ico, Finset.mem_image, hR_eq,
    Finset.mem_singleton, Finset.mem_Icc, gridIsometry, Bool.false_eq_true, ↓reduceIte,
    Units.val_one, one_mul, add_zero, Prod.mk.injEq]
  have hcard_eq : (({0} : Finset ℤ) ×ˢ Finset.Icc y0 y1).card = (y1 - y0 + 1).toNat := by
    rw [← hR_eq, hcard]
  constructor
  · rintro ⟨hx0, hy⟩
    refine ⟨(0, y + y0), ⟨rfl, by omega, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨u, v⟩, ⟨rfl, hv1, hv2⟩, rfl, rfl⟩
    omega

private lemma numTilingShapes_rect_1_10 : numTilingShapes (rect 1 10) ≤ 4 := by
  let S : Set (Set (Finset (ℤ × ℤ))) := freeShape '' {Q | IsPolyomino Q ∧ TiledBy (rect 1 10) Q}
  let bases : Finset (Finset (ℤ × ℤ)) := {rect 1 1, rect 1 2, rect 1 5, rect 1 10}
  have hsub : S ⊆ freeShape '' (bases : Set (Finset (ℤ × ℤ))) := by
    rintro _ ⟨Q, ⟨hQ, T, hT⟩, rfl⟩
    have hdvd : Q.card ∣ 10 := by
      have hc : (rect 1 10).card = 10 := by simp [rect]
      simpa [hc] using tiledBy_card_dvd ⟨T, hT⟩
    have hcard_pos : 1 ≤ Q.card := by
      rcases hQ.nonempty with ⟨p⟩
      exact Finset.card_pos.mpr ⟨p.1, Finset.mem_coe.mp p.2⟩
    have hcard_cases : Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 5 ∨ Q.card = 10 := by
      have hle : Q.card ≤ 10 := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases h : Q.card <;> omega
    have hparts_ne : T.parts.Nonempty := by
      have hne : (rect 1 10).Nonempty := ⟨(0, 0), by simp [rect]⟩
      rcases hne with ⟨p, hp⟩
      rw [← T.sup_parts] at hp
      rcases Finset.mem_sup.mp hp with ⟨R, hR, _⟩
      exact ⟨R, hR⟩
    rcases hparts_ne with ⟨R, hR⟩
    have hQR : Congruent Q R := hT R hR
    have hRpoly : IsPolyomino R := congruent_isPolyomino hQR hQ
    have hRcol : ∀ p ∈ R, p.1 = 0 := fun p hp => by
      have hp' := T.le hR hp
      simp only [rect, Finset.mem_product, Finset.mem_Ico] at hp'
      omega
    have hRrect : Congruent R (rect 1 R.card) := polyomino_in_col_eq_rect hRpoly hRcol
    have hQrect : Congruent Q (rect 1 Q.card) := by
      rw [congruent_card hQR]
      exact congruent_trans hQR hRrect
    rcases hcard_cases with hc | hc | hc | hc <;>
      exact ⟨rect 1 Q.card, by simp [bases, hc], (freeShape_eq_iff _ _).mpr (congruent_symm hQrect)⟩
  calc numTilingShapes (rect 1 10)
      = S.ncard := rfl
    _ ≤ (freeShape '' (bases : Set (Finset (ℤ × ℤ)))).ncard :=
        Set.ncard_le_ncard hsub (bases.finite_toSet.image freeShape)
    _ ≤ (bases : Set (Finset (ℤ × ℤ))).ncard := Set.ncard_image_le bases.finite_toSet
    _ = bases.card := Set.ncard_coe_finset bases
    _ ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        simp

/-! ### Upper bound for `rect 2 5`: at most 6 tiling shapes -/

private def Q5I : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)}
private def Q5L : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (0, 2), (0, 3)}

private lemma rect_2_5_mem_iff (p : ℤ × ℤ) :
    p ∈ rect 2 5 ↔ (p.1 = 0 ∨ p.1 = 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 4 := by
  simp only [rect, Finset.mem_product, Finset.mem_Ico]
  omega

private lemma rect_2_5_card : (rect 2 5).card = 10 := by simp [rect]

private lemma polyomino_card_two_congruent_Q2 {Q : Finset (ℤ × ℤ)} (hQ : IsPolyomino Q)
    (hcard : Q.card = 2) : Congruent Q Q2 := by
  rcases Finset.card_eq_two.mp hcard with ⟨p, q, hne, rfl⟩
  have hreach := hQ.preconnected
    ⟨p, by simp⟩ ⟨q, by simp⟩
  have hadj : gridGraph.Adj p q := by
    rcases hreach with ⟨w⟩
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ v _ ha rest =>
      have hv : v.1 = p ∨ v.1 = q := by simpa using v.2
      rcases hv with hvp | hvq
      · have hloop : gridGraph.Adj p p := by change gridGraph.Adj p v.1 at ha; rwa [hvp] at ha
        exact absurd hloop (gridGraph.loopless.irrefl p)
      · change gridGraph.Adj p v.1 at ha; rwa [hvq] at ha
  have pair_img : ∀ (sw : Bool) (t a b : ℤ × ℤ),
      gridIsometry sw 1 1 t a = (0, 0) → gridIsometry sw 1 1 t b = (1, 0) →
      ({a, b} : Finset (ℤ × ℤ)).image (gridIsometry sw 1 1 t) = Q2 := by
    intro sw t a b ha hb
    ext x; simp [Q2, ha, hb]
  rw [gridGraph_adj_iff] at hadj
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hx
    rcases hx with hx | hx
    · exact ⟨false, 1, 1, (-q.1, -q.2), by
        rw [Finset.pair_comm]; exact (pair_img false (-q.1, -q.2) q p
          (by ext <;> simp [gridIsometry]) (by ext <;> simp [gridIsometry] <;> omega)).symm⟩
    · exact ⟨false, 1, 1, (-p.1, -p.2), (pair_img false (-p.1, -p.2) p q
        (by ext <;> simp [gridIsometry]) (by ext <;> simp [gridIsometry] <;> omega)).symm⟩
  · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hy
    rcases hy with hy | hy
    · exact ⟨true, 1, 1, (-q.2, -q.1), by
        rw [Finset.pair_comm]; exact (pair_img true (-q.2, -q.1) q p
          (by ext <;> simp [gridIsometry]) (by ext <;> simp [gridIsometry] <;> omega)).symm⟩
    · exact ⟨true, 1, 1, (-p.2, -p.1), (pair_img true (-p.2, -p.1) p q
        (by ext <;> simp [gridIsometry]) (by ext <;> simp [gridIsometry] <;> omega)).symm⟩

private lemma walk_stay_tail_x {S : Finset (ℤ × ℤ)} {x1 : ℤ}
    (hnonneg : ∀ p ∈ S, 0 ≤ p.2)
    (hrow : ∀ y : ℤ, 1 ≤ y → ∀ p ∈ S, ∀ q ∈ S, p.2 = y → q.2 = y → p.1 = q.1)
    (hx1 : ∀ p ∈ S, p.2 = 1 → p.1 = x1) :
    ∀ {u v : ↑(S : Set (ℤ × ℤ))},
      (gridGraph.induce (S : Set (ℤ × ℤ))).Walk u v →
      1 ≤ v.1.2 → (u.1.2 = 0 ∨ (1 ≤ u.1.2 ∧ u.1.1 = x1)) → v.1.1 = x1
  | u, _, .nil, hv, hu => by
    rcases hu with h0 | ⟨_, hx⟩
    · omega
    · exact hx
  | u, v, @SimpleGraph.Walk.cons _ _ _ w _ hadj rest, hv, hu => by
    have ha := (gridGraph_adj_iff u.1 w.1).mp hadj
    have hw_nn : 0 ≤ w.1.2 := hnonneg w.1 (Finset.mem_coe.mp w.2)
    by_cases hw0 : w.1.2 = 0
    · exact walk_stay_tail_x hnonneg hrow hx1 rest hv (Or.inl hw0)
    · have hw1 : 1 ≤ w.1.2 := by omega
      have hwx : w.1.1 = x1 := by
        rcases hu with h0 | ⟨h1, hux⟩
        · have hwy : w.1.2 = 1 := by
            rcases ha with ⟨_, he⟩ | ⟨_, h⟩
            · omega
            · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h
              rcases h with h | h <;> omega
          exact hx1 w.1 (Finset.mem_coe.mp w.2) hwy
        · rcases ha with ⟨hx, he⟩ | ⟨he, _⟩
          · exfalso
            have heq := hrow u.1.2 h1 u.1 (Finset.mem_coe.mp u.2) w.1 (Finset.mem_coe.mp w.2) rfl he.symm
            rw [heq] at hx; simp at hx
          · exact he ▸ hux
      exact walk_stay_tail_x hnonneg hrow hx1 rest hv (Or.inr ⟨hw1, hwx⟩)

private lemma classify_pentomino_in_rect_2_5 {A B : Finset (ℤ × ℤ)}
    (hA_poly : IsPolyomino A) (hB_poly : IsPolyomino B)
    (hA_card : A.card = 5) (hB_card : B.card = 5)
    (hdisj : Disjoint A B) (hunion : A ∪ B = rect 2 5)
    (h00 : ((0, 0) : ℤ × ℤ) ∈ A) :
    Congruent A Q5I ∨ Congruent A Q5L ∨ Congruent A QP := by
  have hA_sub : A ⊆ rect 2 5 := hunion ▸ Finset.subset_union_left
  have hB_sub : B ⊆ rect 2 5 := hunion ▸ Finset.subset_union_right
  have hmem_other : ∀ p ∈ rect 2 5, p ∉ A → p ∈ B := fun p hp hna => by
    rw [← hunion] at hp
    exact (Finset.mem_union.mp hp).resolve_left hna
  -- Row counts of A
  let rc (y : ℤ) : ℕ := (A.filter (fun p => p.2 = y)).card
  have hrc_le_two : ∀ y : ℤ, rc y ≤ 2 := fun y => by
    have hsub : A.filter (fun p => p.2 = y) ⊆ {(0, y), (1, y)} := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpA, hpy⟩
      have hpr := (rect_2_5_mem_iff p).mp (hA_sub hpA)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hpr.1 with hx | hx
      · left; exact Prod.ext hx hpy
      · right; exact Prod.ext hx hpy
    exact (Finset.card_le_card hsub).trans (by
      refine (Finset.card_insert_le _ _).trans ?_; simp)
  -- Max y-coordinate of A
  let ys := A.image Prod.snd
  have hys_ne : ys.Nonempty := ⟨0, Finset.mem_image.mpr ⟨(0, 0), h00, rfl⟩⟩
  let r : ℤ := ys.max' hys_ne
  have hr_mem : ∃ p ∈ A, p.2 = r := Finset.mem_image.mp (Finset.max'_mem ys hys_ne)
  rcases hr_mem with ⟨pr, hprA, hpry⟩
  have hr_lo : 0 ≤ r := Finset.le_max' ys 0 (Finset.mem_image.mpr ⟨(0, 0), h00, rfl⟩)
  have hr_hi : r ≤ 4 := by
    have := (rect_2_5_mem_iff pr).mp (hA_sub hprA)
    omega
  have hrc_pos : ∀ y : ℤ, 0 ≤ y → y ≤ r → 1 ≤ rc y := fun y h1 h2 => by
    rcases row_interval_of_connected hA_poly h00 hprA h1 (hpry.symm ▸ h2) with ⟨q, hqA, hqy⟩
    exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqA, hqy⟩⟩
  have hsum : ∑ y ∈ Finset.Icc (0 : ℤ) r, rc y = 5 := by
    have hdisj_f : Set.PairwiseDisjoint (Finset.Icc (0 : ℤ) r : Set ℤ)
        (fun y => A.filter (fun p => p.2 = y)) := by
      intro y1 _ y2 _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hunion_f : (Finset.Icc (0 : ℤ) r).biUnion (fun y => A.filter (fun p => p.2 = y)) = A := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hpA, _⟩; exact hpA
      · intro hpA
        have h1 := (rect_2_5_mem_iff p).mp (hA_sub hpA)
        have h2 := Finset.le_max' ys p.2 (Finset.mem_image.mpr ⟨p, hpA, rfl⟩)
        exact ⟨p.2, ⟨h1.2.1, h2⟩, hpA, rfl⟩
    have := Finset.card_biUnion hdisj_f
    rw [hunion_f, hA_card] at this
    exact this.symm
  have hsum_lo : (r + 1).toNat ≤ 5 := by
    have h1 : ∑ _y ∈ Finset.Icc (0 : ℤ) r, 1 ≤ ∑ y ∈ Finset.Icc (0 : ℤ) r, rc y :=
      Finset.sum_le_sum fun y hy => hrc_pos y (Finset.mem_Icc.mp hy).1 (Finset.mem_Icc.mp hy).2
    rw [Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc, hsum] at h1
    simpa using h1
  have hsum_hi : 5 ≤ 2 * (r + 1).toNat := by
    have h1 : ∑ y ∈ Finset.Icc (0 : ℤ) r, rc y ≤ ∑ _y ∈ Finset.Icc (0 : ℤ) r, 2 :=
      Finset.sum_le_sum fun y _ => hrc_le_two y
    rw [Finset.sum_const, smul_eq_mul, Int.card_Icc, hsum] at h1
    omega
  have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr_cases with hr2 | hr3 | hr4
  · -- Case r = 2: A must be congruent to QP
    right; right
    have hbot4 : ({(0, 3), (1, 3), (0, 4), (1, 4)} : Finset (ℤ × ℤ)) ⊆ B := by
      intro p hp
      have hp_rect : p ∈ rect 2 5 := by
        rw [rect_2_5_mem_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> omega
      refine hmem_other p hp_rect fun hpA => ?_
      have hle := Finset.le_max' ys p.2 (Finset.mem_image.mpr ⟨p, hpA, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> omega
    set bot := ({(0, 3), (1, 3), (0, 4), (1, 4)} : Finset (ℤ × ℤ))
    have hdiff_card : (B \ bot).card = 1 := by
      rw [Finset.card_sdiff_of_subset hbot4, hB_card]
      have : bot.card = 4 := by decide
      omega
    rcases Finset.card_eq_one.mp hdiff_card with ⟨q0, hq0⟩
    have hq0_mem : q0 ∈ B \ bot := by rw [hq0]; simp
    have hq0B : q0 ∈ B := (Finset.mem_sdiff.mp hq0_mem).1
    have hq0_rect := (rect_2_5_mem_iff q0).mp (hB_sub hq0B)
    have hq0_not_bot : q0 ∉ bot := (Finset.mem_sdiff.mp hq0_mem).2
    have hq0_y_le : q0.2 ≤ 2 := by
      by_contra hgt
      push Not at hgt
      apply hq0_not_bot
      simp only [bot, Finset.mem_insert, Finset.mem_singleton]
      rcases hq0_rect.1 with hx | hx <;>
        (have : q0.2 = 3 ∨ q0.2 = 4 := by omega
         rcases this with hy | hy <;>
           first | (left; exact Prod.ext hx hy) | (right; left; exact Prod.ext hx hy)
                 | (right; right; left; exact Prod.ext hx hy) | (right; right; right; exact Prod.ext hx hy))
    have h04B : ((0, 4) : ℤ × ℤ) ∈ B := hbot4 (by decide)
    rcases row_interval_of_connected hB_poly hq0B h04B hq0_y_le (by norm_num) with ⟨r2, hr2B, hr2y⟩
    have hr2_not_bot : r2 ∉ bot := by
      intro hm
      simp only [bot, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> omega
    have hr2_eq : r2 = q0 := by
      have : r2 ∈ B \ bot := Finset.mem_sdiff.mpr ⟨hr2B, hr2_not_bot⟩
      rw [hq0, Finset.mem_singleton] at this
      exact this
    have hq0_y : q0.2 = 2 := by rw [← hr2_eq, hr2y]
    have hB_eq : B = bot ∪ {q0} := by
      ext p; simp only [Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro hpB
        by_cases hpb : p ∈ bot
        · exact Or.inl hpb
        · right
          have : p ∈ B \ bot := Finset.mem_sdiff.mpr ⟨hpB, hpb⟩
          rw [hq0, Finset.mem_singleton] at this
          exact this
      · rintro (hpb | rfl)
        · exact hbot4 hpb
        · exact hq0B
    have hA_eq_sdiff : A = rect 2 5 \ B := by
      ext p
      constructor
      · intro hpA
        exact Finset.mem_sdiff.mpr ⟨hA_sub hpA, Finset.disjoint_left.mp hdisj hpA⟩
      · intro hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpr, hnpB⟩
        rw [← hunion] at hpr
        exact (Finset.mem_union.mp hpr).resolve_right hnpB
    rcases hq0_rect.1 with hx0 | hx1
    · have hq0_eq : q0 = (0, 2) := Prod.ext hx0 hq0_y
      rw [hq0_eq] at hB_eq
      have hA_eq : A = {(0, 0), (1, 0), (0, 1), (1, 1), (1, 2)} := by
        rw [hA_eq_sdiff, hB_eq]; decide
      rw [hA_eq]
      exact ⟨false, -1, 1, (1, 0), by decide⟩
    · have hq0_eq : q0 = (1, 2) := Prod.ext hx1 hq0_y
      rw [hq0_eq] at hB_eq
      have hA_eq : A = QP := by
        rw [hA_eq_sdiff, hB_eq]; decide
      rw [hA_eq]
      exact congruent_refl QP
  · -- Case r = 3: A must be congruent to Q5L
    right; left
    have h04B : ((0, 4) : ℤ × ℤ) ∈ B := hmem_other (0, 4) (by rw [rect_2_5_mem_iff]; omega) fun h => by
      have := Finset.le_max' ys 4 (Finset.mem_image.mpr ⟨(0, 4), h, rfl⟩); omega
    have hrc_vals : rc 0 + rc 1 + rc 2 + rc 3 = 5 := by
      rw [hr3] at hsum
      have hIcc : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} := by decide
      rw [hIcc] at hsum
      simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
        Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
        Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)),
        Finset.sum_singleton] at hsum
      omega
    have h0_pos : 1 ≤ rc 0 := hrc_pos 0 (by omega) (by omega)
    have h1_pos : 1 ≤ rc 1 := hrc_pos 1 (by omega) (by omega)
    have h2_pos : 1 ≤ rc 2 := hrc_pos 2 (by omega) (by omega)
    have h3_pos : 1 ≤ rc 3 := hrc_pos 3 (by omega) (by omega)
    have h0_le : rc 0 ≤ 2 := hrc_le_two 0
    have h1_le : rc 1 ≤ 2 := hrc_le_two 1
    have h2_le : rc 2 ≤ 2 := hrc_le_two 2
    have h3_le : rc 3 ≤ 2 := hrc_le_two 3
    have hfull_row_no_B : ∀ y : ℤ, rc y = 2 → ∀ p ∈ B, p.2 ≠ y := fun y hy p hpB hpy => by
      have hsub : A.filter (fun q => q.2 = y) = {(0, y), (1, y)} := by
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqA, hqy⟩
          have hqr := (rect_2_5_mem_iff q).mp (hA_sub hqA)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hqr.1 with hx | hx
          · left; exact Prod.ext hx hqy
          · right; exact Prod.ext hx hqy
        · change ({(0, y), (1, y)} : Finset (ℤ × ℤ)).card ≤ rc y
          rw [hy]
          exact (Finset.card_insert_le _ _).trans (by simp)
      have hpr := (rect_2_5_mem_iff p).mp (hB_sub hpB)
      have hpA : p ∈ A := by
        have hmem : p ∈ ({(0, y), (1, y)} : Finset (ℤ × ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hpr.1 with hx | hx
          · left; exact Prod.ext hx hpy
          · right; exact Prod.ext hx hpy
        rw [← hsub] at hmem
        exact (Finset.mem_filter.mp hmem).1
      exact Finset.disjoint_left.mp hdisj hpA hpB
    have hrow0_B : ∀ y : ℤ, 1 ≤ y → y ≤ 3 → rc y = 2 → False := fun y hy1 hy2 hy => by
      have h0_eq : rc 0 = 1 := by
        have : y = 1 ∨ y = 2 ∨ y = 3 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      have h10B : ((1, 0) : ℤ × ℤ) ∈ B := hmem_other (1, 0) (by rw [rect_2_5_mem_iff]; omega) fun h10A => by
        have hsub : ({(0, 0), (1, 0)} : Finset (ℤ × ℤ)) ⊆ A.filter (fun p => p.2 = 0) := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, rfl⟩
        have hc : ({(0, 0), (1, 0)} : Finset (ℤ × ℤ)).card ≤ rc 0 := Finset.card_le_card hsub
        have : ({(0, 0), (1, 0)} : Finset (ℤ × ℤ)).card = 2 := by decide
        omega
      rcases row_interval_of_connected hB_poly h10B h04B (by omega : (1, 0).2 ≤ y) (by omega : y ≤ (0, 4).2) with ⟨q, hqB, hqy⟩
      exact hfull_row_no_B y hy q hqB hqy
    have hrc0 : rc 0 = 2 := by
      have h1ne : rc 1 ≠ 2 := fun h => hrow0_B 1 (by omega) (by omega) h
      have h2ne : rc 2 ≠ 2 := fun h => hrow0_B 2 (by omega) (by omega) h
      have h3ne : rc 3 ≠ 2 := fun h => hrow0_B 3 (by omega) (by omega) h
      omega
    have hrc1 : rc 1 = 1 := by omega
    have hrc2 : rc 2 = 1 := by omega
    have hrc3 : rc 3 = 1 := by omega
    have hrow_uniq : ∀ y : ℤ, 1 ≤ y → ∀ p ∈ A, ∀ q ∈ A, p.2 = y → q.2 = y → p.1 = q.1 := by
      intro y hy p hp q hq hpy hqy
      have hyle : y ≤ 3 := by
        have := Finset.le_max' ys p.2 (Finset.mem_image.mpr ⟨p, hp, rfl⟩); omega
      have hrcy : rc y = 1 := by
        have : y = 1 ∨ y = 2 ∨ y = 3 := by omega
        rcases this with rfl | rfl | rfl <;> assumption
      rcases Finset.card_eq_one.mp hrcy with ⟨a, ha⟩
      have hp' : p = a := by
        have : p ∈ A.filter (fun z => z.2 = y) := Finset.mem_filter.mpr ⟨hp, hpy⟩
        rwa [ha, Finset.mem_singleton] at this
      have hq' : q = a := by
        have : q ∈ A.filter (fun z => z.2 = y) := Finset.mem_filter.mpr ⟨hq, hqy⟩
        rwa [ha, Finset.mem_singleton] at this
      rw [hp', hq']
    rcases Finset.card_eq_one.mp hrc1 with ⟨p1, hp1⟩
    have hp1_mem : p1 ∈ A.filter (fun p => p.2 = 1) := by rw [hp1]; exact Finset.mem_singleton_self p1
    have hp1A : p1 ∈ A := (Finset.mem_filter.mp hp1_mem).1
    have hp1y : p1.2 = 1 := (Finset.mem_filter.mp hp1_mem).2
    have hx1_eq : ∀ p ∈ A, p.2 = 1 → p.1 = p1.1 := fun p hp hpy =>
      hrow_uniq 1 (by omega) p hp p1 hp1A hpy hp1y
    have hall_x : ∀ p ∈ A, 1 ≤ p.2 → p.1 = p1.1 := fun p hp hpy => by
      have hnn : ∀ q ∈ A, 0 ≤ q.2 := fun q hq => ((rect_2_5_mem_iff q).mp (hA_sub hq)).2.1
      rcases hA_poly.preconnected ⟨(0, 0), Finset.mem_coe.mpr h00⟩ ⟨p, Finset.mem_coe.mpr hp⟩ with ⟨w⟩
      exact walk_stay_tail_x hnn hrow_uniq hx1_eq w hpy (Or.inl rfl)
    have h10A : ((1, 0) : ℤ × ℤ) ∈ A := by
      by_contra h
      have hsub : A.filter (fun p => p.2 = 0) ⊆ {(0, 0)} := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpA, hpy⟩
        have hpr := (rect_2_5_mem_iff p).mp (hA_sub hpA)
        simp only [Finset.mem_singleton]
        rcases hpr.1 with hx | hx
        · exact Prod.ext hx hpy
        · exfalso
          have hp10 : p = (1, 0) := Prod.ext hx hpy
          exact h (hp10 ▸ hpA)
      have hle : rc 0 ≤ 1 := by
        simpa [rc] using Finset.card_le_card hsub
      omega
    have hrow_ex : ∀ y : ℤ, 1 ≤ y → y ≤ 3 → (p1.1, y) ∈ A := fun y hy1 hy2 => by
      rcases row_interval_of_connected hA_poly h00 hprA (by omega : (0, 0).2 ≤ y) (by omega : y ≤ pr.2) with ⟨q, hqA, hqy⟩
      have hqx := hall_x q hqA (by omega)
      have hqeq : q = (p1.1, y) := Prod.ext hqx hqy
      exact hqeq ▸ hqA
    have hA_eq : A = {(0, 0), (1, 0), (p1.1, 1), (p1.1, 2), (p1.1, 3)} := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hpA
        have hpr := (rect_2_5_mem_iff p).mp (hA_sub hpA)
        have hpy_le : p.2 ≤ 3 := by
          have := Finset.le_max' ys p.2 (Finset.mem_image.mpr ⟨p, hpA, rfl⟩); omega
        by_cases h0 : p.2 = 0
        · rcases hpr.1 with hx | hx
          · left; exact Prod.ext hx h0
          · right; left; exact Prod.ext hx h0
        · have hpx := hall_x p hpA (by omega)
          have : p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 := by omega
          rcases this with hy | hy | hy
          · right; right; left; exact Prod.ext hpx hy
          · right; right; right; left; exact Prod.ext hpx hy
          · right; right; right; right; exact Prod.ext hpx hy
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact h00
        · exact h10A
        · exact hrow_ex 1 (by omega) (by omega)
        · exact hrow_ex 2 (by omega) (by omega)
        · exact hrow_ex 3 (by omega) (by omega)
    have hp1r := (rect_2_5_mem_iff p1).mp (hA_sub hp1A)
    rcases hp1r.1 with hx0 | hx1
    · rw [hA_eq, hx0]; exact congruent_refl Q5L
    · rw [hA_eq, hx1]; exact ⟨false, -1, 1, (1, 0), by decide⟩
  · -- Case r = 4: A must be Q5I
    left
    have hrc_eq1 : ∀ y : ℤ, 0 ≤ y → y ≤ 4 → rc y = 1 := fun y hy1 hy2 => by
      by_contra hne
      have hge2 : 2 ≤ rc y := by have := hrc_pos y hy1 (hr4 ▸ hy2); omega
      have hsum_ge6 : 6 ≤ ∑ z ∈ Finset.Icc (0 : ℤ) 4, rc z := by
        have h1 : ∑ z ∈ Finset.Icc (0 : ℤ) 4, (if z = y then 2 else 1) ≤
            ∑ z ∈ Finset.Icc (0 : ℤ) 4, rc z :=
          Finset.sum_le_sum fun z hz => by
            split_ifs with hzy
            · exact hzy ▸ hge2
            · exact hrc_pos z (Finset.mem_Icc.mp hz).1 (hr4 ▸ (Finset.mem_Icc.mp hz).2)
        have hIcc : Finset.Icc (0 : ℤ) 4 = {0, 1, 2, 3, 4} := by decide
        have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
        rcases hy_cases with rfl | rfl | rfl | rfl | rfl <;>
          (rw [hIcc] at h1; norm_num at h1; exact h1)
      rw [hr4] at hsum; omega
    have hrow_uniq : ∀ p ∈ A, ∀ q ∈ A, p.2 = q.2 → p.1 = q.1 := fun p hp q hq he => by
      have hpr := (rect_2_5_mem_iff p).mp (hA_sub hp)
      rcases Finset.card_eq_one.mp (hrc_eq1 p.2 hpr.2.1 hpr.2.2) with ⟨a, ha⟩
      have hp' : p = a := by
        have : p ∈ A.filter (fun z => z.2 = p.2) := Finset.mem_filter.mpr ⟨hp, rfl⟩
        rwa [ha, Finset.mem_singleton] at this
      have hq' : q = a := by
        have : q ∈ A.filter (fun z => z.2 = p.2) := Finset.mem_filter.mpr ⟨hq, he.symm⟩
        rwa [ha, Finset.mem_singleton] at this
      rw [hp', hq']
    have hall_x0 : ∀ p ∈ A, p.1 = 0 := fun p hp => by
      rcases hA_poly.preconnected ⟨(0, 0), Finset.mem_coe.mpr h00⟩ ⟨p, Finset.mem_coe.mpr hp⟩ with ⟨w⟩
      have hwalk : ∀ {u v : ↑(A : Set (ℤ × ℤ))},
          (gridGraph.induce (A : Set (ℤ × ℤ))).Walk u v → u.1.1 = 0 → v.1.1 = 0 := by
        intro u v ww
        induction ww with
        | nil => exact id
        | @cons a b c hadj _ ih =>
          intro ha0
          have ha' := (gridGraph_adj_iff a.1 b.1).mp hadj
          have hb0 : b.1.1 = 0 := by
            rcases ha' with ⟨hx, he⟩ | ⟨he, _⟩
            · exfalso
              have heq := hrow_uniq a.1 (Finset.mem_coe.mp a.2) b.1 (Finset.mem_coe.mp b.2) he
              rw [heq] at hx; simp at hx
            · exact he ▸ ha0
          exact ih hb0
      exact hwalk w rfl
    have hrow_ex : ∀ y : ℤ, 0 ≤ y → y ≤ 4 → ((0, y) : ℤ × ℤ) ∈ A := fun y hy1 hy2 => by
      rcases row_interval_of_connected hA_poly h00 hprA hy1 (by omega) with ⟨q, hqA, hqy⟩
      have hqeq : q = (0, y) := Prod.ext (hall_x0 q hqA) hqy
      exact hqeq ▸ hqA
    have hA_eq : A = Q5I := by
      ext p
      simp only [Q5I, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hpA
        have hpx := hall_x0 p hpA
        have hpr := (rect_2_5_mem_iff p).mp (hA_sub hpA)
        have : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 ∨ p.2 = 4 := by omega
        rcases this with hy | hy | hy | hy | hy
        · left; exact Prod.ext hpx hy
        · right; left; exact Prod.ext hpx hy
        · right; right; left; exact Prod.ext hpx hy
        · right; right; right; left; exact Prod.ext hpx hy
        · right; right; right; right; exact Prod.ext hpx hy
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact hrow_ex _ (by omega) (by omega)
    rw [hA_eq]; exact congruent_refl Q5I

private lemma numTilingShapes_rect_2_5 : numTilingShapes (rect 2 5) ≤ 6 := by
  let S : Set (Set (Finset (ℤ × ℤ))) := freeShape '' {Q | IsPolyomino Q ∧ TiledBy (rect 2 5) Q}
  let bases : Finset (Finset (ℤ × ℤ)) := {Q1, Q2, Q5I, Q5L, QP, rect 2 5}
  have hsub : S ⊆ freeShape '' (bases : Set (Finset (ℤ × ℤ))) := by
    rintro _ ⟨Q, ⟨hQ, T, hT⟩, rfl⟩
    have hdvd : Q.card ∣ 10 := by
      simpa [rect_2_5_card] using tiledBy_card_dvd ⟨T, hT⟩
    have hcard_pos : 1 ≤ Q.card := by
      rcases hQ.nonempty with ⟨p⟩
      exact Finset.card_pos.mpr ⟨p.1, Finset.mem_coe.mp p.2⟩
    have hcard_cases : Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 5 ∨ Q.card = 10 := by
      have hle : Q.card ≤ 10 := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases h : Q.card <;> omega
    rcases hcard_cases with hc1 | hc2 | hc5 | hc10
    · rcases Finset.card_eq_one.mp hc1 with ⟨p, rfl⟩
      refine ⟨Q1, by simp [bases], (freeShape_eq_iff _ _).mpr ?_⟩
      exact ⟨false, 1, 1, p, by simp [Q1, gridIsometry]⟩
    · refine ⟨Q2, by simp [bases], (freeShape_eq_iff _ _).mpr ?_⟩
      exact congruent_symm (polyomino_card_two_congruent_Q2 hQ hc2)
    · have hsum : (rect 2 5).card = T.parts.card * Q.card := by
        have h1 := finpartition_card_eq_sum T
        have h2 : ∑ R ∈ T.parts, R.card = ∑ _R ∈ T.parts, Q.card :=
          Finset.sum_congr rfl fun R hR => (congruent_card (hT R hR)).symm
        rw [h1, h2, Finset.sum_const, smul_eq_mul]
      have hpc : T.parts.card = 2 := by rw [rect_2_5_card, hc5] at hsum; omega
      rcases Finset.card_eq_two.mp hpc with ⟨A, B, hne, hparts⟩
      have hAmem : A ∈ T.parts := by rw [hparts]; simp
      have hBmem : B ∈ T.parts := by rw [hparts]; simp
      have hdisj : Disjoint A B := T.supIndep.pairwiseDisjoint hAmem hBmem hne
      have hunion : A ∪ B = rect 2 5 := by
        have hsup := T.sup_parts
        rw [hparts, Finset.sup_insert, Finset.sup_singleton] at hsup
        exact hsup
      have hQA : Congruent Q A := hT A hAmem
      have hQB : Congruent Q B := hT B hBmem
      have hApoly : IsPolyomino A := congruent_isPolyomino hQA hQ
      have hBpoly : IsPolyomino B := congruent_isPolyomino hQB hQ
      have hAcard : A.card = 5 := by rw [← congruent_card hQA, hc5]
      have hBcard : B.card = 5 := by rw [← congruent_card hQB, hc5]
      have h00_mem : ((0, 0) : ℤ × ℤ) ∈ A ∪ B := by rw [hunion, rect_2_5_mem_iff]; omega
      have hcls : Congruent Q Q5I ∨ Congruent Q Q5L ∨ Congruent Q QP := by
        rcases Finset.mem_union.mp h00_mem with h00A | h00B
        · rcases classify_pentomino_in_rect_2_5 hApoly hBpoly hAcard hBcard hdisj hunion h00A with
            h | h | h
          · exact Or.inl (congruent_trans hQA h)
          · exact Or.inr (Or.inl (congruent_trans hQA h))
          · exact Or.inr (Or.inr (congruent_trans hQA h))
        · rcases classify_pentomino_in_rect_2_5 hBpoly hApoly hBcard hAcard hdisj.symm
            (by rw [Finset.union_comm]; exact hunion) h00B with h | h | h
          · exact Or.inl (congruent_trans hQB h)
          · exact Or.inr (Or.inl (congruent_trans hQB h))
          · exact Or.inr (Or.inr (congruent_trans hQB h))
      rcases hcls with h | h | h
      · exact ⟨Q5I, by simp [bases], (freeShape_eq_iff _ _).mpr (congruent_symm h)⟩
      · exact ⟨Q5L, by simp [bases], (freeShape_eq_iff _ _).mpr (congruent_symm h)⟩
      · exact ⟨QP, by simp [bases], (freeShape_eq_iff _ _).mpr (congruent_symm h)⟩
    · have hne : (rect 2 5).Nonempty := ⟨(0, 0), by rw [rect_2_5_mem_iff]; omega⟩
      have hc := tiledBy_self_congruent hne (by rw [rect_2_5_card, hc10]) ⟨T, hT⟩
      exact ⟨rect 2 5, by simp [bases], (freeShape_eq_iff _ _).mpr hc⟩
  calc numTilingShapes (rect 2 5)
      = S.ncard := rfl
    _ ≤ (freeShape '' (bases : Set (Finset (ℤ × ℤ)))).ncard :=
        Set.ncard_le_ncard hsub (bases.finite_toSet.image freeShape)
    _ ≤ (bases : Set (Finset (ℤ × ℤ))).ncard := Set.ncard_image_le bases.finite_toSet
    _ = bases.card := Set.ncard_coe_finset bases
    _ ≤ 6 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        simp

end Kagey130Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_kagey_130_highly_composite_polyominoes.main) := by
  intro h
  rcases h 10 (by norm_num) with ⟨a, b, hab, hmax⟩
  have hP := hmax Kagey130Disproof.P Kagey130Disproof.P_poly Kagey130Disproof.P_card
  have h7 := Kagey130Disproof.seven_le_numTilingShapes_P
  have hab_cases : (a = 1 ∧ b = 10) ∨ (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) ∨ (a = 10 ∧ b = 1) := by
    have ha : a ≤ 10 := Nat.le_of_dvd (by norm_num) ⟨b, hab.symm⟩
    interval_cases a <;> omega
  rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := Kagey130Disproof.numTilingShapes_rect_1_10; omega
  · have := Kagey130Disproof.numTilingShapes_rect_2_5; omega
  · rw [Kagey130Disproof.numTilingShapes_eq_of_congruent
      (Kagey130Disproof.congruent_rect_swap 5 2)] at hP
    have := Kagey130Disproof.numTilingShapes_rect_2_5; omega
  · rw [Kagey130Disproof.numTilingShapes_eq_of_congruent
      (Kagey130Disproof.congruent_rect_swap 10 1)] at hP
    have := Kagey130Disproof.numTilingShapes_rect_1_10; omega
