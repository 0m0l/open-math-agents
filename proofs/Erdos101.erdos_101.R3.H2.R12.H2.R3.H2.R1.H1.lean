-- Credit: @longvvy
import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic

/-!
Three-part triangle removal for dense four-block secants:
each good endpoint pair `e ∈ U 0 ×ˢ U 3` determines a unique 4-point line meeting all four
ordered blocks `U 0, U 1, U 2, U 3`. Taking the unique witness `p_e ∈ U 1` on `line[ℝ, e.1, e.2]`
gives `|E|` edge-disjoint triangles in the 3-partite shadow graph on `U 0, U 1, U 3`.
Triangle removal yields cubically many triangles in the shadow graph, and at most `|E| ≤ |T|^2`
of them can be collinear.
-/

namespace Erdos101ThreeStripRemoval

open EuclideanGeometry Finset SimpleGraph
open scoped Classical

noncomputable section

private lemma collinear_of_subset_line {p q : ℝ²} {S : Set ℝ²}
    (hS : S ⊆ (line[ℝ, p, q] : Set ℝ²)) : Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, p -ᵥ q, fun x hx => ?_⟩
  have hv : x -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction (hS hx) (left_mem_affineSpan_pair ..)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hv
  obtain ⟨r, hr⟩ := hv
  exact ⟨r, by rw [hr, vsub_vadd]⟩

private lemma fin3_perm {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 0 ∧ y = 2 ∧ z = 1) ∨
    (x = 1 ∧ y = 0 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨
    (x = 2 ∧ y = 0 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) := by
  revert x y z hxy hxz hyz
  decide

private lemma final_arith {δ : ℝ} {d M n c e t : ℕ}
    (hδ : 0 < δ) (hd : 2 / δ < (d : ℝ)) (hM : 2 / δ < (M : ℝ)) (hMn : M ≤ n)
    (hlow : δ * (n : ℝ) ^ 3 ≤ (c : ℝ)) (hhigh : c ≤ t + e) (he : e ≤ n ^ 2) :
    n ^ 3 ≤ d * t := by
  have hhigh' : (c : ℝ) ≤ (t : ℝ) + (e : ℝ) := by exact_mod_cast hhigh
  have he' : (e : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast he
  have hT_gt : 2 / δ < (n : ℝ) := hM.trans_le (Nat.cast_le.mpr hMn)
  have h2_le : 2 ≤ δ * (n : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hT_gt
    linarith
  have hsq_le : (n : ℝ) ^ 2 ≤ (δ / 2) * (n : ℝ) ^ 3 := by
    have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have htri_low : (δ / 2) * (n : ℝ) ^ 3 ≤ (t : ℝ) := by linarith
  have hd_gt : 2 ≤ (d : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hd
    linarith
  have hfin : (n : ℝ) ^ 3 ≤ (d : ℝ) * (t : ℝ) := by
    have h3 : 0 ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg n) 3
    nlinarith
  exact_mod_cast hfin

private theorem solve_H1 :
    OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R1.H1 := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, 1, fun T hT _ _ _ _ _ hbad => ?_⟩
    simp only [zero_mul] at hbad
    nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  let ε : ℝ := 1 / (k : ℝ)
  have hε : 0 < ε := by positivity
  let δ : ℝ := triangleRemovalBound ε
  have hδ : 0 < δ := triangleRemovalBound_pos hε
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / δ)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
  refine ⟨d, M, ?_⟩
  intro T hTM hnc f U hU hord hdense
  -- Pairwise disjointness of blocks U i via strict linear order f
  have hblock_ne : ∀ {i j : Fin 4}, i ≠ j → ∀ {p q : ℝ²}, p ∈ U i → q ∈ U j → p ≠ q := by
    intro i j hij p q hp hq heq
    subst heq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hord i j hlt p hp p hq).ne rfl
    · exact (hord j i hgt p hq p hp).ne rfl
  let E : Finset (ℝ² × ℝ²) := (U 0 ×ˢ U 3).filter (fun e =>
    (∃ p ∈ U 1, p ∈ line[ℝ, e.1, e.2]) ∧ (∃ q ∈ U 2, q ∈ line[ℝ, e.1, e.2]))
  have hE_dense : ε * (T.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have h1 : (T.card : ℝ) ^ 2 ≤ (k : ℝ) * (E.card : ℝ) := by exact_mod_cast hdense
    simp only [ε, one_div]
    rw [inv_mul_le_iff₀ hk_pos]
    exact h1
  -- Key uniqueness: any line meeting all 4 blocks U i meets each U i in at most 1 point!
  have hline_uniq : ∀ {p q : ℝ²}, p ≠ q →
      (∀ i : Fin 4, ∃ x ∈ U i, x ∈ line[ℝ, p, q]) →
      ∀ (i : Fin 4) {x y : ℝ²}, x ∈ U i → y ∈ U i →
        x ∈ line[ℝ, p, q] → y ∈ line[ℝ, p, q] → x = y := by
    intro p q _ hmeet i x y hxU hyU hxL hyL
    by_contra hxy
    have hpick : ∀ j : Fin 4, ∃ z ∈ U j, z ∈ line[ℝ, p, q] := hmeet
    have hzU : ∀ j : Fin 4, (hpick j).choose ∈ U j := fun j => (hpick j).choose_spec.1
    have hzL : ∀ j : Fin 4, (hpick j).choose ∈ line[ℝ, p, q] := fun j => (hpick j).choose_spec.2
    -- Build 5 distinct points on line[ℝ, p, q] inside T: {x, y} ∪ {z_j | j ≠ i}
    let S5 : Finset ℝ² := insert x (insert y ((univ.erase i).image (fun j => (hpick j).choose)))
    have hS5_subT : (S5 : Set ℝ²) ⊆ (T : Set ℝ²) := by
      intro w hw
      simp only [S5, Finset.mem_coe, mem_insert, mem_image, mem_erase, mem_univ, and_true] at hw
      rcases hw with rfl | rfl | ⟨j, _, rfl⟩
      · exact hU i hxU
      · exact hU i hyU
      · exact hU j (hzU j)
    have hS5_subL : (S5 : Set ℝ²) ⊆ (line[ℝ, p, q] : Set ℝ²) := by
      intro w hw
      simp only [S5, Finset.mem_coe, mem_insert, mem_image, mem_erase, mem_univ, and_true] at hw
      rcases hw with rfl | rfl | ⟨j, _, rfl⟩
      · exact hxL
      · exact hyL
      · exact hzL j
    have hx_notin : x ∉ insert y ((univ.erase i).image (fun j => (hpick j).choose)) := by
      simp only [mem_insert, mem_image, mem_erase, mem_univ, and_true, not_or, not_exists]
      refine ⟨hxy, fun j ⟨hj, heq⟩ => hblock_ne hj.symm hxU (hzU j) heq.symm⟩
    have hy_notin : y ∉ (univ.erase i).image (fun j => (hpick j).choose) := by
      simp only [mem_image, mem_erase, mem_univ, and_true, not_exists]
      rintro j ⟨hj, heq⟩
      exact hblock_ne hj.symm hyU (hzU j) heq.symm
    have hinj : Set.InjOn (fun j : Fin 4 => (hpick j).choose) (univ.erase i : Set (Fin 4)) := by
      intro j₁ _ j₂ _ heq
      by_contra hne
      exact hblock_ne hne (hzU j₁) (hzU j₂) heq
    have hS5_card : S5.card = 5 := by
      rw [card_insert_of_notMem hx_notin, card_insert_of_notMem hy_notin,
        card_image_of_injOn hinj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    exact hnc (S5 : Set ℝ²) hS5_subT S5.finite_toSet
      (by rw [Set.ncard_coe_finset, hS5_card]) (collinear_of_subset_line hS5_subL)
  -- Every e ∈ E meets all 4 blocks
  have hE_meet : ∀ e ∈ E, ∀ i : Fin 4, ∃ x ∈ U i, x ∈ line[ℝ, e.1, e.2] := by
    intro e he i
    obtain ⟨hprod, ⟨p1, hp1, hp1L⟩, ⟨p2, hp2, hp2L⟩⟩ := mem_filter.mp he
    obtain ⟨he1, he2⟩ := mem_product.mp hprod
    fin_cases i
    · exact ⟨e.1, he1, left_mem_affineSpan_pair ..⟩
    · exact ⟨p1, hp1, hp1L⟩
    · exact ⟨p2, hp2, hp2L⟩
    · exact ⟨e.2, he2, right_mem_affineSpan_pair ..⟩
  have hE_ne : ∀ e ∈ E, e.1 ≠ e.2 := fun e he =>
    hblock_ne (by decide : (0 : Fin 4) ≠ 3) (mem_product.mp (mem_filter.mp he).1).1
      (mem_product.mp (mem_filter.mp he).1).2
  -- Distinct pairs in E determine distinct lines
  have hE_line_inj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, line[ℝ, e₁.1, e₁.2] = line[ℝ, e₂.1, e₂.2] → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hL
    have h1 := hline_uniq (hE_ne e₁ he₁) (hE_meet e₁ he₁) 0
      (mem_product.mp (mem_filter.mp he₁).1).1 (mem_product.mp (mem_filter.mp he₂).1).1
      (left_mem_affineSpan_pair ..) (hL ▸ left_mem_affineSpan_pair ..)
    have h2 := hline_uniq (hE_ne e₁ he₁) (hE_meet e₁ he₁) 3
      (mem_product.mp (mem_filter.mp he₁).1).2 (mem_product.mp (mem_filter.mp he₂).1).2
      (right_mem_affineSpan_pair ..) (hL ▸ right_mem_affineSpan_pair ..)
    exact Prod.ext h1 h2
  -- Pick unique witness p_e ∈ U 1 on line[ℝ, e.1, e.2] for each e ∈ E
  let mid (e : ℝ² × ℝ²) : ℝ² :=
    if h : e ∈ E then (hE_meet e h 1).choose else 0
  have hmid_mem : ∀ e ∈ E, mid e ∈ U 1 := fun e he => by
    simp only [mid, dif_pos he]; exact (hE_meet e he 1).choose_spec.1
  have hmid_line : ∀ e ∈ E, mid e ∈ line[ℝ, e.1, e.2] := fun e he => by
    simp only [mid, dif_pos he]; exact (hE_meet e he 1).choose_spec.2
  -- Define 3-partite shadow graph H on ↥T
  let isPartPair (x y : ℝ²) : Prop :=
    (x ∈ U 0 ∧ y ∈ U 1) ∨ (x ∈ U 1 ∧ y ∈ U 0) ∨
    (x ∈ U 1 ∧ y ∈ U 3) ∨ (x ∈ U 3 ∧ y ∈ U 1) ∨
    (x ∈ U 0 ∧ y ∈ U 3) ∨ (x ∈ U 3 ∧ y ∈ U 0)
  let H : SimpleGraph T := {
    Adj := fun x y => isPartPair x.val y.val ∧ ∃ e ∈ E, x.val ∈ line[ℝ, e.1, e.2] ∧ y.val ∈ line[ℝ, e.1, e.2]
    symm := ⟨fun _ _ h => ⟨by
        rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))),
      by obtain ⟨e, he, hx, hy⟩ := h.2; exact ⟨e, he, hy, hx⟩⟩⟩
    loopless := ⟨fun x h => by
      rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hblock_ne (by decide) h1 h2 rfl
      · exact hblock_ne (by decide) h1 h2 rfl
      · exact hblock_ne (by decide) h1 h2 rfl
      · exact hblock_ne (by decide) h1 h2 rfl
      · exact hblock_ne (by decide) h1 h2 rfl
      · exact hblock_ne (by decide) h1 h2 rfl⟩
  }
  -- Build edge-disjoint triangle tri e for each e ∈ E
  let tri (e : ℝ² × ℝ²) : Finset T :=
    if h : e ∈ E then
      {⟨e.1, hU 0 (mem_product.mp (mem_filter.mp h).1).1⟩,
       ⟨mid e, hU 1 (hmid_mem e h)⟩,
       ⟨e.2, hU 3 (mem_product.mp (mem_filter.mp h).1).2⟩}
    else ∅
  have htri_mem_line : ∀ e ∈ E, ∀ x ∈ tri e, x.val ∈ line[ℝ, e.1, e.2] := by
    intro e he x hx
    simp only [tri, dif_pos he, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ..
    · exact hmid_line e he
    · exact right_mem_affineSpan_pair ..
  have htri_card : ∀ e ∈ E, (tri e).card = 3 := by
    intro e he
    simp only [tri, dif_pos he]
    have h01 : (⟨e.1, hU 0 (mem_product.mp (mem_filter.mp he).1).1⟩ : T) ≠
        ⟨mid e, hU 1 (hmid_mem e he)⟩ := fun h =>
      hblock_ne (by decide) (mem_product.mp (mem_filter.mp he).1).1 (hmid_mem e he) (congrArg Subtype.val h)
    have h03 : (⟨e.1, hU 0 (mem_product.mp (mem_filter.mp he).1).1⟩ : T) ≠
        ⟨e.2, hU 3 (mem_product.mp (mem_filter.mp he).1).2⟩ := fun h =>
      hblock_ne (by decide) (mem_product.mp (mem_filter.mp he).1).1
        (mem_product.mp (mem_filter.mp he).1).2 (congrArg Subtype.val h)
    have h13 : (⟨mid e, hU 1 (hmid_mem e he)⟩ : T) ≠
        ⟨e.2, hU 3 (mem_product.mp (mem_filter.mp he).1).2⟩ := fun h =>
      hblock_ne (by decide) (hmid_mem e he) (mem_product.mp (mem_filter.mp he).1).2 (congrArg Subtype.val h)
    simp [h01, h03, h13]
  have htri_unique : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ x ∈ tri e₁, x ∈ tri e₂ →
      ∀ y ∈ tri e₁, y ∈ tri e₂ → x ≠ y → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ x hx₁ hx₂ y hy₁ hy₂ hxy
    have hxyv : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    have hL1 : line[ℝ, x.val, y.val] = line[ℝ, e₁.1, e₁.2] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (htri_mem_line e₁ he₁ x hx₁) (htri_mem_line e₁ he₁ y hy₁) hxyv
    have hL2 : line[ℝ, x.val, y.val] = line[ℝ, e₂.1, e₂.2] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (htri_mem_line e₂ he₂ x hx₂) (htri_mem_line e₂ he₂ y hy₂) hxyv
    exact hE_line_inj e₁ he₁ e₂ he₂ (hL1.symm.trans hL2)
  have hfar : H.FarFromTriangleFree ε := by
    refine farFromTriangleFree_of_disjoint_triangles (E.image tri) ?_ ?_ ?_
    · intro s hs
      obtain ⟨e, he, rfl⟩ := mem_image.mp hs
      refine mem_cliqueFinset_iff.mpr ⟨?_, htri_card e he⟩
      intro x hx y hy hxy
      refine ⟨?_, ⟨e, he, htri_mem_line e he x hx, htri_mem_line e he y hy⟩⟩
      simp only [Finset.mem_coe, tri, dif_pos he, Finset.mem_insert, Finset.mem_singleton] at hx hy
      have he1 := (mem_product.mp (mem_filter.mp he).1).1
      have hm1 := hmid_mem e he
      have he2 := (mem_product.mp (mem_filter.mp he).1).2
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (hxy rfl)
      · exact Or.inl ⟨he1, hm1⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he1, he2⟩))))
      · exact Or.inr (Or.inl ⟨hm1, he1⟩)
      · exact False.elim (hxy rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨hm1, he2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨he2, he1⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he2, hm1⟩)))
      · exact False.elim (hxy rfl)
    · intro t ht s hs hts x hx y hy
      obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp ht
      obtain ⟨e₂, he₂, rfl⟩ := mem_image.mp hs
      by_contra hxy
      exact hts (congrArg tri (htri_unique e₁ he₁ e₂ he₂ x hx.1 hx.2 y hy.1 hy.2 hxy))
    · have hinj : Set.InjOn tri E := by
        intro e₁ he₁ e₂ he₂ heq
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
          (show 1 < (tri e₁).card by rw [htri_card e₁ he₁]; decide)
        exact htri_unique e₁ he₁ e₂ he₂ x hx (heq ▸ hx) y hy (heq ▸ hy) hxy
      rw [card_image_of_injOn hinj, Fintype.card_coe, Nat.cast_pow]
      exact hE_dense
  -- Count cliques of H against noncollinear triangles + collinear triangles (E.image tri)
  let side : ℝ² → ℝ² → Prop := fun a b => ∀ i, ∃ p ∈ U i, p ∈ line[ℝ, a, b]
  let triangles := ((U 0) ×ˢ ((U 1) ×ˢ (U 3))).filter (fun t =>
    t.2.1 ∉ line[ℝ, t.1, t.2.2] ∧ side t.1 t.2.1 ∧ side t.2.1 t.2.2 ∧ side t.1 t.2.2)
  let mkTri (t : ℝ² × ℝ² × ℝ²) : Finset T :=
    T.attach.filter (fun x => x.val = t.1 ∨ x.val = t.2.1 ∨ x.val = t.2.2)
  have hcover : H.cliqueFinset 3 ⊆ triangles.image mkTri ∪ E.image tri := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    have h01_ne : ∀ {p q : ℝ²}, p ∈ U 0 → q ∈ U 1 → p ≠ q := hblock_ne (by decide)
    have h03_ne : ∀ {p q : ℝ²}, p ∈ U 0 → q ∈ U 3 → p ≠ q := hblock_ne (by decide)
    have h13_ne : ∀ {p q : ℝ²}, p ∈ U 1 → q ∈ U 3 → p ≠ q := hblock_ne (by decide)
    have hpart_val : ∀ x y : T, H.Adj x y → (x.val ∈ U 0 ∨ x.val ∈ U 1 ∨ x.val ∈ U 3) := by
      intro x y h
      rcases h.1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
    let part (x : T) : Fin 3 :=
      if x.val ∈ U 0 then 0 else if x.val ∈ U 1 then 1 else 2
    have hpart0 : ∀ {x : T}, part x = 0 → x.val ∈ U 0 := by
      intro x hp
      by_cases h0 : x.val ∈ U 0
      · exact h0
      · by_cases h1 : x.val ∈ U 1
        · simp [part, h0, h1] at hp
        · simp [part, h0, h1] at hp
    have hpart1 : ∀ {x : T}, part x = 1 → x.val ∈ U 1 := by
      intro x hp
      by_cases h0 : x.val ∈ U 0
      · simp [part, h0] at hp
      · by_cases h1 : x.val ∈ U 1
        · exact h1
        · simp [part, h0, h1] at hp
    have hpart2 : ∀ {x : T}, (x.val ∈ U 0 ∨ x.val ∈ U 1 ∨ x.val ∈ U 3) → part x = 2 → x.val ∈ U 3 := by
      intro x hx hp
      by_cases h0 : x.val ∈ U 0
      · simp [part, h0] at hp
      · by_cases h1 : x.val ∈ U 1
        · simp [part, h0, h1] at hp
        · rcases hx with h | h | h
          · exact False.elim (h0 h)
          · exact False.elim (h1 h)
          · exact h
    have hpart_ne : ∀ {x y : T}, H.Adj x y → part x ≠ part y := by
      intro x y h
      dsimp only [part]
      rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1, if_neg (fun h => h01_ne h h2 rfl), if_pos h2]; decide
      · rw [if_neg (fun h => h01_ne h h1 rfl), if_pos h1, if_pos h2]; decide
      · rw [if_neg (fun h => h01_ne h h1 rfl), if_pos h1,
            if_neg (fun h => h03_ne h h2 rfl), if_neg (fun h => h13_ne h h2 rfl)]; decide
      · rw [if_neg (fun h => h03_ne h h1 rfl), if_neg (fun h => h13_ne h h1 rfl),
            if_neg (fun h => h01_ne h h2 rfl), if_pos h2]; decide
      · rw [if_pos h1, if_neg (fun h => h03_ne h h2 rfl), if_neg (fun h => h13_ne h h2 rfl)]; decide
      · rw [if_neg (fun h => h03_ne h h1 rfl), if_neg (fun h => h13_ne h h1 rfl), if_pos h2]; decide
    have hparts : ∃ v0 v1 v3 : T, v0.val ∈ U 0 ∧ v1.val ∈ U 1 ∧ v3.val ∈ U 3 ∧
        ({a, b, c} : Finset T) = {v0, v1, v3} ∧ H.Adj v0 v1 ∧ H.Adj v1 v3 ∧ H.Adj v0 v3 := by
      have haM := hpart_val a b hab
      have hbM := hpart_val b a hab.symm
      have hcM := hpart_val c a hac.symm
      have hne_ab := hpart_ne hab
      have hne_ac := hpart_ne hac
      have hne_bc := hpart_ne hbc
      have hperm : ∀ x y z : T, ({x, y, z} : Finset T) = {y, x, z} := fun x y z => Finset.insert_comm x y {z}
      have hperm2 : ∀ x y z : T, ({x, y, z} : Finset T) = {x, z, y} := fun x y z => by rw [Finset.pair_comm y z]
      rcases fin3_perm hne_ab hne_ac hne_bc with
        ⟨hpa, hpb, hpc⟩ | ⟨hpa, hpb, hpc⟩ | ⟨hpa, hpb, hpc⟩ |
        ⟨hpa, hpb, hpc⟩ | ⟨hpa, hpb, hpc⟩ | ⟨hpa, hpb, hpc⟩
      · exact ⟨a, b, c, hpart0 hpa, hpart1 hpb, hpart2 hcM hpc, rfl, hab, hbc, hac⟩
      · exact ⟨a, c, b, hpart0 hpa, hpart1 hpc, hpart2 hbM hpb, hperm2 a b c, hac, hbc.symm, hab⟩
      · exact ⟨b, a, c, hpart0 hpb, hpart1 hpa, hpart2 hcM hpc, hperm a b c, hab.symm, hac, hbc⟩
      · exact ⟨c, a, b, hpart0 hpc, hpart1 hpa, hpart2 hbM hpb,
          by rw [hperm2 a b c, hperm a c b], hac.symm, hab, hbc.symm⟩
      · exact ⟨b, c, a, hpart0 hpb, hpart1 hpc, hpart2 haM hpa,
          by rw [hperm a b c, hperm2 b a c], hbc, hac.symm, hab.symm⟩
      · exact ⟨c, b, a, hpart0 hpc, hpart1 hpb, hpart2 haM hpa,
          by rw [hperm a b c, hperm2 b a c, hperm b c a], hbc.symm, hab.symm, hac.symm⟩
    obtain ⟨v0, v1, v3, hv0, hv1, hv3, hset, h01, h13, h03⟩ := hparts
    rw [hset]
    have hside_of_adj : ∀ {x y : T}, H.Adj x y → side x.val y.val := by
      intro x y hxy
      obtain ⟨e, he, hxL, hyL⟩ := hxy.2
      have hne : x.val ≠ y.val := fun h => hxy.ne (Subtype.ext h)
      have hLeq : line[ℝ, x.val, y.val] = line[ℝ, e.1, e.2] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hne
      intro i
      rw [hLeq]
      exact hE_meet e he i
    apply mem_union.mpr
    by_cases hcol : v1.val ∈ line[ℝ, v0.val, v3.val]
    · right
      obtain ⟨e, he, hv0L, hv3L⟩ := h03.2
      have h03ne : v0.val ≠ v3.val := hblock_ne (by decide) hv0 hv3
      have hLeq : line[ℝ, v0.val, v3.val] = line[ℝ, e.1, e.2] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hv0L hv3L h03ne
      have hv1L : v1.val ∈ line[ℝ, e.1, e.2] := hLeq ▸ hcol
      have hv0_eq : v0.val = e.1 := hline_uniq (hE_ne e he) (hE_meet e he) 0
        hv0 (mem_product.mp (mem_filter.mp he).1).1 hv0L (left_mem_affineSpan_pair ..)
      have hv1_eq : v1.val = mid e := hline_uniq (hE_ne e he) (hE_meet e he) 1
        hv1 (hmid_mem e he) hv1L (hmid_line e he)
      have hv3_eq : v3.val = e.2 := hline_uniq (hE_ne e he) (hE_meet e he) 3
        hv3 (mem_product.mp (mem_filter.mp he).1).2 hv3L (right_mem_affineSpan_pair ..)
      refine mem_image.mpr ⟨e, he, ?_⟩
      simp only [tri, dif_pos he]
      have s0 : (⟨e.1, hU 0 (mem_product.mp (mem_filter.mp he).1).1⟩ : T) = v0 := Subtype.ext hv0_eq.symm
      have s1 : (⟨mid e, hU 1 (hmid_mem e he)⟩ : T) = v1 := Subtype.ext hv1_eq.symm
      have s3 : (⟨e.2, hU 3 (mem_product.mp (mem_filter.mp he).1).2⟩ : T) = v3 := Subtype.ext hv3_eq.symm
      rw [s0, s1, s3]
    · left
      refine mem_image.mpr ⟨(v0.val, (v1.val, v3.val)), ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_product.mpr ⟨hv0, mem_product.mpr ⟨hv1, hv3⟩⟩,
          hcol, hside_of_adj h01, hside_of_adj h13, hside_of_adj h03⟩
      · ext x
        simp only [mkTri, mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Or.inl (Subtype.ext h))
          · exact Or.inr (Or.inr (Subtype.ext h))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
  have hcliques_le : (H.cliqueFinset 3).card ≤ triangles.card + E.card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
  have hE_le : E.card ≤ T.card ^ 2 := by
    calc E.card ≤ (U 0 ×ˢ U 3).card := card_filter_le _ _
      _ = (U 0).card * (U 3).card := card_product _ _
      _ ≤ T.card * T.card := Nat.mul_le_mul (card_le_card (hU 0)) (card_le_card (hU 3))
      _ = T.card ^ 2 := (sq T.card).symm
  have hlow : δ * (T.card : ℝ) ^ 3 ≤ ((H.cliqueFinset 3).card : ℝ) := by
    have h := hfar.le_card_cliqueFinset
    rw [Fintype.card_coe] at h
    exact h
  exact final_arith hδ hd hM hTM hlow hcliques_le hE_le

end

end Erdos101ThreeStripRemoval

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R1.H1 :=
  Erdos101ThreeStripRemoval.solve_H1
