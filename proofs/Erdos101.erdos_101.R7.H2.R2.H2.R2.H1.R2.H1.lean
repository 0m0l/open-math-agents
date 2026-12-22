import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2

/-!
# Proof of Erdos101.erdos_101.R7.H2.R2.H2.R2.H1.R2.H1

Two-center projective chart `Φ(p) = (ξ(p) / η(p), (ξ(p) - 1) / η(p))` sending pivots
`a, b ∈ W` to vertical and horizontal infinity. Along any non-vertical line `L`, `ξ` and `η`
are affine in `p 0`, so `(Φ p).1` and `(Φ p).2` are fractional linear maps `m` of `p 0`:
- On lines disjoint from `W ∩ line[a, b]`, `a ∉ L` gives `A * D - B * C ≠ 0` and preserves `K`.
- On lines through `a` and `p ∈ U \ line[a, b]`, `a` is the pole of `(Φ p).2 = m A (B-1) C D (p 0)`
  with determinant `C ≠ 0`, yielding `y : Fin 3 → ℝ` with `V y`.
- On lines through `b` and `p ∈ U \ line[a, b]`, `b` is the pole of `(Φ p).1 = m A B C D (p 0)`
  with determinant `A * D - B * C ≠ 0`, yielding `x : Fin 3 → ℝ` with `V x`.
-/

open EuclideanGeometry
open scoped Classical Finset

private lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma card_le_four_of_collinear {S A : Finset ℝ²}
    (h5 : NonCollinearFor 5 (S : Set ℝ²)) (hAS : A ⊆ S) (hcol : Collinear ℝ (A : Set ℝ²)) :
    A.card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hgt
  have hBS : (B : Set ℝ²) ⊆ (S : Set ℝ²) := Finset.coe_subset.mpr (hBA.trans hAS)
  have hBnc : (B : Set ℝ²).ncard = 5 := by rw [Set.ncard_coe_finset, hBcard]
  have hBcol : Collinear ℝ (B : Set ℝ²) := hcol.subset (Finset.coe_subset.mpr hBA)
  exact h5 (B : Set ℝ²) hBS B.finite_toSet hBnc hBcol

private lemma line_eq_of_two_mem {a b p1 p2 : ℝ²} (hab : a ≠ b) (hp12 : p1 ≠ p2)
    (hp1 : p1 ∈ line[ℝ, a, b]) (hp2 : p2 ∈ line[ℝ, a, b]) :
    line[ℝ, p1, p2] = line[ℝ, a, b] := by
  apply le_antisymm
  · rw [affineSpan_le]
    rintro r (rfl | rfl)
    · exact hp1
    · exact hp2
  · obtain ⟨t1, ht1⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp1
    obtain ⟨t2, ht2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp2
    have ht12 : t2 - t1 ≠ 0 := by
      intro h0
      have heq : t1 = t2 := by linarith
      exact hp12 (ht1.symm.trans (heq ▸ ht2))
    rw [affineSpan_le]
    intro r hr
    rcases hr with hr | hr <;> rw [hr]
    · change a ∈ line[ℝ, p1, p2]
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-t1 / (t2 - t1), r2_ext ?_ ?_⟩
      · have h10 : p1 0 = (1 - t1) * a 0 + t1 * b 0 := by
          rw [← ht1]; simp [AffineMap.lineMap_apply_module]
        have h20 : p2 0 = (1 - t2) * a 0 + t2 * b 0 := by
          rw [← ht2]; simp [AffineMap.lineMap_apply_module]
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          h10, h20]
        field_simp [ht12]; ring
      · have h11 : p1 1 = (1 - t1) * a 1 + t1 * b 1 := by
          rw [← ht1]; simp [AffineMap.lineMap_apply_module]
        have h21 : p2 1 = (1 - t2) * a 1 + t2 * b 1 := by
          rw [← ht2]; simp [AffineMap.lineMap_apply_module]
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          h11, h21]
        field_simp [ht12]; ring
    · change b ∈ line[ℝ, p1, p2]
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - t1) / (t2 - t1), r2_ext ?_ ?_⟩
      · have h10 : p1 0 = (1 - t1) * a 0 + t1 * b 0 := by
          rw [← ht1]; simp [AffineMap.lineMap_apply_module]
        have h20 : p2 0 = (1 - t2) * a 0 + t2 * b 0 := by
          rw [← ht2]; simp [AffineMap.lineMap_apply_module]
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          h10, h20]
        field_simp [ht12]; ring
      · have h11 : p1 1 = (1 - t1) * a 1 + t1 * b 1 := by
          rw [← ht1]; simp [AffineMap.lineMap_apply_module]
        have h21 : p2 1 = (1 - t2) * a 1 + t2 * b 1 := by
          rw [← ht2]; simp [AffineMap.lineMap_apply_module]
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          h11, h21]
        field_simp [ht12]; ring

private lemma card_filter_mem_eq_four {S : Finset ℝ²} {M : AffineSubspace ℝ ℝ²}
    (hM : M ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ M)).card = 4 := by
  have hnc : ((M : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hM.2
  have hset : ((S.filter (fun p => p ∈ M) : Finset ℝ²) : Set ℝ²) =
      (M : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe]
    exact and_comm
  rw [← hset, Set.ncard_coe_finset] at hnc
  exact hnc

private lemma det_proj_scale (a0 b0 a1 b1 a2 b2 : ℝ)
    (hb0 : b0 ≠ 0) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) :
    (((a0 - 1) / b0 - (a1 - 1) / b1) * (a2 / b2 - a1 / b1) -
     ((a2 - 1) / b2 - (a1 - 1) / b1) * (a0 / b0 - a1 / b1)) *
    (b0 * b1 * b2) =
    (b0 - b1) * (a2 - a1) - (a0 - a1) * (b2 - b1) := by
  field_simp [hb0, hb1, hb2]
  ring

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2.H1 := by
  dsimp only [OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2.H1]
  intro K V hK hV W U F u v D h5 hu hv huv hUW hF hU
  let dx : ℝ := v 0 - u 0
  let dy : ℝ := v 1 - u 1
  let d2 : ℝ := dx ^ 2 + dy ^ 2
  have hd2_pos : 0 < d2 := by
    have hne : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h
      push Not at h
      exact huv (r2_ext (by linarith [h.1]) (by linarith [h.2]))
    rcases hne with h | h <;> positivity
  have hd2_ne : d2 ≠ 0 := hd2_pos.ne'
  let ξ : ℝ² → ℝ := fun p => ((p 0 - u 0) * dx + (p 1 - u 1) * dy) / d2
  let η : ℝ² → ℝ := fun p => (-(p 0 - u 0) * dy + (p 1 - u 1) * dx) / d2
  have hcoord0 : ∀ p : ℝ², p 0 = u 0 + ξ p * dx - η p * dy := by
    intro p; simp only [ξ, η]; field_simp [hd2_ne]; dsimp only [d2]; ring
  have hcoord1 : ∀ p : ℝ², p 1 = u 1 + ξ p * dy + η p * dx := by
    intro p; simp only [ξ, η]; field_simp [hd2_ne]; dsimp only [d2]; ring
  have hξu : ξ u = 0 := by simp [ξ]
  have hηu : η u = 0 := by simp [η]
  have hξv : ξ v = 1 := by
    have hnum : (v 0 - u 0) * dx + (v 1 - u 1) * dy = d2 := by dsimp only [dx, dy, d2]; ring
    dsimp only [ξ]; rw [hnum, div_self hd2_ne]
  have hηv : η v = 0 := by simp only [η, dx, dy]; ring
  have hlin_col : ∀ (A : Finset ℝ²) (a b c : ℝ), A ⊆ W → (a ≠ 0 ∨ b ≠ 0) →
      (∀ p ∈ A, a * ξ p + b * η p + c = 0) → A.card ≤ 4 := by
    intro A a b c hAW hab hzero
    apply card_le_four_of_collinear h5 hAW
    by_cases hAne : A.Nonempty
    · obtain ⟨p0, hp0⟩ := hAne
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      let w : ℝ² := !₂[-b * dx - a * dy, -b * dy + a * dx]
      refine ⟨p0, w, fun p hp => ?_⟩
      have hdiff : a * (ξ p - ξ p0) + b * (η p - η p0) = 0 := by linarith [hzero p0 hp0, hzero p hp]
      rcases hab with ha | hb
      · refine ⟨(η p - η p0) / a, r2_ext ?_ ?_⟩
        · simp only [w, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          have hξd : ξ p - ξ p0 = -(b / a) * (η p - η p0) := by field_simp [ha]; linarith
          rw [hcoord0 p, hcoord0 p0, show ξ p = ξ p0 - (b / a) * (η p - η p0) by linarith]
          field_simp [ha]; ring
        · simp only [w, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          have hξd : ξ p - ξ p0 = -(b / a) * (η p - η p0) := by field_simp [ha]; linarith
          rw [hcoord1 p, hcoord1 p0, show ξ p = ξ p0 - (b / a) * (η p - η p0) by linarith]
          field_simp [ha]; ring
      · refine ⟨-(ξ p - ξ p0) / b, r2_ext ?_ ?_⟩
        · simp only [w, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          have hηd : η p - η p0 = -(a / b) * (ξ p - ξ p0) := by field_simp [hb]; linarith
          rw [hcoord0 p, hcoord0 p0, show η p = η p0 - (a / b) * (ξ p - ξ p0) by linarith]
          field_simp [hb]; ring
        · simp only [w, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          have hηd : η p - η p0 = -(a / b) * (ξ p - ξ p0) := by field_simp [hb]; linarith
          rw [hcoord1 p, hcoord1 p0, show η p = η p0 - (a / b) * (ξ p - ξ p0) by linarith]
          field_simp [hb]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.coe_empty]
      exact collinear_empty ℝ ℝ²
  have hmem_line_iff : ∀ p1 p2 p : ℝ², p1 ≠ p2 →
      (p ∈ line[ℝ, p1, p2] ↔
        (ξ p - ξ p1) * (η p2 - η p1) = (η p - η p1) * (ξ p2 - ξ p1)) := by
    intro p1 p2 p h12
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      have h0 : AffineMap.lineMap p1 p2 t 0 = (1 - t) * p1 0 + t * p2 0 := by
        simp [AffineMap.lineMap_apply_module]
      have h1 : AffineMap.lineMap p1 p2 t 1 = (1 - t) * p1 1 + t * p2 1 := by
        simp [AffineMap.lineMap_apply_module]
      have hξt : ξ (AffineMap.lineMap p1 p2 t) = (1 - t) * ξ p1 + t * ξ p2 := by
        simp only [ξ, h0, h1]; field_simp [hd2_ne]; ring
      have hηt : η (AffineMap.lineMap p1 p2 t) = (1 - t) * η p1 + t * η p2 := by
        simp only [η, h0, h1]; field_simp [hd2_ne]; ring
      rw [hξt, hηt]; ring
    · intro hdet
      have hne : ξ p2 - ξ p1 ≠ 0 ∨ η p2 - η p1 ≠ 0 := by
        by_contra h
        push Not at h
        apply h12
        refine r2_ext ?_ ?_
        · rw [hcoord0 p1, hcoord0 p2, sub_eq_zero.mp h.1, sub_eq_zero.mp h.2]
        · rw [hcoord1 p1, hcoord1 p2, sub_eq_zero.mp h.1, sub_eq_zero.mp h.2]
      rcases hne with hx | hy
      · refine ⟨(ξ p - ξ p1) / (ξ p2 - ξ p1), r2_ext ?_ ?_⟩
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hcoord0 p, hcoord0 p1, hcoord0 p2]
          have hηeq : η p - η p1 = (ξ p - ξ p1) / (ξ p2 - ξ p1) * (η p2 - η p1) := by
            field_simp [hx]; linarith
          rw [show η p = η p1 + (ξ p - ξ p1) / (ξ p2 - ξ p1) * (η p2 - η p1) by linarith]
          field_simp [hx]; ring
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hcoord1 p, hcoord1 p1, hcoord1 p2]
          have hηeq : η p - η p1 = (ξ p - ξ p1) / (ξ p2 - ξ p1) * (η p2 - η p1) := by
            field_simp [hx]; linarith
          rw [show η p = η p1 + (ξ p - ξ p1) / (ξ p2 - ξ p1) * (η p2 - η p1) by linarith]
          field_simp [hx]; ring
      · refine ⟨(η p - η p1) / (η p2 - η p1), r2_ext ?_ ?_⟩
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hcoord0 p, hcoord0 p1, hcoord0 p2]
          have hξeq : ξ p - ξ p1 = (η p - η p1) / (η p2 - η p1) * (ξ p2 - ξ p1) := by
            field_simp [hy]; linarith
          rw [show ξ p = ξ p1 + (η p - η p1) / (η p2 - η p1) * (ξ p2 - ξ p1) by linarith]
          field_simp [hy]; ring
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hcoord1 p, hcoord1 p1, hcoord1 p2]
          have hξeq : ξ p - ξ p1 = (η p - η p1) / (η p2 - η p1) * (ξ p2 - ξ p1) := by
            field_simp [hy]; linarith
          rw [show ξ p = ξ p1 + (η p - η p1) / (η p2 - η p1) * (ξ p2 - ξ p1) by linarith]
          field_simp [hy]; ring
  let Φ : ℝ² → ℝ × ℝ := fun p => (ξ p / η p, (ξ p - 1) / η p)
  let W0 : Finset ℝ² := W.filter (fun p => η p = 0)
  let W' : Finset ℝ² := W.filter (fun p => η p ≠ 0)
  have hW0_le : W0.card ≤ 4 :=
    hlin_col W0 0 1 0 (Finset.filter_subset _ _) (Or.inr one_ne_zero)
      (fun p hp => by simp [(Finset.mem_filter.mp hp).2])
  have hΦ_inj : Set.InjOn Φ (W' : Set ℝ²) := by
    intro p hp q hq heq
    have hpη : η p ≠ 0 := (Finset.mem_filter.mp hp).2
    have hqη : η q ≠ 0 := (Finset.mem_filter.mp hq).2
    have h1 : ξ p / η p = ξ q / η q := congrArg Prod.fst heq
    have h2 : (ξ p - 1) / η p = (ξ q - 1) / η q := congrArg Prod.snd heq
    have hinv : 1 / η p = 1 / η q := by
      have hp1 : ξ p / η p - (ξ p - 1) / η p = 1 / η p := by field_simp [hpη]; ring
      have hq1 : ξ q / η q - (ξ q - 1) / η q = 1 / η q := by field_simp [hqη]; ring
      linarith
    have hηeq : η p = η q := inv_injective (by simpa using hinv)
    have hξeq : ξ p = ξ q := by rw [hηeq] at h1; exact (div_left_inj' hqη).mp h1
    exact r2_ext (by rw [hcoord0 p, hcoord0 q, hξeq, hηeq])
      (by rw [hcoord1 p, hcoord1 q, hξeq, hηeq])
  let P : Finset (ℝ × ℝ) := W'.image Φ
  have hP_le : P.card ≤ W.card := by
    rw [Finset.card_image_of_injOn hΦ_inj]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  let U' : Finset ℝ² := U.filter (fun p => η p ≠ 0)
  let T : Finset (ℝ × ℝ) := U'.image Φ
  have hU'_sub_W' : U' ⊆ W' := fun p hp =>
    Finset.mem_filter.mpr ⟨hUW (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hT_sub : T ⊆ P := Finset.image_subset_image hU'_sub_W'
  have hT_card : U.card ≤ T.card + 4 := by
    rw [Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr hU'_sub_W'))]
    have hsub : U ⊆ U' ∪ W0 := by
      intro p hp
      by_cases h0 : η p = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hUW hp, h0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
    calc U.card ≤ (U' ∪ W0).card := Finset.card_le_card hsub
      _ ≤ U'.card + W0.card := Finset.card_union_le _ _
      _ ≤ U'.card + 4 := Nat.add_le_add_left hW0_le _
  -- Caps <= 3 on columns/rows and <= 4 on affine lines
  have hcap3 : ∀ x : ℝ, (P.filter (fun p => p.1 = x)).card ≤ 3 ∧
      (P.filter (fun p => p.2 = x)).card ≤ 3 := by
    intro x
    constructor
    · let A := W'.filter (fun p => ξ p / η p = x)
      have himg : P.filter (fun p => p.1 = x) = A.image Φ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_image, P, A, Φ]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hqx⟩; exact ⟨p, ⟨hp, hqx⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hpx⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hpx⟩
      rw [himg, Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      have hu_not : u ∉ A := fun hm => (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2 hηu
      have hins : (insert u A).card ≤ 4 := by
        apply hlin_col (insert u A) 1 (-x) 0
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpA
          · exact hu
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).1
        · exact Or.inl one_ne_zero
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpA
          · rw [hξu, hηu]; ring
          · have hpη : η p ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).2
            have : ξ p = x * η p := (div_eq_iff hpη).mp (Finset.mem_filter.mp hpA).2
            linarith
      rw [Finset.card_insert_of_notMem hu_not] at hins
      change A.card ≤ 3; omega
    · let A := W'.filter (fun p => (ξ p - 1) / η p = x)
      have himg : P.filter (fun p => p.2 = x) = A.image Φ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_image, P, A, Φ]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hqx⟩; exact ⟨p, ⟨hp, hqx⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hpx⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hpx⟩
      rw [himg, Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      have hv_not : v ∉ A := fun hm => (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2 hηv
      have hins : (insert v A).card ≤ 4 := by
        apply hlin_col (insert v A) 1 (-x) (-1)
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpA
          · exact hv
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).1
        · exact Or.inl one_ne_zero
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpA
          · rw [hξv, hηv]; ring
          · have hpη : η p ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).2
            have : ξ p - 1 = x * η p := (div_eq_iff hpη).mp (Finset.mem_filter.mp hpA).2
            linarith
      rw [Finset.card_insert_of_notMem hv_not] at hins
      change A.card ≤ 3; omega
  have hcap4 : ∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4 := by
    intro l
    let A := W'.filter (fun p => (ξ p - 1) / η p = l.1 * (ξ p / η p) + l.2)
    have himg : P.filter (fun p => p.2 = l.1 * p.1 + l.2) = A.image Φ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_image, P, A, Φ]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hql⟩; exact ⟨p, ⟨hp, hql⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpl⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hpl⟩
    rw [himg, Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    by_cases hdeg : 1 - l.1 = 0 ∧ -l.2 = 0
    · have hempty : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hpA
        have hpη : η p ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).2
        have heq : (ξ p - 1) / η p = l.1 * (ξ p / η p) + l.2 := (Finset.mem_filter.mp hpA).2
        rw [show l.1 = 1 by linarith [hdeg.1], show l.2 = 0 by linarith [hdeg.2]] at heq
        field_simp [hpη] at heq; linarith
      change A.card ≤ 4
      rw [hempty]; simp
    · push Not at hdeg
      have hab : 1 - l.1 ≠ 0 ∨ -l.2 ≠ 0 := by
        by_cases h1 : 1 - l.1 = 0
        · exact Or.inr (hdeg h1)
        · exact Or.inl h1
      apply hlin_col A (1 - l.1) (-l.2) (-1)
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hab
      intro p hpA
      have hpη : η p ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpA).1).2
      have heq : (ξ p - 1) / η p = l.1 * (ξ p / η p) + l.2 := (Finset.mem_filter.mp hpA).2
      field_simp [hpη] at heq; linarith
  -- Affine parametrization of ξ and η along any line L in F
  have hline_affine : ∀ L ∈ F, ∀ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) →
      Function.Injective (fun i => q i 0) →
      ∃ A B C E : ℝ, ∀ i : Fin 4, ξ (q i) = A * q i 0 + B ∧ η (q i) = C * q i 0 + E := by
    intro L hLF q hq hqinj
    have hL4 := (hF L hLF).1
    have h01x : q 1 0 - q 0 0 ≠ 0 := sub_ne_zero.mpr (fun h => by
      have : (1 : Fin 4) = 0 := hqinj h; omega)
    have h01 : q 0 ≠ q 1 := fun h => h01x (by rw [h]; ring)
    have hLeq : L = line[ℝ, q 0, q 1] := by
      rcases hL4.1 with ⟨a', _, b', _, hab', rfl⟩
      exact (line_eq_of_two_mem hab' h01 (hq 0).2 (hq 1).2).symm
    let α : ℝ := (q 1 1 - q 0 1) / (q 1 0 - q 0 0)
    let β : ℝ := q 0 1 - α * q 0 0
    have hy_lin : ∀ i : Fin 4, q i 1 = α * q i 0 + β := by
      intro i
      have hiL : q i ∈ line[ℝ, q 0, q 1] := hLeq ▸ (hq i).2
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hiL
      have hx : q i 0 = (1 - t) * q 0 0 + t * q 1 0 := by
        rw [← ht]; simp [AffineMap.lineMap_apply_module]
      have hy : q i 1 = (1 - t) * q 0 1 + t * q 1 1 := by
        rw [← ht]; simp [AffineMap.lineMap_apply_module]
      dsimp only [α, β]
      rw [hx, hy]
      field_simp [h01x]; ring
    refine ⟨(dx + α * dy) / d2, (-u 0 * dx + (β - u 1) * dy) / d2,
      (-dy + α * dx) / d2, (u 0 * dy + (β - u 1) * dx) / d2, fun i => ?_⟩
    constructor
    · simp only [ξ, hy_lin i]; ring
    · simp only [η, hy_lin i]; ring
  -- Good lines in F disjoint from W0
  let Fgood : Finset (AffineSubspace ℝ ℝ²) := F.filter (fun M => ∀ w ∈ W0, w ∉ M)
  have hgood_line : ∀ M ∈ Fgood,
      ∃ l : ℝ × ℝ, (∀ p ∈ W', (p ∈ M ↔ (Φ p).2 = l.1 * (Φ p).1 + l.2)) ∧
        ∃ q : Fin 4 → ℝ × ℝ, (∀ i, q i ∈ P ∧ (q i).2 = l.1 * (q i).1 + l.2) ∧
          Function.Injective (fun i => (q i).1) ∧ K (fun i => (q i).1) := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hMF, hdisj⟩
    rcases hF M hMF with ⟨hM4, q, hqW, hqinj, hqK⟩
    have h01 : q 0 ≠ q 1 := fun h => by
      have : (0 : Fin 4) = 1 := hqinj (congrArg (fun p : ℝ² => p 0) h); omega
    have hMeq : M = line[ℝ, q 0, q 1] := by
      rcases hM4.1 with ⟨a', _, b', _, hab', rfl⟩
      exact (line_eq_of_two_mem hab' h01 (hqW 0).2 (hqW 1).2).symm
    have hqη : ∀ i : Fin 4, η (q i) ≠ 0 := fun i h0 =>
      hdisj (q i) (Finset.mem_filter.mpr ⟨(hqW i).1, h0⟩) (hqW i).2
    have hqW' : ∀ i : Fin 4, q i ∈ W' := fun i => Finset.mem_filter.mpr ⟨(hqW i).1, hqη i⟩
    have hx_ne : ∀ i j : Fin 4, i ≠ j → (Φ (q i)).1 ≠ (Φ (q j)).1 := by
      intro i j hij hxeq
      have hqiqj : q i ≠ q j := fun h => hij (hqinj (congrArg (fun p : ℝ² => p 0) h))
      have hMeq' : M = line[ℝ, q i, q j] := by
        rcases hM4.1 with ⟨a', _, b', _, hab', rfl⟩
        exact (line_eq_of_two_mem hab' hqiqj (hqW i).2 (hqW j).2).symm
      have hu_in : u ∈ M := by
        rw [hMeq', hmem_line_iff (q i) (q j) u hqiqj, hξu, hηu]
        dsimp only [Φ] at hxeq
        field_simp [hqη i, hqη j] at hxeq
        linarith
      exact hdisj u (Finset.mem_filter.mpr ⟨hu, hηu⟩) hu_in
    have hx01 : (Φ (q 1)).1 ≠ (Φ (q 0)).1 := hx_ne 1 0 (by decide)
    let sl : ℝ := ((Φ (q 1)).2 - (Φ (q 0)).2) / ((Φ (q 1)).1 - (Φ (q 0)).1)
    let ic : ℝ := (Φ (q 0)).2 - sl * (Φ (q 0)).1
    have hiff : ∀ p ∈ W', p ∈ M ↔ (Φ p).2 = sl * (Φ p).1 + ic := by
      intro p hpW'
      have hpη : η p ≠ 0 := (Finset.mem_filter.mp hpW').2
      rw [hMeq, hmem_line_iff (q 0) (q 1) p h01]
      have hsub_ne : (Φ (q 1)).1 - (Φ (q 0)).1 ≠ 0 := sub_ne_zero.mpr hx01
      have hdet_iff : (ξ p - ξ (q 0)) * (η (q 1) - η (q 0)) =
            (η p - η (q 0)) * (ξ (q 1) - ξ (q 0)) ↔
          ((Φ p).2 - (Φ (q 0)).2) * ((Φ (q 1)).1 - (Φ (q 0)).1) =
            ((Φ (q 1)).2 - (Φ (q 0)).2) * ((Φ p).1 - (Φ (q 0)).1) := by
        dsimp only [Φ]
        have hscale := det_proj_scale (ξ p) (η p) (ξ (q 0)) (η (q 0)) (ξ (q 1)) (η (q 1))
          hpη (hqη 0) (hqη 1)
        have hprod_ne : η p * η (q 0) * η (q 1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hpη (hqη 0)) (hqη 1)
        constructor
        · intro h
          have h0 : (((ξ p - 1) / η p - (ξ (q 0) - 1) / η (q 0)) * (ξ (q 1) / η (q 1) - ξ (q 0) / η (q 0)) -
             ((ξ (q 1) - 1) / η (q 1) - (ξ (q 0) - 1) / η (q 0)) * (ξ p / η p - ξ (q 0) / η (q 0))) *
            (η p * η (q 0) * η (q 1)) = 0 := by rw [hscale]; linarith
          linarith [(mul_eq_zero.mp h0).resolve_right hprod_ne]
        · intro h
          have h0 : (η p - η (q 0)) * (ξ (q 1) - ξ (q 0)) -
              (ξ p - ξ (q 0)) * (η (q 1) - η (q 0)) = 0 := by
            rw [← hscale, sub_eq_zero.mpr h, zero_mul]
          linarith
      rw [hdet_iff]
      dsimp only [sl, ic]
      constructor
      · intro h; field_simp [hsub_ne]; linarith
      · intro h; field_simp [hsub_ne] at h; linarith
    obtain ⟨A, B, C, E, hlin⟩ := hline_affine M hMF q hqW hqinj
    have hdet_ne : A * E - B * C ≠ 0 := by
      intro h0
      apply hx01
      dsimp only [Φ]
      rw [(hlin 0).1, (hlin 0).2, (hlin 1).1, (hlin 1).2]
      have h1 : C * q 0 0 + E ≠ 0 := (hlin 0).2 ▸ hqη 0
      have h2 : C * q 1 0 + E ≠ 0 := (hlin 1).2 ▸ hqη 1
      rw [div_eq_div_iff h2 h1]
      linear_combination (q 1 0 - q 0 0) * h0
    have hKΦ : K (fun i => (Φ (q i)).1) := by
      have heq : (fun i => (Φ (q i)).1) = fun i => (A * q i 0 + B) / (C * q i 0 + E) := by
        funext i; dsimp only [Φ]; rw [(hlin i).1, (hlin i).2]
      rw [heq]
      exact hK (fun i => q i 0) A B C E hdet_ne (fun i => (hlin i).2 ▸ hqη i) hqK
    refine ⟨(sl, ic), hiff, fun i => Φ (q i),
      fun i => ⟨Finset.mem_image.mpr ⟨q i, hqW' i, rfl⟩, (hiff (q i) (hqW' i)).mp (hqW i).2⟩,
      fun i j h => by by_contra hne; exact hx_ne i j hne h, hKΦ⟩
  let lineMap : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun M =>
    if hM : M ∈ Fgood then (hgood_line M hM).choose else (0, 0)
  let G : Finset (ℝ × ℝ) := Fgood.image lineMap
  have hlineMap_inj : Set.InjOn lineMap (Fgood : Set (AffineSubspace ℝ ℝ²)) := by
    intro M1 hM1 M2 hM2 heq
    have hM1' : M1 ∈ Fgood := Finset.mem_coe.mp hM1
    have hM2' : M2 ∈ Fgood := Finset.mem_coe.mp hM2
    have h1 := (hgood_line M1 hM1').choose_spec
    have h2 := (hgood_line M2 hM2').choose_spec
    have heq' : (hgood_line M1 hM1').choose = (hgood_line M2 hM2').choose := by
      simpa [lineMap, hM1', hM2'] using heq
    have hsame : ∀ p ∈ W', p ∈ M1 ↔ p ∈ M2 := fun p hpW' => by
      rw [h1.1 p hpW', heq', ← h2.1 p hpW']
    have hM14 : M1 ∈ linesWithPointsFor 4 (W : Set ℝ²) := (hF M1 (Finset.mem_filter.mp hM1').1).1
    have hM24 : M2 ∈ linesWithPointsFor 4 (W : Set ℝ²) := (hF M2 (Finset.mem_filter.mp hM2').1).1
    have hcard4 : (W.filter (fun p => p ∈ M1)).card = 4 := card_filter_mem_eq_four hM14
    obtain ⟨p1, hp1F, p2, hp2F, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < (W.filter (fun p => p ∈ M1)).card)
    have hp1W' : p1 ∈ W' := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1F).1,
      fun h0 => (Finset.mem_filter.mp hM1').2 p1
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1F).1, h0⟩) (Finset.mem_filter.mp hp1F).2⟩
    have hp2W' : p2 ∈ W' := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp2F).1,
      fun h0 => (Finset.mem_filter.mp hM1').2 p2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp2F).1, h0⟩) (Finset.mem_filter.mp hp2F).2⟩
    have hM1eq : M1 = line[ℝ, p1, p2] := by
      rcases hM14.1 with ⟨a', _, b', _, hab', rfl⟩
      exact (line_eq_of_two_mem hab' hp12 (Finset.mem_filter.mp hp1F).2 (Finset.mem_filter.mp hp2F).2).symm
    have hM2eq : M2 = line[ℝ, p1, p2] := by
      rcases hM24.1 with ⟨a', _, b', _, hab', rfl⟩
      exact (line_eq_of_two_mem hab' hp12
        ((hsame p1 hp1W').mp (Finset.mem_filter.mp hp1F).2)
        ((hsame p2 hp2W').mp (Finset.mem_filter.mp hp2F).2)).symm
    rw [hM1eq, hM2eq]
  refine ⟨P, G, T, hP_le, hT_card, hT_sub, hcap3, hcap4, ?_, ?_⟩
  · intro l hl
    rcases Finset.mem_image.mp hl with ⟨M, hM, rfl⟩
    simpa [lineMap, hM] using (hgood_line M hM).choose_spec.2
  · intro p hpT
    rcases Finset.mem_image.mp hpT with ⟨z, hzU', rfl⟩
    have hzU : z ∈ U := (Finset.mem_filter.mp hzU').1
    have hzW : z ∈ W := hUW hzU
    have hzη : η z ≠ 0 := (Finset.mem_filter.mp hzU').2
    have hzW' : z ∈ W' := Finset.mem_filter.mpr ⟨hzW, hzη⟩
    rcases hU z hzU with ⟨⟨Lu, hLuF, huLu, hzLu⟩, ⟨Lv, hLvF, hvLv, hzLv⟩, hDle⟩
    constructor
    · -- Construct y from Lu (through u and z) and x from Lv (through v and z)
      -- First: x from Lv (through v and z, pole at v)
      rcases hF Lv hLvF with ⟨hLv4, qv, hqvW, hqvinj, hqvK⟩
      have hqv_card : (Finset.univ.image qv).card = 4 := by
        rw [Finset.card_image_of_injective _ (fun i j h => hqvinj (congrArg (fun r : ℝ² => r 0) h)),
          Finset.card_fin]
      have hqv_eq : Finset.univ.image qv = W.filter (fun r => r ∈ Lv) := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr
          rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
          exact Finset.mem_filter.mpr (hqvW i)
        · rw [hqv_card, card_filter_mem_eq_four hLv4]
      have hv_mem_img : v ∈ Finset.univ.image qv := by
        rw [hqv_eq]; exact Finset.mem_filter.mpr ⟨hv, hvLv⟩
      obtain ⟨iv, _, hiv⟩ := Finset.mem_image.mp hv_mem_img
      have hz_mem_img_v : z ∈ Finset.univ.image qv := by
        rw [hqv_eq]; exact Finset.mem_filter.mpr ⟨hzW, hzLv⟩
      obtain ⟨izv, _, hizv⟩ := Finset.mem_image.mp hz_mem_img_v
      obtain ⟨Av, Bv, Cv, Ev, hlinv⟩ := hline_affine Lv hLvF qv hqvW hqvinj
      have hzv : z ≠ v := fun h => hzη (h ▸ hηv)
      have hLveq : Lv = line[ℝ, v, z] := by
        rcases hLv4.1 with ⟨a', _, b', _, hab', rfl⟩
        exact (line_eq_of_two_mem hab' hzv.symm hvLv hzLv).symm
      have hqvη_ne : ∀ i : Fin 4, i ≠ iv → η (qv i) ≠ 0 := by
        intro i hi h0
        have hiLv : qv i ∈ line[ℝ, v, z] := hLveq ▸ (hqvW i).2
        rw [hmem_line_iff v z (qv i) hzv.symm, hξv, hηv, h0] at hiLv
        have hξi : ξ (qv i) = 1 := by
          have : (ξ (qv i) - 1) * η z = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_right hzη]
        have hqveq : qv i = v := r2_ext (by rw [hcoord0 (qv i), hcoord0 v, hξi, h0, hξv, hηv])
          (by rw [hcoord1 (qv i), hcoord1 v, hξi, h0, hξv, hηv])
        exact hi (hqvinj (congrArg (fun r : ℝ² => r 0) (hqveq.trans hiv.symm)))
      have hqv_row : ∀ i : Fin 4, i ≠ iv → (Φ (qv i)).2 = (Φ z).2 := by
        intro i hi
        have hiLv : qv i ∈ line[ℝ, v, z] := hLveq ▸ (hqvW i).2
        rw [hmem_line_iff v z (qv i) hzv.symm, hξv, hηv] at hiLv
        dsimp only [Φ]
        field_simp [hqvη_ne i hi, hzη]; linarith
      have hdetv_ne : Av * Ev - Bv * Cv ≠ 0 := by
        have h1 : Av * qv iv 0 + Bv = 1 := by rw [← (hlinv iv).1, hiv, hξv]
        have h2 : Cv * qv iv 0 + Ev = 0 := by rw [← (hlinv iv).2, hiv, hηv]
        have hCv_ne : Cv ≠ 0 := by
          intro hC0
          have hE0 : Ev = 0 := by rw [hC0, zero_mul, zero_add] at h2; exact h2
          exact hzη (by rw [← hizv, (hlinv izv).2, hC0, hE0]; ring)
        have hcalc : Av * Ev - Bv * Cv = -Cv := by
          linear_combination Av * h2 - Cv * h1
        rw [hcalc]; exact neg_ne_zero.mpr hCv_ne
      obtain ⟨sv, hsv_inj, hsv_ne, hsvV⟩ := hV (fun i => qv i 0) hqvinj iv Av Bv Cv Ev hdetv_ne
        (by rw [← (hlinv iv).2, hiv, hηv]) (fun i hi => (hlinv i).2 ▸ hqvη_ne i hi) hqvK
      let x : Fin 3 → ℝ := fun i => (Φ (qv (sv i))).1
      have hxV : V x := by
        have heq : x = fun i => (Av * qv (sv i) 0 + Bv) / (Cv * qv (sv i) 0 + Ev) := by
          funext i; dsimp only [x, Φ]; rw [(hlinv (sv i)).1, (hlinv (sv i)).2]
        rw [heq]; exact hsvV
      have hxP : ∀ i : Fin 3, (x i, (Φ z).2) ∈ P := by
        intro i
        have hpair : (x i, (Φ z).2) = Φ (qv (sv i)) :=
          Prod.ext rfl (hqv_row (sv i) (hsv_ne i)).symm
        rw [hpair]
        exact Finset.mem_image.mpr ⟨qv (sv i),
          Finset.mem_filter.mpr ⟨(hqvW (sv i)).1, hqvη_ne (sv i) (hsv_ne i)⟩, rfl⟩
      have hzx : (Φ z).1 ∈ Set.range x := by
        have hizv_ne : izv ≠ iv := fun h => hzv (hizv.symm.trans (h ▸ hiv))
        have hcard3 : (Finset.univ.image sv).card = 3 := by
          rw [Finset.card_image_of_injective _ hsv_inj, Finset.card_fin]
        have hsub3 : Finset.univ.image sv = Finset.univ.erase iv := by
          apply Finset.eq_of_subset_of_card_le
          · intro j hj
            rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨hsv_ne i, Finset.mem_univ _⟩
          · rw [hcard3, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        have hmem : izv ∈ Finset.univ.image sv := by
          rw [hsub3]; exact Finset.mem_erase.mpr ⟨hizv_ne, Finset.mem_univ _⟩
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact ⟨i, by dsimp only [x]; rw [hi, hizv]⟩
      -- Second: y from Lu (through u and z, pole at u)
      rcases hF Lu hLuF with ⟨hLu4, qu, hquW, hquinj, hquK⟩
      have hqu_card : (Finset.univ.image qu).card = 4 := by
        rw [Finset.card_image_of_injective _ (fun i j h => hquinj (congrArg (fun r : ℝ² => r 0) h)),
          Finset.card_fin]
      have hqu_eq : Finset.univ.image qu = W.filter (fun r => r ∈ Lu) := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr
          rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
          exact Finset.mem_filter.mpr (hquW i)
        · rw [hqu_card, card_filter_mem_eq_four hLu4]
      have hu_mem_img : u ∈ Finset.univ.image qu := by
        rw [hqu_eq]; exact Finset.mem_filter.mpr ⟨hu, huLu⟩
      obtain ⟨iu, _, hiu⟩ := Finset.mem_image.mp hu_mem_img
      have hz_mem_img_u : z ∈ Finset.univ.image qu := by
        rw [hqu_eq]; exact Finset.mem_filter.mpr ⟨hzW, hzLu⟩
      obtain ⟨izu, _, hizu⟩ := Finset.mem_image.mp hz_mem_img_u
      obtain ⟨Au, Bu, Cu, Eu, hlinu⟩ := hline_affine Lu hLuF qu hquW hquinj
      have hzu : z ≠ u := fun h => hzη (h ▸ hηu)
      have hLueq : Lu = line[ℝ, u, z] := by
        rcases hLu4.1 with ⟨a', _, b', _, hab', rfl⟩
        exact (line_eq_of_two_mem hab' hzu.symm huLu hzLu).symm
      have hquη_ne : ∀ i : Fin 4, i ≠ iu → η (qu i) ≠ 0 := by
        intro i hi h0
        have hiLu : qu i ∈ line[ℝ, u, z] := hLueq ▸ (hquW i).2
        rw [hmem_line_iff u z (qu i) hzu.symm, hξu, hηu, h0] at hiLu
        have hξi : ξ (qu i) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hzη
        have hqueq : qu i = u := r2_ext (by rw [hcoord0 (qu i), hcoord0 u, hξi, h0, hξu, hηu]; ring)
          (by rw [hcoord1 (qu i), hcoord1 u, hξi, h0, hξu, hηu]; ring)
        exact hi (hquinj (congrArg (fun r : ℝ² => r 0) (hqueq.trans hiu.symm)))
      have hqu_col : ∀ i : Fin 4, i ≠ iu → (Φ (qu i)).1 = (Φ z).1 := by
        intro i hi
        have hiLu : qu i ∈ line[ℝ, u, z] := hLueq ▸ (hquW i).2
        rw [hmem_line_iff u z (qu i) hzu.symm, hξu, hηu] at hiLu
        dsimp only [Φ]
        field_simp [hquη_ne i hi, hzη]; linarith
      have hdetu_ne : Au * Eu - (Bu - 1) * Cu ≠ 0 := by
        have h1 : Au * qu iu 0 + Bu = 0 := by rw [← (hlinu iu).1, hiu, hξu]
        have h2 : Cu * qu iu 0 + Eu = 0 := by rw [← (hlinu iu).2, hiu, hηu]
        have hCu_ne : Cu ≠ 0 := by
          intro hC0
          have hE0 : Eu = 0 := by rw [hC0, zero_mul, zero_add] at h2; exact h2
          exact hzη (by rw [← hizu, (hlinu izu).2, hC0, hE0]; ring)
        have hcalc : Au * Eu - (Bu - 1) * Cu = Cu := by
          linear_combination Au * h2 - Cu * h1
        rw [hcalc]; exact hCu_ne
      obtain ⟨su, hsu_inj, hsu_ne, hsuV⟩ := hV (fun i => qu i 0) hquinj iu Au (Bu - 1) Cu Eu hdetu_ne
        (by rw [← (hlinu iu).2, hiu, hηu]) (fun i hi => (hlinu i).2 ▸ hquη_ne i hi) hquK
      let y : Fin 3 → ℝ := fun i => (Φ (qu (su i))).2
      have hyV : V y := by
        have heq : y = fun i => (Au * qu (su i) 0 + (Bu - 1)) / (Cu * qu (su i) 0 + Eu) := by
          funext i; dsimp only [y, Φ]; rw [(hlinu (su i)).1, (hlinu (su i)).2]; ring
        rw [heq]; exact hsuV
      have hyP : ∀ i : Fin 3, ((Φ z).1, y i) ∈ P := by
        intro i
        have hpair : ((Φ z).1, y i) = Φ (qu (su i)) :=
          Prod.ext (hqu_col (su i) (hsu_ne i)).symm rfl
        rw [hpair]
        exact Finset.mem_image.mpr ⟨qu (su i),
          Finset.mem_filter.mpr ⟨(hquW (su i)).1, hquη_ne (su i) (hsu_ne i)⟩, rfl⟩
      have hzy : (Φ z).2 ∈ Set.range y := by
        have hizu_ne : izu ≠ iu := fun h => hzu (hizu.symm.trans (h ▸ hiu))
        have hcard3 : (Finset.univ.image su).card = 3 := by
          rw [Finset.card_image_of_injective _ hsu_inj, Finset.card_fin]
        have hsub3 : Finset.univ.image su = Finset.univ.erase iu := by
          apply Finset.eq_of_subset_of_card_le
          · intro j hj
            rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨hsu_ne i, Finset.mem_univ _⟩
          · rw [hcard3, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        have hmem : izu ∈ Finset.univ.image su := by
          rw [hsub3]; exact Finset.mem_erase.mpr ⟨hizu_ne, Finset.mem_univ _⟩
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact ⟨i, by dsimp only [y]; rw [hi, hizu]⟩
      exact ⟨x, y, hxV, hyV, fun i => ⟨hxP i, hyP i⟩, hzx, hzy⟩
    · -- Degree bound: D <= (G.filter (J . (Φ z))).card + 4
      let Fz := F.filter (fun M => z ∈ M)
      let FzGood := Fz.filter (fun M => ∀ w ∈ W0, w ∉ M)
      let FzBad := Fz.filter (fun M => ∃ w ∈ W0, w ∈ M)
      have hFz_split : FzGood.card + FzBad.card = Fz.card := by
        have hd : Disjoint FzGood FzBad :=
          Finset.disjoint_filter.mpr fun _ _ h1 ⟨w, hw, hwM⟩ => h1 w hw hwM
        rw [← Finset.card_union_of_disjoint hd]
        congr 1; ext M
        simp only [FzGood, FzBad, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hex : ∃ w ∈ W0, w ∈ M
          · exact Or.inr ⟨h, hex⟩
          · push Not at hex; exact Or.inl ⟨h, hex⟩
      have hFzBad_le : FzBad.card ≤ 4 := by
        have hsub : FzBad ⊆ W0.image (fun w => line[ℝ, z, w]) := by
          intro M hM
          rcases Finset.mem_filter.mp hM with ⟨hMFz, w, hwW0, hwM⟩
          rcases Finset.mem_filter.mp hMFz with ⟨hMF, hzM⟩
          have hzw : z ≠ w := fun h => hzη (h ▸ (Finset.mem_filter.mp hwW0).2)
          have hMeq : line[ℝ, z, w] = M := by
            rcases (hF M hMF).1.1 with ⟨a', _, b', _, hab', rfl⟩
            exact line_eq_of_two_mem hab' hzw hzM hwM
          exact Finset.mem_image.mpr ⟨w, hwW0, hMeq⟩
        exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hW0_le
      have hFzGood_sub : FzGood ⊆ Fgood := fun M hM =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).1,
          (Finset.mem_filter.mp hM).2⟩
      have hFzGood_le : FzGood.card ≤ (G.filter (fun l => (Φ z).2 = l.1 * (Φ z).1 + l.2)).card := by
        have hsub : FzGood.image lineMap ⊆ G.filter (fun l => (Φ z).2 = l.1 * (Φ z).1 + l.2) := by
          intro l hl
          rcases Finset.mem_image.mp hl with ⟨M, hM, rfl⟩
          have hMFgood : M ∈ Fgood := hFzGood_sub hM
          have hzM : z ∈ M := (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨M, hMFgood, rfl⟩, ?_⟩
          have hspec := (hgood_line M hMFgood).choose_spec.1 z hzW'
          simpa [lineMap, hMFgood] using hspec.mp hzM
        rw [← Finset.card_image_of_injOn (hlineMap_inj.mono (Finset.coe_subset.mpr hFzGood_sub))]
        exact Finset.card_le_card hsub
      change D ≤ Fz.card at hDle
      omega
