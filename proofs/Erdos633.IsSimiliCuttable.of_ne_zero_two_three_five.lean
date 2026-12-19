import FormalConjectures.ErdosProblems.«633»

section
open Affine
open scoped EuclideanGeometry Similar NNReal

private noncomputable def hom (s : ℝ) (c : ℝ²) : ℝ² →ᵃ[ℝ] ℝ² :=
  ⟨fun x => s • x + c, s • LinearMap.id, fun p v => by change s • (v + p) + c = s • v + (s • p + c); rw [smul_add, add_assoc]⟩

private noncomputable def sTri (T : Triangle ℝ ℝ²) (s : ℝ) (hs : s ≠ 0) (a : Fin 3 → ℝ) : Triangle ℝ ℝ² :=
  T.map (hom s (∑ i, a i • T.points i)) fun _ _ h => smul_right_injective ℝ² hs (add_right_cancel h)

private lemma sTri_sim (T : Triangle ℝ ℝ²) {s : ℝ} (hs : s ≠ 0) (a : Fin 3 → ℝ) : (sTri T s hs a).points ∼ T.points :=
  ⟨⟨|s|, abs_nonneg s⟩, fun h => hs (abs_eq_zero.1 (congrArg NNReal.toReal h)), fun i j => by
    simp only [sTri, Simplex.map_points, Function.comp_apply, hom, AffineMap.coe_mk]
    rw [edist_dist, edist_dist, dist_add_right, dist_smul₀, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg s), ENNReal.ofReal_eq_coe_nnreal (abs_nonneg s)]; rfl⟩

private lemma sTri_comb (T : Triangle ℝ ℝ²) {s : ℝ} (hs : s ≠ 0) {a u : Fin 3 → ℝ} (ha : ∑ i, a i = 1 - s) (hu : ∑ i, u i = 1) :
    Finset.univ.affineCombination ℝ (sTri T s hs a).points u = Finset.univ.affineCombination ℝ T.points fun i => a i + s * u i := by
  have hw : ∑ i : Fin 3, (a i + s * u i) = 1 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha, hu]; ring
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [sTri, Simplex.map_points, Function.comp_apply, hom, AffineMap.coe_mk, smul_add, add_smul, Finset.sum_add_distrib, ← Finset.sum_smul, hu, one_smul, add_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

private lemma sTri_sub (T : Triangle ℝ ℝ²) {s : ℝ} (hs : s ≠ 0) {a : Fin 3 → ℝ} (ha : ∑ i, a i = 1 - s) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, 0 ≤ a i + s) :
    (sTri T s hs a).closedInterior ⊆ T.closedInterior ∧ (sTri T s hs a).interior ⊆ T.interior := by
  have hsum {u : Fin 3 → ℝ} (hu : ∑ i, u i = 1) : ∑ i, (a i + s * u i) = 1 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha, hu]; ring
  have hcv (i : Fin 3) (t : ℝ) : a i + s * t = (1 - t) * a i + t * (a i + s) := by ring
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, huI, rfl⟩
    have hnn (j) : 0 ≤ a j + s * u j := by rw [hcv]; exact add_nonneg (mul_nonneg (sub_nonneg.2 (huI j).2) (h0 j)) (mul_nonneg (huI j).1 (h1 j))
    have hs1 := hsum hu; rw [Fin.sum_univ_three] at hs1
    refine ⟨fun i => a i + s * u i, hsum hu, fun i => ⟨hnn i, ?_⟩, (sTri_comb T hs ha hu).symm⟩
    match i with | 0 => linarith [hnn 1, hnn 2] | 1 => linarith [hnn 0, hnn 2] | 2 => linarith [hnn 0, hnn 1]
  · rintro _ ⟨u, hu, huI, rfl⟩
    have hpos (j) : 0 < a j + s * u j := by
      rw [hcv]
      rcases (by by_contra h; push Not at h; exact hs (by linarith) : a j ≠ 0 ∨ a j + s ≠ 0) with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 (huI j).2) (lt_of_le_of_ne (h0 j) h.symm)) (mul_nonneg (huI j).1.le (h1 j))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (huI j).2.le) (h0 j)) (mul_pos (huI j).1 (lt_of_le_of_ne (h1 j) h.symm))
    have hs1 := hsum hu; rw [Fin.sum_univ_three] at hs1
    refine ⟨fun i => a i + s * u i, hsum hu, fun i => ⟨hpos i, ?_⟩, (sTri_comb T hs ha hu).symm⟩
    match i with | 0 => linarith [hpos 1, hpos 2] | 1 => linarith [hpos 0, hpos 2] | 2 => linarith [hpos 0, hpos 1]

private lemma mem_cl (T : Triangle ℝ ℝ²) {s : ℝ} (hs : s ≠ 0) {a w : Fin 3 → ℝ} (ha : ∑ i, a i = 1 - s) (hw : ∑ i, w i = 1) (h : ∀ i, 0 ≤ (w i - a i) / s) :
    Finset.univ.affineCombination ℝ T.points w ∈ (sTri T s hs a).closedInterior := by
  let u : Fin 3 → ℝ := fun i => (w i - a i) / s
  have hu : ∑ i, u i = 1 := by simp only [u, ← Finset.sum_div, Finset.sum_sub_distrib, hw, ha, sub_sub_cancel, div_self hs]
  have hu' := hu; rw [Fin.sum_univ_three] at hu'
  refine ⟨u, hu, fun i => ⟨h i, match i with | 0 => by linarith [h 1, h 2] | 1 => by linarith [h 0, h 2] | 2 => by linarith [h 0, h 1]⟩, ?_⟩
  rw [sTri_comb T hs ha hu]; congr 1; funext i; dsimp [u]; field_simp [hs]; ring

private def SCut (n : ℕ) (T : Triangle ℝ ℝ²) : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ², (∀ i, (Ts i).points ∼ T.points) ∧ (∀ i, (Ts i).interior ⊆ T.interior) ∧
    Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior) ∧ ⋃ i, (Ts i).closedInterior = T.closedInterior

private lemma sCut_even (m : ℕ) (hm : 2 ≤ m) (T : Triangle ℝ ℝ²) : SCut (2 * m) T := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmp : (0 : ℝ) < m := by positivity
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpt : 0 < ((m : ℝ) - 1) / m := div_pos (by linarith) hmp
  have hpu : 0 < (1 : ℝ) / m := div_pos one_pos hmp
  have hni : -(1 : ℝ) / m < 0 := div_neg_of_neg_of_pos (by norm_num) hmp
  have hst := hpt.ne'; have hsu := hpu.ne'; have hsi := hni.ne
  let v3 (x y z : ℝ) : Fin 3 → ℝ := ![x, y, z]
  let aT := v3 (1 / (m : ℝ)) 0 0
  let aU (j : ℕ) := v3 0 ((j : ℝ) / m) (((m : ℝ) - 1 - j) / m)
  let aI (j : ℕ) := v3 (1 / (m : ℝ)) (((j : ℝ) + 1) / m) (((m : ℝ) - 1 - j) / m)
  have haT : ∑ i, aT i = 1 - ((m : ℝ) - 1) / m := by rw [Fin.sum_univ_three]; dsimp [aT, v3]; field_simp [hm0]; ring
  have haU (j : ℕ) : ∑ i, aU j i = 1 - 1 / (m : ℝ) := by rw [Fin.sum_univ_three]; dsimp [aU, v3]; field_simp [hm0]; ring
  have haI (j : ℕ) : ∑ i, aI j i = 1 - -(1 : ℝ) / m := by rw [Fin.sum_univ_three]; dsimp [aI, v3]; field_simp [hm0]; ring
  let tile (i : Fin (2 * m)) : Triangle ℝ ℝ² :=
    if i.1 = 0 then sTri T (((m : ℝ) - 1) / m) hst aT
    else if i.1 ≤ m then sTri T (1 / m) hsu (aU (i.1 - 1))
    else sTri T (-1 / m) hsi (aI (i.1 - m - 1))
  have hsub (i) : (tile i).closedInterior ⊆ T.closedInterior ∧ (tile i).interior ⊆ T.interior := by
    have hs1 := hpt.le; dsimp only [tile]; split_ifs with h0 h1
    · refine sTri_sub T hst haT (fun k => ?_) (fun k => ?_) <;> (fin_cases k <;> dsimp [aT, v3] <;> positivity)
    · have hj : ((i.1 - 1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (show i.1 - 1 + 1 ≤ m by omega)
      refine sTri_sub T hsu (haU _) (fun k => ?_) (fun k => ?_) <;>
        (fin_cases k <;> dsimp [aU, v3] <;> first | positivity | exact div_nonneg (by linarith) hmp.le | rw [← add_div]; exact div_nonneg (by linarith) hmp.le)
    · have hj : ((i.1 - m - 1 : ℕ) : ℝ) + 2 ≤ m := by exact_mod_cast (show i.1 - m - 1 + 2 ≤ m by omega)
      refine sTri_sub T hsi (haI _) (fun k => ?_) (fun k => ?_) <;>
        (fin_cases k <;> dsimp [aI, v3] <;> first | positivity | exact div_nonneg (by linarith) hmp.le | rw [← add_div]; exact div_nonneg (by linarith) hmp.le)
  have ic {s : ℝ} (hs : s ≠ 0) {a : Fin 3 → ℝ} (ha : ∑ i, a i = 1 - s) {x : ℝ²} (hx : x ∈ (sTri T s hs a).interior) :
      ∃ w : Fin 3 → ℝ, ∑ i, w i = 1 ∧ (∀ i, 0 < (w i - a i) / s) ∧ Finset.univ.affineCombination ℝ T.points w = x := by
    obtain ⟨u, hu, huI, rfl⟩ := hx
    exact ⟨fun i => a i + s * u i, by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha, hu]; ring,
      fun i => by rw [show (a i + s * u i - a i) / s = u i by field_simp [hs]; ring]; exact (huI i).1, (sTri_comb T hs ha hu).symm⟩
  refine ⟨tile, fun i => by dsimp only [tile]; split_ifs <;> exact sTri_sim T _ _, fun i => (hsub i).2, fun i j hij => Set.disjoint_left.2 fun x hxi hxj => ?_, ?_⟩
  · have crd (k : Fin (2 * m)) (hx : x ∈ (tile k).interior) :
        ∃ w : Fin 3 → ℝ, ∑ r, w r = 1 ∧ Finset.univ.affineCombination ℝ T.points w = x ∧
          ((k.1 = 0 ∧ 1 / (m : ℝ) < w 0) ∨
           (0 < k.1 ∧ k.1 ≤ m ∧ 0 < w 0 ∧ ((k.1 - 1 : ℕ) : ℝ) / m < w 1 ∧ ((m : ℝ) - 1 - (k.1 - 1 : ℕ)) / m < w 2) ∨
           (m < k.1 ∧ w 0 < 1 / (m : ℝ) ∧ w 1 < (((k.1 - m - 1 : ℕ) : ℝ) + 1) / m ∧ w 2 < ((m : ℝ) - 1 - (k.1 - m - 1 : ℕ)) / m)) := by
      dsimp only [tile] at hx; split_ifs at hx with hk0 hk1
      · obtain ⟨w, hw, hp, hax⟩ := ic hst haT hx
        exact ⟨w, hw, hax, Or.inl ⟨hk0, by simpa [aT, v3] using sub_pos.1 ((div_pos_iff_of_pos_right hpt).1 (hp 0))⟩⟩
      · obtain ⟨w, hw, hp, hax⟩ := ic hsu (haU _) hx
        exact ⟨w, hw, hax, Or.inr (Or.inl ⟨by omega, hk1,
          by simpa [aU, v3] using sub_pos.1 ((div_pos_iff_of_pos_right hpu).1 (hp 0)),
          by simpa [aU, v3] using sub_pos.1 ((div_pos_iff_of_pos_right hpu).1 (hp 1)),
          by simpa [aU, v3] using sub_pos.1 ((div_pos_iff_of_pos_right hpu).1 (hp 2))⟩)⟩
      · obtain ⟨w, hw, hp, hax⟩ := ic hsi (haI _) hx
        have hlt (r) : w r < aI (k.1 - m - 1) r := by have h := mul_neg_of_pos_of_neg (hp r) hni; rw [div_mul_cancel₀ _ hsi] at h; linarith
        exact ⟨w, hw, hax, Or.inr (Or.inr ⟨by omega, hlt 0, hlt 1, hlt 2⟩)⟩
    obtain ⟨w, hw, hax, ci⟩ := crd i hxi; obtain ⟨w', hw', hax', cj⟩ := crd j hxj
    obtain rfl : w = w' := by simpa using T.independent.indicator_eq_of_affineCombination_eq Finset.univ Finset.univ w w' hw hw' (hax.trans hax'.symm)
    rw [Fin.sum_univ_three] at hw
    have hm1 (a b : ℝ) : a / (m : ℝ) < b ↔ a < (m : ℝ) * b := div_lt_iff₀' hmp
    have hm2 (a b : ℝ) : b < a / (m : ℝ) ↔ (m : ℝ) * b < a := lt_div_iff₀' hmp
    rcases ci with ⟨hi0, hw0⟩ | ⟨hi0, hi1, hw0, hw1, hw2⟩ | ⟨hi1, hw0, hw1, hw2⟩ <;>
    rcases cj with ⟨hj0, hw0'⟩ | ⟨hj0, hj1, hw0', hw1', hw2'⟩ | ⟨hj1, hw0', hw1', hw2'⟩
    · exact hij (Fin.ext (by omega))
    · rw [hm1] at hw0 hw1' hw2'; nlinarith
    · linarith
    · rw [hm1] at hw0' hw1 hw2; nlinarith
    · rw [hm1] at hw1 hw2 hw1' hw2'
      rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h => hij (Fin.ext h)) with hlt | hlt
      · have : ((i.1 - 1 : ℕ) : ℝ) + 1 ≤ ((j.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 - 1 + 1 ≤ j.1 - 1 by omega)
        nlinarith
      · have : ((j.1 - 1 : ℕ) : ℝ) + 1 ≤ ((i.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.1 - 1 + 1 ≤ i.1 - 1 by omega)
        nlinarith
    · rw [hm1] at hw1 hw2; rw [hm2] at hw1' hw2'
      by_cases hcmp : i.1 - 1 ≤ j.1 - m - 1
      · have : ((i.1 - 1 : ℕ) : ℝ) ≤ ((j.1 - m - 1 : ℕ) : ℝ) := by exact_mod_cast hcmp
        linarith
      · have : ((j.1 - m - 1 : ℕ) : ℝ) + 1 ≤ ((i.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.1 - m - 1 + 1 ≤ i.1 - 1 by omega)
        linarith
    · linarith
    · rw [hm1] at hw1' hw2'; rw [hm2] at hw1 hw2
      by_cases hcmp : j.1 - 1 ≤ i.1 - m - 1
      · have : ((j.1 - 1 : ℕ) : ℝ) ≤ ((i.1 - m - 1 : ℕ) : ℝ) := by exact_mod_cast hcmp
        linarith
      · have : ((i.1 - m - 1 : ℕ) : ℝ) + 1 ≤ ((j.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 - m - 1 + 1 ≤ j.1 - 1 by omega)
        linarith
    · rw [hm2] at hw0 hw1 hw2 hw1' hw2'
      rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h => hij (Fin.ext h)) with hlt | hlt
      · have : ((i.1 - m - 1 : ℕ) : ℝ) + 1 ≤ ((j.1 - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 - m - 1 + 1 ≤ j.1 - m - 1 by omega)
        nlinarith
      · have : ((j.1 - m - 1 : ℕ) : ℝ) + 1 ≤ ((i.1 - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.1 - m - 1 + 1 ≤ i.1 - m - 1 by omega)
        nlinarith
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i => (hsub i).1) ?_
    rintro _ ⟨w, hw, hwI, rfl⟩
    by_cases htop : 1 / (m : ℝ) ≤ w 0
    · refine Set.mem_iUnion.2 ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [tile]; simp only [↓reduceIte]
      refine mem_cl T hst haT hw fun k => div_nonneg ?_ hpt.le
      fin_cases k <;> dsimp [aT, v3] <;> linarith [(hwI 0).1, (hwI 1).1, (hwI 2).1]
    · push Not at htop
      let j : ℕ := min (m - 1) ⌊(m : ℝ) * w 1⌋₊
      have hj_le : (j : ℝ) ≤ (m : ℝ) * w 1 := (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hmp.le (hwI 1).1))
      by_cases hup : ((m : ℝ) - 1 - j) / m ≤ w 2
      · refine Set.mem_iUnion.2 ⟨⟨j + 1, by omega⟩, ?_⟩
        dsimp only [tile]; simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, show j + 1 ≤ m by omega, Nat.add_sub_cancel]
        refine mem_cl T hsu (haU j) hw fun k => div_nonneg ?_ hpu.le
        fin_cases k <;> dsimp [aU, v3]
        · linarith [(hwI 0).1]
        · rw [sub_nonneg, div_le_iff₀' hmp]; exact hj_le
        · linarith
      · push Not at hup
        have hj_lt' : j < m - 1 := by
          by_contra hge
          have hjr : (j : ℝ) = m - 1 := by rw [show j = m - 1 by omega, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [hjr] at hup
          have : ((m : ℝ) - 1 - ((m : ℝ) - 1)) / m = 0 := by ring
          linarith [(hwI 2).1]
        have hj_gt : (m : ℝ) * w 1 < (j : ℝ) + 1 := (show j = ⌊(m : ℝ) * w 1⌋₊ by omega) ▸ Nat.lt_floor_add_one _
        refine Set.mem_iUnion.2 ⟨⟨j + m + 1, by omega⟩, ?_⟩
        dsimp only [tile]; simp only [show j + m + 1 ≠ 0 by omega, show ¬ j + m + 1 ≤ m by omega, ↓reduceIte, show j + m + 1 - m - 1 = j by omega]
        refine mem_cl T hsi (haI j) hw fun k => div_nonneg_of_nonpos ?_ hni.le
        fin_cases k <;> dsimp [aI, v3]
        · linarith
        · rw [sub_nonpos, le_div_iff₀' hmp]; linarith
        · linarith

theorem OMA.solution : type_of% @Erdos633.IsSimiliCuttable.of_ne_zero_two_three_five := by
  intro n T hn0 hn2 hn3 hn5
  have toSim {m} (h : SCut m T) : Erdos633.IsSimiliCuttable m T := let ⟨Ts, hs, _, hd, hu⟩ := h; ⟨Ts, fun i j => (hs i).trans (hs j).symm, hd, hu⟩
  by_cases hn1 : n = 1
  · subst hn1; exact ⟨fun _ => T, fun _ _ => .refl _, fun i j h => (h (Subsingleton.elim i j)).elim, Set.iUnion_const _⟩
  by_cases hev : n % 2 = 0
  · rw [show n = 2 * (n / 2) by omega]; exact toSim (sCut_even (n / 2) (by omega) T)
  · rw [show n = 2 * ((n - 3) / 2) + 3 by omega]
    obtain ⟨Ts, hsim, hint, hdisj, hunion⟩ := sCut_even ((n - 3) / 2) (by omega) T
    obtain ⟨Us, hUsim, hUint, hUdisj, hUunion⟩ := sCut_even 2 le_rfl (Ts ⟨0, by omega⟩)
    let tile (i : Fin (2 * ((n - 3) / 2) + 3)) : Triangle ℝ ℝ² := if hi : i.1 < 4 then Us ⟨i.1, hi⟩ else Ts ⟨i.1 - 3, by omega⟩
    refine toSim ⟨tile, fun i => by dsimp only [tile]; split_ifs; exact (hUsim _).trans (hsim _); exact hsim _,
      fun i => by dsimp only [tile]; split_ifs; exact (hUint _).trans (hint _); exact hint _, fun i j hij => by
        dsimp only [tile]; split_ifs with hi hj
        · exact hUdisj fun e => hij (Fin.ext (congrArg (Fin.val (n := 4)) e))
        · exact (hdisj (show (⟨0, by omega⟩ : Fin _) ≠ ⟨j.1 - 3, by omega⟩ by intro e; have := congrArg Fin.val e; dsimp at this; omega)).mono_left (hUint _)
        · exact (hdisj (show (⟨i.1 - 3, by omega⟩ : Fin _) ≠ ⟨0, by omega⟩ by intro e; have := congrArg Fin.val e; dsimp at this; omega)).mono_right (hUint _)
        · exact hdisj fun e => hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)), ?_⟩
    rw [← hunion]; ext x; simp only [Set.mem_iUnion]; refine ⟨?_, ?_⟩
    · rintro ⟨i, hx⟩; dsimp only [tile] at hx; split_ifs at hx with hi
      · exact ⟨(⟨0, by omega⟩ : Fin _), by rw [← hUunion]; exact Set.mem_iUnion.2 ⟨⟨i.1, hi⟩, hx⟩⟩
      · exact ⟨⟨i.1 - 3, by omega⟩, hx⟩
    · rintro ⟨j, hx⟩
      by_cases hj : j.1 = 0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj, ← hUunion] at hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
        exact ⟨⟨k.1, by omega⟩, by dsimp only [tile]; simp only [k.2, ↓reduceDIte]; exact hk⟩
      · refine ⟨⟨j.1 + 3, by omega⟩, ?_⟩
        dsimp only [tile]; simp only [show ¬ j.1 + 3 < 4 by omega, ↓reduceDIte]
        rwa [show (⟨j.1 + 3 - 3, by omega⟩ : Fin (2 * ((n - 3) / 2))) = j from Fin.ext (by dsimp; omega)]

end
