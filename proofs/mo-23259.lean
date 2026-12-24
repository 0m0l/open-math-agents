import OMAStatements.S_mo_23259
import Mathlib

open OMA.S_mo_23259

private noncomputable def phiPos (z1 z2 x y : ℝ) : ℝ :=
  min x 0 + (z2 / z1) * max 0 (min x (z1 * y)) +
    ((1 - z2) / (1 - z1)) * (max (z1 * y) (min x y) - z1 * y) + (max x y - y)

private noncomputable def phi (z1 z2 x y : ℝ) : ℝ :=
  if 0 ≤ y then phiPos z1 z2 x y else -phiPos z1 z2 (-x) (-y)

private lemma phiPos_zero_y (z1 z2 x : ℝ) : phiPos z1 z2 x 0 = x := by
  unfold phiPos
  simp only [mul_zero, sub_zero]
  have h1 : max 0 (min x 0) = 0 := max_eq_left (min_le_right x 0)
  rw [h1]
  have h3 : min x 0 + max x 0 = x := by linarith [min_add_max x 0]
  linarith

private lemma phiPos_self (z x y : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (hy : 0 ≤ y) :
    phiPos z z x y = x := by
  unfold phiPos
  have h1 : z / z = 1 := div_self hz0.ne'
  have h2 : (1 - z) / (1 - z) = 1 := div_self (by linarith)
  rw [h1, h2, one_mul, one_mul]
  have hzy0 : 0 ≤ z * y := by nlinarith
  have hzy1 : z * y ≤ y := by nlinarith
  by_cases hx0 : x ≤ 0
  · rw [min_eq_left hx0, min_eq_left (le_trans hx0 hzy0), min_eq_left (le_trans hx0 hy),
      max_eq_left hx0, max_eq_left (le_trans hx0 hzy0), max_eq_right (le_trans hx0 hy)]
    ring
  · push Not at hx0
    by_cases hx1 : x ≤ z * y
    · rw [min_eq_right hx0.le, min_eq_left hx1, min_eq_left (le_trans hx1 hzy1),
        max_eq_right hx0.le, max_eq_left hx1, max_eq_right (le_trans hx1 hzy1)]
      ring
    · push Not at hx1
      by_cases hx2 : x ≤ y
      · rw [min_eq_right hx0.le, min_eq_right hx1.le, min_eq_left hx2,
          max_eq_right hzy0, max_eq_right hx1.le, max_eq_right hx2]
        ring
      · push Not at hx2
        rw [min_eq_right hx0.le, min_eq_right (le_trans hzy1 hx2.le), min_eq_right hx2.le,
          max_eq_right hzy0, max_eq_right hzy1, max_eq_left hx2.le]
        ring

private lemma phiPos_inv (z1 z2 x y : ℝ)
    (hz10 : 0 < z1) (hz11 : z1 < 1) (hz20 : 0 < z2) (hz21 : z2 < 1) (hy : 0 ≤ y) :
    phiPos z2 z1 (phiPos z1 z2 x y) y = x := by
  have hz1_ne : z1 ≠ 0 := hz10.ne'
  have hz2_ne : z2 ≠ 0 := hz20.ne'
  have h1z1_pos : 0 < 1 - z1 := by linarith
  have h1z2_pos : 0 < 1 - z2 := by linarith
  have h1z1_ne : 1 - z1 ≠ 0 := h1z1_pos.ne'
  have h1z2_ne : 1 - z2 ≠ 0 := h1z2_pos.ne'
  have hzy10 : 0 ≤ z1 * y := by nlinarith
  have hzy11 : z1 * y ≤ y := by nlinarith
  have hzy20 : 0 ≤ z2 * y := by nlinarith
  have hzy21 : z2 * y ≤ y := by nlinarith
  by_cases hx0 : x ≤ 0
  · have hv : phiPos z1 z2 x y = x := by
      unfold phiPos
      rw [min_eq_left hx0, min_eq_left (le_trans hx0 hzy10), min_eq_left (le_trans hx0 hy),
        max_eq_left hx0, max_eq_left (le_trans hx0 hzy10), max_eq_right (le_trans hx0 hy)]
      ring
    rw [hv]; unfold phiPos
    rw [min_eq_left hx0, min_eq_left (le_trans hx0 hzy20), min_eq_left (le_trans hx0 hy),
      max_eq_left hx0, max_eq_left (le_trans hx0 hzy20), max_eq_right (le_trans hx0 hy)]
    ring
  · push Not at hx0
    by_cases hx1 : x ≤ z1 * y
    · have hv : phiPos z1 z2 x y = (z2 / z1) * x := by
        unfold phiPos
        rw [min_eq_right hx0.le, min_eq_left hx1, min_eq_left (le_trans hx1 hzy11),
          max_eq_right hx0.le, max_eq_left hx1, max_eq_right (le_trans hx1 hzy11)]
        ring
      have hv0 : 0 ≤ (z2 / z1) * x := mul_nonneg (div_pos hz20 hz10).le hx0.le
      have hv1 : (z2 / z1) * x ≤ z2 * y := calc
        (z2 / z1) * x ≤ (z2 / z1) * (z1 * y) :=
          mul_le_mul_of_nonneg_left hx1 (div_pos hz20 hz10).le
        _ = z2 * y := by field_simp [hz1_ne]
      rw [hv]; unfold phiPos
      rw [min_eq_right hv0, min_eq_left hv1, min_eq_left (le_trans hv1 hzy21),
        max_eq_right hv0, max_eq_left hv1, max_eq_right (le_trans hv1 hzy21)]
      field_simp [hz1_ne, hz2_ne]; ring
    · push Not at hx1
      by_cases hx2 : x ≤ y
      · have hv : phiPos z1 z2 x y =
            z2 * y + ((1 - z2) / (1 - z1)) * (x - z1 * y) := by
          unfold phiPos
          rw [min_eq_right hx0.le, min_eq_right hx1.le, min_eq_left hx2,
            max_eq_right hzy10, max_eq_right hx1.le, max_eq_right hx2]
          field_simp [hz1_ne]; ring
        have hslope_pos : 0 < (1 - z2) / (1 - z1) := div_pos h1z2_pos h1z1_pos
        have hv1 : z2 * y ≤ z2 * y + ((1 - z2) / (1 - z1)) * (x - z1 * y) := by
          linarith [mul_nonneg hslope_pos.le (sub_nonneg.mpr hx1.le)]
        have hv2 : z2 * y + ((1 - z2) / (1 - z1)) * (x - z1 * y) ≤ y := by
          have : ((1 - z2) / (1 - z1)) * (x - z1 * y) ≤ ((1 - z2) / (1 - z1)) * (y - z1 * y) :=
            mul_le_mul_of_nonneg_left (by linarith) hslope_pos.le
          have htop : ((1 - z2) / (1 - z1)) * (y - z1 * y) = (1 - z2) * y := by
            have : y - z1 * y = (1 - z1) * y := by ring
            rw [this]; field_simp [h1z1_ne]
          linarith
        rw [hv]; unfold phiPos
        rw [min_eq_right (le_trans hzy20 hv1), min_eq_right hv1, min_eq_left hv2,
          max_eq_right hzy20, max_eq_right hv1, max_eq_right hv2]
        field_simp [hz2_ne, h1z1_ne, h1z2_ne]; ring
      · push Not at hx2
        have hv : phiPos z1 z2 x y = x := by
          unfold phiPos
          rw [min_eq_right hx0.le, min_eq_right (le_trans hzy11 hx2.le), min_eq_right hx2.le,
            max_eq_right hzy10, max_eq_right hzy11, max_eq_left hx2.le]
          field_simp [hz1_ne, h1z1_ne]; ring
        rw [hv]; unfold phiPos
        rw [min_eq_right hx0.le, min_eq_right (le_trans hzy21 hx2.le), min_eq_right hx2.le,
          max_eq_right hzy20, max_eq_right hzy21, max_eq_left hx2.le]
        field_simp [hz2_ne, h1z2_ne]; ring

private lemma phiPos_eq_zero_iff (z1 z2 x y : ℝ)
    (hz10 : 0 < z1) (hz11 : z1 < 1) (hz20 : 0 < z2) (hz21 : z2 < 1) (hy : 0 ≤ y) :
    phiPos z1 z2 x y = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hinv := phiPos_inv z1 z2 x y hz10 hz11 hz20 hz21 hy
    rw [h] at hinv
    have h0 : phiPos z2 z1 0 y = 0 := by
      unfold phiPos
      have hzy : 0 ≤ z2 * y := by nlinarith
      rw [min_self, min_eq_left hzy, min_eq_left hy, max_self, max_eq_left hzy, max_eq_right hy]
      ring
    linarith
  · rintro rfl
    unfold phiPos
    have hzy : 0 ≤ z1 * y := by nlinarith
    rw [min_self, min_eq_left hzy, min_eq_left hy, max_self, max_eq_left hzy, max_eq_right hy]
    ring

private lemma phiPos_eq_y_iff (z1 z2 x y : ℝ)
    (hz10 : 0 < z1) (hz11 : z1 < 1) (hz20 : 0 < z2) (hz21 : z2 < 1) (hy : 0 ≤ y) :
    phiPos z1 z2 x y = y ↔ x = y := by
  have hy_val : ∀ a b : ℝ, 0 < a → a < 1 → phiPos a b y y = y := fun a b ha0 ha1 => by
    unfold phiPos
    have hay0 : 0 ≤ a * y := by nlinarith
    have hay1 : a * y ≤ y := by nlinarith
    rw [min_eq_right hy, min_eq_right hay1, min_self, max_eq_right hay0, max_eq_right hay1, max_self]
    have ha_ne : a ≠ 0 := ha0.ne'
    have h1a_ne : 1 - a ≠ 0 := by linarith
    field_simp [ha_ne, h1a_ne]; ring
  constructor
  · intro h
    have hinv := phiPos_inv z1 z2 x y hz10 hz11 hz20 hz21 hy
    rw [h, hy_val z2 z1 hz20 hz21] at hinv; exact hinv.symm
  · rintro rfl; exact hy_val z1 z2 hz10 hz11

private lemma phiPos_eq_zy_iff (z1 z2 x y : ℝ)
    (hz10 : 0 < z1) (hz11 : z1 < 1) (hz20 : 0 < z2) (hz21 : z2 < 1) (hy : 0 ≤ y) :
    phiPos z1 z2 x y = z2 * y ↔ x = z1 * y := by
  have hz_val : ∀ a b : ℝ, 0 < a → a < 1 → phiPos a b (a * y) y = b * y := fun a b ha0 ha1 => by
    unfold phiPos
    have hay0 : 0 ≤ a * y := by nlinarith
    have hay1 : a * y ≤ y := by nlinarith
    rw [min_eq_right hay0, min_self, min_eq_left hay1, max_eq_right hay0, max_self, max_eq_right hay1]
    have ha_ne : a ≠ 0 := ha0.ne'
    field_simp [ha_ne]; ring
  constructor
  · intro h
    have hinv := phiPos_inv z1 z2 x y hz10 hz11 hz20 hz21 hy
    rw [h, hz_val z2 z1 hz20 hz21] at hinv; exact hinv.symm
  · rintro rfl; exact hz_val z1 z2 hz10 hz11

private lemma continuousOn_phiPos_left (z1 : ℝ) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => phiPos z1 q.1 q.2.1 q.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  unfold phiPos
  fun_prop

private lemma continuousOn_phiPos_right (z2 : ℝ) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => phiPos q.1 z2 q.2.1 q.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  unfold phiPos
  have hc_fst : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.1) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) :=
    continuousOn_fst
  have hc_x : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.2.1) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) :=
    (by fun_prop : Continuous (fun q : ℝ × (ℝ × ℝ) => q.2.1)).continuousOn
  have hc_y : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.2.2) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) :=
    (by fun_prop : Continuous (fun q : ℝ × (ℝ × ℝ) => q.2.2)).continuousOn
  have hc_zy := hc_fst.mul hc_y
  have hc1 := hc_x.inf (continuousOn_const (c := (0 : ℝ)))
  have hc2 := ((continuousOn_const (c := z2)).div hc_fst (fun q hq => hq.1.1.ne')).mul
    ((continuousOn_const (c := (0 : ℝ))).sup (hc_x.inf hc_zy))
  have hc3 := ((continuousOn_const (c := 1 - z2)).div ((continuousOn_const (c := (1 : ℝ))).sub hc_fst)
    (fun q hq => by change 1 - q.1 ≠ 0; linarith [hq.1.2])).mul ((hc_zy.sup (hc_x.inf hc_y)).sub hc_zy)
  have hc4 := (hc_x.sup hc_y).sub hc_y
  exact ((hc1.add hc2).add hc3).add hc4

private lemma continuousOn_glue_y {f : ℝ × (ℝ × ℝ) → ℝ × ℝ → ℝ} {S : Set (ℝ × (ℝ × ℝ))}
    (hS : ∀ q ∈ S, (q.1, (-q.2.1, -q.2.2)) ∈ S)
    (hf : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f q q.2) S)
    (hf0 : ∀ q ∈ S, q.2.2 = 0 → f q q.2 = q.2.1) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => if 0 ≤ q.2.2 then f q q.2 else -f (q.1, (-q.2.1, -q.2.2)) (-q.2.1, -q.2.2)) S := by
  let g : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    if 0 ≤ q.2.2 then f q q.2 else -f (q.1, (-q.2.1, -q.2.2)) (-q.2.1, -q.2.2)
  have hS1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f q q.2) (S ∩ { q | 0 ≤ q.2.2 }) :=
    hf.mono Set.inter_subset_left
  have hS2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => -f (q.1, (-q.2.1, -q.2.2)) (-q.2.1, -q.2.2))
      (S ∩ { q | q.2.2 ≤ 0 }) := by
    refine ContinuousOn.neg ?_
    exact hf.comp (by fun_prop : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (q.1, (-q.2.1, -q.2.2))) _)
      (fun q hq => hS q hq.1)
  intro q hq
  by_cases hy : 0 ≤ q.2.2
  · by_cases hy0 : q.2.2 = 0
    · have hU : ContinuousWithinAt g (S ∩ { p | 0 ≤ p.2.2 }) q :=
        (hS1 q ⟨hq, hy⟩).congr (fun p hp => by change (if 0 ≤ p.2.2 then f p p.2 else _) = f p p.2; exact if_pos hp.2) (by change (if 0 ≤ q.2.2 then f q q.2 else _) = f q q.2; exact if_pos hy)
      have hL : ContinuousWithinAt g (S ∩ { p | p.2.2 ≤ 0 }) q :=
        (hS2 q ⟨hq, hy0.le⟩).congr (fun p hp => by
          change (if 0 ≤ p.2.2 then f p p.2 else -f (p.1, (-p.2.1, -p.2.2)) (-p.2.1, -p.2.2)) = _
          by_cases hpy : 0 ≤ p.2.2
          · have hpy0 : p.2.2 = 0 := le_antisymm hp.2 hpy
            rw [if_pos hpy, hf0 p hp.1 hpy0]
            have hneg0 : (p.1, (-p.2.1, -p.2.2)).2.2 = 0 := by simp [hpy0]
            rw [hf0 _ (hS p hp.1) hneg0]; simp
          · rw [if_neg hpy]) (by
          change (if 0 ≤ q.2.2 then f q q.2 else -f (q.1, (-q.2.1, -q.2.2)) (-q.2.1, -q.2.2)) = _
          rw [if_pos hy, hf0 q hq hy0]
          have hneg0 : (q.1, (-q.2.1, -q.2.2)).2.2 = 0 := by simp [hy0]
          rw [hf0 _ (hS q hq) hneg0]; simp)
      have hunion : S ⊆ (S ∩ { p | 0 ≤ p.2.2 }) ∪ (S ∩ { p | p.2.2 ≤ 0 }) := fun p hp =>
        (le_total 0 p.2.2).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)
      exact (hU.union hL).mono hunion
    · have hy_pos : 0 < q.2.2 := lt_of_le_of_ne hy (Ne.symm hy0)
      have hmem : { p : ℝ × (ℝ × ℝ) | 0 < p.2.2 } ∈ nhds q :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds hy_pos
      have hS1' : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => f q q.2) S q := hf q hq
      exact hS1'.congr_of_eventuallyEq
        (Filter.mem_of_superset (nhdsWithin_le_nhds hmem) (fun p (hp : 0 < p.2.2) => by
          change (if 0 ≤ p.2.2 then _ else _) = _; rw [if_pos hp.le]))
        (by exact if_pos hy)
  · push Not at hy
    have hmem : { p : ℝ × (ℝ × ℝ) | p.2.2 < 0 } ∈ nhds q :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hy
    have hS2' : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => -f (q.1, (-q.2.1, -q.2.2)) (-q.2.1, -q.2.2)) S q :=
      ((hf.comp (by fun_prop : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (q.1, (-q.2.1, -q.2.2))) _)
        (fun p hp => hS p hp)).neg) q hq
    exact hS2'.congr_of_eventuallyEq
      (Filter.mem_of_superset (nhdsWithin_le_nhds hmem) (fun p (hp : p.2.2 < 0) => by
        change (if 0 ≤ p.2.2 then _ else _) = _; rw [if_neg (not_le.mpr hp)]))
      (by exact if_neg (not_le.mpr hy))

private lemma line_smul (z t : ℝ) (i : Fin 4) {p : ℝ × ℝ} (hp : p ∈ line z i) :
    t • p ∈ line z i := by
  fin_cases i <;> simp only [line, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp ⊢
  · rw [hp, mul_zero]
  · rw [hp, mul_zero]
  · exact congr_arg (t * ·) hp
  · rw [hp]; ring

private lemma fourLines_smul (z t : ℝ) {p : ℝ × ℝ} (hp : p ∈ fourLines z) :
    t • p ∈ fourLines z := by
  rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, line_smul z t i hi⟩

private lemma isClosed_line (z : ℝ) (i : Fin 4) : IsClosed (line z i) := by
  fin_cases i
  · exact isClosed_eq continuous_fst continuous_const
  · exact isClosed_eq continuous_snd continuous_const
  · exact isClosed_eq continuous_fst continuous_snd
  · exact isClosed_eq continuous_fst (continuous_const.mul continuous_snd)

private lemma isClosed_fourLines (z : ℝ) : IsClosed (fourLines z) :=
  isClosed_iUnion_of_finite (isClosed_line z)

private lemma fderiv_maps_set {φ : ℝ × ℝ → ℝ × ℝ} {S1 S2 : Set (ℝ × ℝ)}
    (h0 : φ (0, 0) = (0, 0)) (hd : DifferentiableAt ℝ φ (0, 0))
    (hS1_smul : ∀ t : ℝ, ∀ p ∈ S1, t • p ∈ S1)
    (hS2_smul : ∀ t : ℝ, ∀ p ∈ S2, t • p ∈ S2)
    (hS2_closed : IsClosed S2)
    (hmap : ∃ r : ℝ, 0 < r ∧ ∀ p ∈ S1, ‖p‖ < r → φ p ∈ S2) :
    ∀ v ∈ S1, fderiv ℝ φ (0, 0) v ∈ S2 := by
  rcases hmap with ⟨r, hr, hmap⟩
  intro v hv
  have hline : HasDerivAt (fun t : ℝ => φ (t • v)) (fderiv ℝ φ (0, 0) v) 0 := by
    have hf : HasFDerivAt φ (fderiv ℝ φ (0, 0)) ((0 : ℝ) • v) := by
      rw [zero_smul]; exact hd.hasFDerivAt
    have hg : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact hf.comp_hasDerivAt 0 hg
  have htend : Filter.Tendsto (fun t : ℝ => t⁻¹ • (φ (t • v) - φ (0, 0)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (fderiv ℝ φ (0, 0) v)) := by
    have hslope := hline.tendsto_slope_zero_right
    have heq : (fun t : ℝ => t⁻¹ • (φ (t • v) - φ (0, 0))) =
        (fun t : ℝ => t⁻¹ • (φ ((0 + t) • v) - φ ((0 : ℝ) • v))) := by
      funext t; rw [zero_add, zero_smul]; rfl
    rw [heq]; exact hslope
  have hev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • (φ (t • v) - φ (0, 0)) ∈ S2 := by
    have hball : Set.Iio (r / (‖v‖ + 1)) ∩ Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hr (by positivity))))
        self_mem_nhdsWithin
    refine Filter.mem_of_superset hball ?_
    rintro t ⟨htr, ht0⟩
    have hnorm : ‖t • v‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (Set.mem_Ioi.mp ht0).le]
      have h1 : t * (‖v‖ + 1) < r := (lt_div_iff₀ (by positivity)).mp (Set.mem_Iio.mp htr)
      nlinarith [Set.mem_Ioi.mp ht0]
    have hφ : φ (t • v) ∈ S2 := hmap (t • v) (hS1_smul t v hv) hnorm
    show t⁻¹ • (φ (t • v) - φ (0, 0)) ∈ S2
    rw [h0]
    have hsub : φ (t • v) - (0, 0) = φ (t • v) := Prod.ext (sub_zero _) (sub_zero _)
    rw [hsub]; exact hS2_smul t⁻¹ _ hφ
  exact hS2_closed.mem_of_tendsto htend hev

private def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

private lemma det2_linear (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) :
    det2 (L u) (L v) = det2 (L (1, 0)) (L (0, 1)) * det2 u v := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hu, hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma det2_lin_ne_zero {L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ} (hinj : Function.Injective L) :
    det2 (L (1, 0)) (L (0, 1)) ≠ 0 := by
  intro hd
  set e1 := L (1, 0)
  set e2 := L (0, 1)
  have he1 : e1 ≠ 0 := fun h => by
    have := hinj (h.trans (map_zero L).symm); simp at this
  have hrel : e2.1 • e1 - e1.1 • e2 = 0 ∧ e2.2 • e1 - e1.2 • e2 = 0 := by
    unfold det2 at hd; constructor <;> ext <;> simp <;> linarith
  by_cases h1 : e1.1 ≠ 0
  · have : L (e2.1 • ((1 : ℝ), (0 : ℝ)) - e1.1 • ((0 : ℝ), (1 : ℝ))) = 0 := by
      rw [map_sub, map_smul, map_smul]; exact hrel.1
    have := hinj (this.trans (map_zero L).symm)
    have h2 : e1.1 = 0 := by have := congr_arg Prod.snd this; simp at this; exact this
    exact h1 h2
  · push Not at h1
    have h2 : e1.2 ≠ 0 := fun h2z => he1 (Prod.ext h1 h2z)
    have : L (e2.2 • ((1 : ℝ), (0 : ℝ)) - e1.2 • ((0 : ℝ), (1 : ℝ))) = 0 := by
      rw [map_sub, map_smul, map_smul]; exact hrel.2
    have := hinj (this.trans (map_zero L).symm)
    have h2' : e1.2 = 0 := by have := congr_arg Prod.snd this; simp at this; exact this
    exact h2 h2'

private def vec (z : ℝ) : Fin 4 → ℝ × ℝ
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (z, 1)

private lemma vec_mem_line (z : ℝ) (i : Fin 4) : vec z i ∈ line z i := by
  fin_cases i <;> simp [vec, line]

private lemma mem_line_iff_smul (z : ℝ) (i : Fin 4) (p : ℝ × ℝ) :
    p ∈ line z i ↔ ∃ c : ℝ, p = c • vec z i := by
  fin_cases i
  · constructor
    · intro h; refine ⟨p.2, Prod.ext ?_ ?_⟩ <;> simp [vec]; exact h
    · rintro ⟨c, rfl⟩; simp [vec, line]
  · constructor
    · intro h; refine ⟨p.1, Prod.ext ?_ ?_⟩ <;> simp [vec]; exact h
    · rintro ⟨c, rfl⟩; simp [vec, line]
  · constructor
    · intro h; refine ⟨p.1, Prod.ext ?_ ?_⟩ <;> simp [vec]; exact h.symm
    · rintro ⟨c, rfl⟩; simp [vec, line]
  · constructor
    · intro h; refine ⟨p.2, Prod.ext ?_ ?_⟩ <;> simp [vec]; rw [mul_comm]; exact h
    · rintro ⟨c, rfl⟩; simp [vec, line]; ring

private lemma det2_vec_ne_zero (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    {i j : Fin 4} (hij : i ≠ j) : det2 (vec z i) (vec z j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [vec, det2] <;> linarith

private noncomputable def cr (a b c d : ℝ × ℝ) : ℝ :=
  (det2 a c * det2 b d) / (det2 a d * det2 b c)

private def crOrbit (z : ℝ) : Set ℝ :=
  {z, z⁻¹, 1 - z, (1 - z)⁻¹, 1 - z⁻¹, (1 - z⁻¹)⁻¹}

private lemma crOrbit_inv {z t : ℝ} (ht : t ∈ crOrbit z) : t⁻¹ ∈ crOrbit z := by
  simp only [crOrbit, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma crOrbit_one_sub {z t : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ht : t ∈ crOrbit z) :
    1 - t ∈ crOrbit z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1zi : 1 - z⁻¹ ≠ 0 := by
    intro h; apply hz1
    have h' := (sub_eq_zero.mp h).symm
    field_simp [hz0] at h'; exact h'.symm
  simp only [crOrbit, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl (by ring)
  · right; right; right; right; right; field_simp [h1z, h1zi]; ring
  · exact Or.inr (Or.inl (by ring))
  · right; right; right; left; field_simp [h1z, h1zi]; ring

private lemma cr_swap01 (a b c d : ℝ × ℝ) : cr b a c d = (cr a b c d)⁻¹ := by
  unfold cr; rw [inv_div]; ring

private lemma cr_swap23 (a b c d : ℝ × ℝ) : cr a b d c = (cr a b c d)⁻¹ := by
  unfold cr; rw [inv_div]

private lemma cr_swap01_23 (a b c d : ℝ × ℝ) : cr c d a b = cr a b c d := by
  unfold cr det2; ring

private lemma cr_swap12 (a b c d : ℝ × ℝ) (h1 : det2 a d * det2 b c ≠ 0) :
    cr a c b d = 1 - cr a b c d := by
  have hpl : det2 a b * det2 c d - det2 a c * det2 b d + det2 a d * det2 b c = 0 := by
    unfold det2; ring
  have hden : det2 a d * det2 c b = -(det2 a d * det2 b c) := by unfold det2; ring
  unfold cr; rw [hden]
  have hnum : det2 a b * det2 c d = det2 a c * det2 b d - det2 a d * det2 b c := by linarith
  rw [hnum, div_neg, ← neg_div]
  have hd1 : det2 a d ≠ 0 := left_ne_zero_of_mul h1
  have hd2 : det2 b c ≠ 0 := right_ne_zero_of_mul h1
  field_simp [hd1, hd2]; ring

private lemma cr_vec (z : ℝ) (hz0 : z ≠ 0) :
    cr (vec z 0) (vec z 1) (vec z 2) (vec z 3) = z⁻¹ := by
  unfold cr vec det2; field_simp [hz0]; ring

private lemma cr_vec_perm_mem_orbit (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (σ : Fin 4 → Fin 4) (hσ : Function.Injective σ) :
    cr (vec z (σ 0)) (vec z (σ 1)) (vec z (σ 2)) (vec z (σ 3)) ∈ crOrbit z := by
  have hz_ne : z ≠ 0 := hz0.ne'
  have hz1_ne : z ≠ 1 := hz1.ne
  have hbase : cr (vec z 0) (vec z 1) (vec z 2) (vec z 3) ∈ crOrbit z := by
    rw [cr_vec z hz_ne]; simp [crOrbit]
  have hd : ∀ i j : Fin 4, i ≠ j → det2 (vec z i) (vec z j) ≠ 0 :=
    fun _ _ hij => det2_vec_ne_zero z hz0 hz1 hij
  have h01 : ∀ a b c d : Fin 4,
      cr (vec z a) (vec z b) (vec z c) (vec z d) ∈ crOrbit z →
      cr (vec z b) (vec z a) (vec z c) (vec z d) ∈ crOrbit z := fun _ _ _ _ hm => by
    rw [cr_swap01]; exact crOrbit_inv hm
  have h23 : ∀ a b c d : Fin 4,
      cr (vec z a) (vec z b) (vec z c) (vec z d) ∈ crOrbit z →
      cr (vec z a) (vec z b) (vec z d) (vec z c) ∈ crOrbit z := fun _ _ _ _ hm => by
    rw [cr_swap23]; exact crOrbit_inv hm
  have h12 : ∀ a b c d : Fin 4, a ≠ d → b ≠ c →
      cr (vec z a) (vec z b) (vec z c) (vec z d) ∈ crOrbit z →
      cr (vec z a) (vec z c) (vec z b) (vec z d) ∈ crOrbit z := fun a b c d had hbc hm => by
    rw [cr_swap12 _ _ _ _ (mul_ne_zero (hd a d had) (hd b c hbc))]
    exact crOrbit_one_sub hz_ne hz1_ne hm
  have h01_23 : ∀ a b c d : Fin 4,
      cr (vec z a) (vec z b) (vec z c) (vec z d) ∈ crOrbit z →
      cr (vec z c) (vec z d) (vec z a) (vec z b) ∈ crOrbit z := fun _ _ _ _ hm => by
    rwa [cr_swap01_23]
  have hfix01 : ∀ c d : Fin 4, c ≠ 0 → d ≠ 0 → c ≠ 1 → d ≠ 1 → c ≠ d →
      cr (vec z 0) (vec z c) (vec z 1) (vec z d) ∈ crOrbit z ∧
      cr (vec z 0) (vec z 1) (vec z c) (vec z d) ∈ crOrbit z := by
    intro c d hc0 hd0 hc1 hd1 hcd
    have h2 : (c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2) := by
      fin_cases c <;> fin_cases d <;> simp_all
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h12 0 1 2 3 (by decide) (by decide) hbase, hbase⟩
    · have h32 := h23 0 1 2 3 hbase
      exact ⟨h12 0 1 3 2 (by decide) (by decide) h32, h32⟩
  have hfix0 : ∀ b c d : Fin 4, b ≠ 0 → c ≠ 0 → d ≠ 0 → b ≠ c → b ≠ d → c ≠ d →
      cr (vec z 0) (vec z b) (vec z c) (vec z d) ∈ crOrbit z := by
    intro b c d hb0 hc0 hd0 hbc hbd hcd
    have h1pos : b = 1 ∨ c = 1 ∨ d = 1 := by
      have hcard4 : ({(0 : Fin 4), b, c, d} : Finset (Fin 4)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hcd]
        · simp [hbc, hbd]
        · simp [hb0.symm, hc0.symm, hd0.symm]
      have huniv : ({(0 : Fin 4), b, c, d} : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard4)
      have h1mem : (1 : Fin 4) ∈ ({(0 : Fin 4), b, c, d} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ 1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
      rcases h1mem with h | h | h | h
      · exact absurd h (by decide)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    rcases h1pos with rfl | rfl | rfl
    · exact (hfix01 c d hc0 hd0 hbc.symm hbd.symm hcd).2
    · exact (hfix01 b d hb0 hd0 hbc hcd.symm hbd).1
    · exact h23 0 b 1 c (hfix01 b c hb0 hc0 hbd hcd hbc).1
  suffices hall : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      cr (vec z a) (vec z b) (vec z c) (vec z d) ∈ crOrbit z by
    exact hall (σ 0) (σ 1) (σ 2) (σ 3)
      (fun e => absurd (hσ e) (by decide)) (fun e => absurd (hσ e) (by decide))
      (fun e => absurd (hσ e) (by decide)) (fun e => absurd (hσ e) (by decide))
      (fun e => absurd (hσ e) (by decide)) (fun e => absurd (hσ e) (by decide))
  intro a b c d hab hac had hbc hbd hcd
  have h0pos : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
    have hcard4 : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcd]
      · simp [hbc, hbd]
      · simp [hab, hac, had]
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard4)
    have h0mem : (0 : Fin 4) ∈ ({a, b, c, d} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem
    rcases h0mem with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  rcases h0pos with rfl | rfl | rfl | rfl
  · exact hfix0 b c d hab.symm hac.symm had.symm hbc hbd hcd
  · exact h01 0 a c d (hfix0 a c d hab hbc.symm hbd.symm hac had hcd)
  · exact h01_23 0 d a b (hfix0 d a b hcd.symm hac hbc had.symm hbd.symm hab)
  · exact h01_23 c 0 a b (h01 0 c a b (hfix0 c a b hcd had hbd hac.symm hbc.symm hab))

private lemma crOrbit_inter_Ioo {z t : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hmem : t ∈ crOrbit z) :
    t = z ∨ t = 1 - z := by
  have hz0 : 0 < z := hz.1
  have hz1 : z < 1 := hz.2
  simp only [crOrbit, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; linarith [(one_lt_inv₀ hz0).mpr hz1, ht.2]
  · exact Or.inr rfl
  · exfalso; linarith [(one_lt_inv₀ (by linarith : 0 < 1 - z)).mpr (by linarith), ht.2]
  · exfalso; linarith [(one_lt_inv₀ hz0).mpr hz1, ht.1]
  · exfalso; linarith [inv_lt_zero.mpr (by linarith [(one_lt_inv₀ hz0).mpr hz1] : 1 - z⁻¹ < 0), ht.1]

private lemma linear_maps_fourLines_imp {z1 z2 : ℝ}
    (hz1 : z1 ∈ Set.Ioo (0 : ℝ) 1) (hz2 : z2 ∈ Set.Ioo (0 : ℝ) 1)
    (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (hinj : Function.Injective L)
    (hmap : ∀ p ∈ fourLines z1, L p ∈ fourLines z2) :
    z2 = z1 ∨ z2 = 1 - z1 := by
  have hpick : ∀ i : Fin 4, ∃ j : Fin 4, L (vec z1 i) ∈ line z2 j := fun i =>
    Set.mem_iUnion.mp (hmap (vec z1 i) (Set.mem_iUnion.mpr ⟨i, vec_mem_line z1 i⟩))
  let σ : Fin 4 → Fin 4 := fun i => (hpick i).choose
  have hσ_mem : ∀ i : Fin 4, L (vec z1 i) ∈ line z2 (σ i) := fun i => (hpick i).choose_spec
  have hcoeff : ∀ i : Fin 4, ∃ c : ℝ, c ≠ 0 ∧ L (vec z1 i) = c • vec z2 (σ i) := by
    intro i
    obtain ⟨c, hc⟩ := (mem_line_iff_smul z2 (σ i) (L (vec z1 i))).mp (hσ_mem i)
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hc
      have hv0 : vec z1 i = 0 := hinj (hc.trans (map_zero L).symm)
      fin_cases i <;> simp [vec] at hv0
    exact ⟨c, hc0, hc⟩
  let c : Fin 4 → ℝ := fun i => (hcoeff i).choose
  have hc0 : ∀ i : Fin 4, c i ≠ 0 := fun i => (hcoeff i).choose_spec.1
  have hc : ∀ i : Fin 4, L (vec z1 i) = c i • vec z2 (σ i) := fun i => (hcoeff i).choose_spec.2
  have hdetL : det2 (L (1, 0)) (L (0, 1)) ≠ 0 := det2_lin_ne_zero hinj
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have h1 := det2_linear L (vec z1 i) (vec z1 j)
    rw [hc i, hc j, hij] at h1
    have hzero : det2 (c i • vec z2 (σ j)) (c j • vec z2 (σ j)) = 0 := by
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hzero] at h1
    exact mul_ne_zero hdetL (det2_vec_ne_zero z1 hz1.1 hz1.2 hne) h1.symm
  have hdet_scale : ∀ (s t : ℝ) (u v : ℝ × ℝ), det2 (s • u) (t • v) = s * t * det2 u v := by
    intro s t u v; simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hcr_eq : cr (vec z1 0) (vec z1 1) (vec z1 2) (vec z1 3) =
      cr (vec z2 (σ 0)) (vec z2 (σ 1)) (vec z2 (σ 2)) (vec z2 (σ 3)) := by
    have hLcr : cr (L (vec z1 0)) (L (vec z1 1)) (L (vec z1 2)) (L (vec z1 3)) =
        cr (vec z1 0) (vec z1 1) (vec z1 2) (vec z1 3) := by
      unfold cr
      rw [det2_linear L (vec z1 0) (vec z1 2), det2_linear L (vec z1 1) (vec z1 3), det2_linear L (vec z1 0) (vec z1 3), det2_linear L (vec z1 1) (vec z1 2)]
      have hd03 := det2_vec_ne_zero z1 hz1.1 hz1.2 (by decide : (0 : Fin 4) ≠ 3)
      have hd12 := det2_vec_ne_zero z1 hz1.1 hz1.2 (by decide : (1 : Fin 4) ≠ 2)
      field_simp [hdetL, hd03, hd12]
    have hRcr : cr (L (vec z1 0)) (L (vec z1 1)) (L (vec z1 2)) (L (vec z1 3)) =
        cr (vec z2 (σ 0)) (vec z2 (σ 1)) (vec z2 (σ 2)) (vec z2 (σ 3)) := by
      unfold cr
      rw [hc 0, hc 1, hc 2, hc 3, hdet_scale, hdet_scale, hdet_scale, hdet_scale]
      have hd03 := det2_vec_ne_zero z2 hz2.1 hz2.2 (hσ_inj.ne (by decide : (0 : Fin 4) ≠ 3))
      have hd12 := det2_vec_ne_zero z2 hz2.1 hz2.2 (hσ_inj.ne (by decide : (1 : Fin 4) ≠ 2))
      field_simp [hc0 0, hc0 1, hc0 2, hc0 3, hd03, hd12]
    exact hLcr.symm.trans hRcr
  have hmem : z1⁻¹ ∈ crOrbit z2 := by
    rw [← cr_vec z1 hz1.1.ne', hcr_eq]
    exact cr_vec_perm_mem_orbit z2 hz2.1 hz2.2 σ hσ_inj
  rcases crOrbit_inter_Ioo hz2 hz1 (by simpa using crOrbit_inv hmem) with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by linarith)

private lemma linear_maps_ordered_imp {z1 z2 : ℝ}
    (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (hinj : Function.Injective L)
    (hmap : ∀ i : Fin 4, ∀ p ∈ line z1 i, L p ∈ line z2 i) :
    z1 = z2 := by
  have h0 : (L (0, 1)).1 = 0 := hmap 0 (0, 1) (by simp [line])
  have h1 : (L (1, 0)).2 = 0 := hmap 1 (1, 0) (by simp [line])
  have h2 : (L (1, 1)).1 = (L (1, 1)).2 := hmap 2 (1, 1) (by simp [line])
  have h3 : (L (z1, 1)).1 = z2 * (L (z1, 1)).2 := hmap 3 (z1, 1) (by simp [line])
  have h11 : L (1, 1) = L (1, 0) + L (0, 1) := by rw [← map_add]; congr 1; ext <;> norm_num
  have hz11 : L (z1, 1) = z1 • L (1, 0) + L (0, 1) := by
    rw [← map_smul, ← map_add]; congr 1; ext <;> simp
  rw [h11, Prod.fst_add, Prod.snd_add, h0, h1, add_zero, zero_add] at h2
  rw [hz11, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    h0, h1] at h3
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at h3
  have ha0 : (L (1, 0)).1 ≠ 0 := fun hzero => by
    have := hinj ((Prod.ext hzero h1).trans (map_zero L).symm); simp at this
  rw [← h2] at h3
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (z1 - z2) * (L (1, 0)).1 = 0)).resolve_right ha0)

theorem OMA.solution : type_of% @OMA.S_mo_23259.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let H : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => (phi (1 / 2) q.1 q.2.1 q.2.2, q.2.2)
    let Hinv : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => (phi q.1 (1 / 2) q.2.1 q.2.2, q.2.2)
    have hhalf0 : (0 : ℝ) < 1 / 2 := by norm_num
    have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
    have hphi_inv : ∀ z1 z2 x y : ℝ, 0 < z1 → z1 < 1 → 0 < z2 → z2 < 1 →
        phi z2 z1 (phi z1 z2 x y) y = x := by
      intro z1 z2 x y hz10 hz11 hz20 hz21
      by_cases hy : 0 ≤ y
      · simp only [phi, if_pos hy]
        exact phiPos_inv z1 z2 x y hz10 hz11 hz20 hz21 hy
      · push Not at hy
        simp only [phi, if_neg (not_le.mpr hy), neg_neg]
        linarith [phiPos_inv z1 z2 (-x) (-y) hz10 hz11 hz20 hz21 (by linarith)]
    have hphi_line : ∀ z1 z2 x y : ℝ, 0 < z1 → z1 < 1 → 0 < z2 → z2 < 1 →
        ∀ i : Fin 4, (phi z1 z2 x y, y) ∈ line z2 i ↔ (x, y) ∈ line z1 i := by
      intro z1 z2 x y hz10 hz11 hz20 hz21 i
      fin_cases i
      · simp only [line, Set.mem_ofPred_eq]
        by_cases hy : 0 ≤ y
        · simp only [phi, if_pos hy]; exact phiPos_eq_zero_iff z1 z2 x y hz10 hz11 hz20 hz21 hy
        · push Not at hy
          simp only [phi, if_neg (not_le.mpr hy), neg_eq_zero]
          simpa using phiPos_eq_zero_iff z1 z2 (-x) (-y) hz10 hz11 hz20 hz21 (by linarith)
      · simp [line]
      · simp only [line, Set.mem_ofPred_eq]
        by_cases hy : 0 ≤ y
        · simp only [phi, if_pos hy]; exact phiPos_eq_y_iff z1 z2 x y hz10 hz11 hz20 hz21 hy
        · push Not at hy
          simp only [phi, if_neg (not_le.mpr hy)]
          have := phiPos_eq_y_iff z1 z2 (-x) (-y) hz10 hz11 hz20 hz21 (by linarith)
          constructor
          · intro h; linarith [this.mp (by linarith)]
          · intro h; linarith [this.mpr (by linarith)]
      · simp only [line, Set.mem_ofPred_eq]
        by_cases hy : 0 ≤ y
        · simp only [phi, if_pos hy]; exact phiPos_eq_zy_iff z1 z2 x y hz10 hz11 hz20 hz21 hy
        · push Not at hy
          simp only [phi, if_neg (not_le.mpr hy)]
          have := phiPos_eq_zy_iff z1 z2 (-x) (-y) hz10 hz11 hz20 hz21 (by linarith)
          constructor
          · intro h; linarith [this.mp (by linarith)]
          · intro h; linarith [this.mpr (by linarith)]
    refine ⟨H, Hinv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (continuousOn_glue_y (S := Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) (f := fun q p => phiPos (1 / 2) q.1 p.1 p.2)
        (fun q hq => ⟨hq.1, trivial⟩) (continuousOn_phiPos_left (1 / 2))
        (fun q _ hy0 => by rw [hy0]; exact phiPos_zero_y _ _ _)).prodMk (by fun_prop)
    · exact (continuousOn_glue_y (S := Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) (f := fun q p => phiPos q.1 (1 / 2) p.1 p.2)
        (fun q hq => ⟨hq.1, trivial⟩) (continuousOn_phiPos_right (1 / 2))
        (fun q _ hy0 => by rw [hy0]; exact phiPos_zero_y _ _ _)).prodMk (by fun_prop)
    · intro z hz ⟨x, y⟩; ext
      · exact hphi_inv (1 / 2) z x y hhalf0 hhalf1 hz.1 hz.2
      · rfl
    · intro z hz ⟨x, y⟩; ext
      · exact hphi_inv z (1 / 2) x y hz.1 hz.2 hhalf0 hhalf1
      · rfl
    · intro ⟨x, y⟩; ext
      · simp only [H, phi]
        by_cases hy : 0 ≤ y
        · rw [if_pos hy, phiPos_self (1 / 2) x y hhalf0 hhalf1 hy]
        · rw [if_neg hy, phiPos_self (1 / 2) (-x) (-y) hhalf0 hhalf1 (by linarith), neg_neg]
      · rfl
    · intro z hz; ext
      · simp [H, phi, phiPos_zero_y]
      · rfl
    · intro z hz i ⟨x, y⟩; exact hphi_line (1 / 2) z x y hhalf0 hhalf1 hz.1 hz.2 i
    · intro z hz ⟨x, y⟩
      simp only [fourLines, Set.mem_iUnion]
      exact exists_congr fun i => hphi_line (1 / 2) z x y hhalf0 hhalf1 hz.1 hz.2 i
  · intro z1 _ z2 _ hne ⟨φ, h0, hd, hinj, r, hr, hmap⟩
    exact hne (linear_maps_ordered_imp (fderiv ℝ φ (0, 0)).toLinearMap hinj fun i =>
      fderiv_maps_set h0 hd (fun t _ hp => line_smul z1 t i hp)
        (fun t _ hp => line_smul z2 t i hp) (isClosed_line z2 i)
        ⟨r, hr, fun p hp hn => hmap i p hp hn⟩)
  · intro z1 hz1 z2 hz2
    constructor
    · rintro ⟨L, hL⟩
      exact linear_maps_fourLines_imp hz1 hz2 L.toLinearMap L.injective (fun p hp => (hL p).mpr hp)
    · rintro (rfl | rfl)
      · exact ⟨ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), fun _ => Iff.rfl⟩
      · let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
          { toFun := fun p => (p.2 - p.1, p.2)
            invFun := fun p => (p.2 - p.1, p.2)
            map_add' := fun p q => by ext <;> simp <;> ring
            map_smul' := fun t p => by ext <;> simp <;> ring
            left_inv := fun p => by ext <;> simp
            right_inv := fun p => by ext <;> simp }
        have he_app : ∀ x y : ℝ, e.toContinuousLinearEquiv (x, y) = (y - x, y) := fun _ _ => rfl
        refine ⟨e.toContinuousLinearEquiv, fun ⟨x, y⟩ => ?_⟩
        simp only [fourLines, Set.mem_iUnion, he_app]
        constructor
        · rintro ⟨i, hi⟩
          fin_cases i <;> simp only [line, Set.mem_ofPred_eq] at hi
          · exact ⟨2, by simp [line]; linarith⟩
          · exact ⟨1, by simp [line]; exact hi⟩
          · exact ⟨0, by simp [line]; linarith⟩
          · exact ⟨3, by simp [line]; linarith⟩
        · rintro ⟨i, hi⟩
          fin_cases i <;> simp only [line, Set.mem_ofPred_eq] at hi
          · exact ⟨2, by simp [line]; linarith⟩
          · exact ⟨1, by simp [line]; exact hi⟩
          · exact ⟨0, by simp [line]; linarith⟩
          · exact ⟨3, by simp [line]; linarith⟩
  · intro z1 hz1 z2 hz2 hne1 hne2 ⟨φ, h0, hd, hinj, r, hr, hmap⟩
    have hL := fderiv_maps_set h0 hd (fun t _ hp => fourLines_smul z1 t hp)
      (fun t _ hp => fourLines_smul z2 t hp) (isClosed_fourLines z2) ⟨r, hr, hmap⟩
    rcases linear_maps_fourLines_imp hz1 hz2 (fderiv ℝ φ (0, 0)).toLinearMap hinj hL with h | h
    · exact hne1 h
    · exact hne2 h
  · intro z1 hz1 z2 hz2 hne1 hne2 ⟨φ, ψ, hφ0, hψ0, hφd, hψd, ⟨r1, hr1, hli⟩, hmap⟩
    have hcomp_ev : (ψ ∘ φ) =ᶠ[nhds (0, 0)] id :=
      Filter.mem_of_superset (Metric.ball_mem_nhds (0, 0) hr1) fun p hp => by
        have hp' : ‖p‖ < r1 := by have h' : dist p (0, 0) < r1 := hp; rwa [dist_eq_norm, show p - (0, 0) = p from Prod.ext (sub_zero _) (sub_zero _)] at h'
        exact hli p hp'
    have hψd' : HasFDerivAt ψ (fderiv ℝ ψ (0, 0)) (φ (0, 0)) := by rw [hφ0]; exact hψd.hasFDerivAt
    have hcomp_fd : (fderiv ℝ ψ (0, 0)).comp (fderiv ℝ φ (0, 0)) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      (hψd'.comp (0, 0) hφd.hasFDerivAt).unique ((hasFDerivAt_id (0, 0)).congr_of_eventuallyEq hcomp_ev)
    have hinj : Function.Injective (fderiv ℝ φ (0, 0)) := fun u v huv => by
      have hcomp := fun w => congr_arg (fun T : ℝ × ℝ →L[ℝ] ℝ × ℝ => T w) hcomp_fd
      simpa [ContinuousLinearMap.comp_apply] using
        (hcomp u).symm.trans ((congr_arg (fderiv ℝ ψ (0, 0)) huv).trans (hcomp v))
    have hL := fderiv_maps_set hφ0 hφd (fun t _ hp => fourLines_smul z1 t hp)
      (fun t _ hp => fourLines_smul z2 t hp) (isClosed_fourLines z2) hmap
    rcases linear_maps_fourLines_imp hz1 hz2 (fderiv ℝ φ (0, 0)).toLinearMap hinj hL with h | h
    · exact hne1 h
    · exact hne2 h
