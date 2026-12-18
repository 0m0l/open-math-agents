import OMAStatements.S_mo_140435

/-!
# Disproof of `OMA.S_mo_140435.main`

We disprove `OMA.S_mo_140435.main` using the orthogonal non-parallel lines `l₁ : y = 0` and
`l₂ : x = 0` with equal chord lengths `d₁ = d₂ = 1` (`0 < 1 ≤ 1 < 2`).

For any sign pair `(s₁, s₂) ∈ {±1}²` and `t ∈ [0, 1/2]`, the circle centered at
`O(s₁, s₂, t) = (s₁ * t, s₂ * t)` of radius `r(t) = √(t² + 1/4) ∈ [1/2, √2/2] ⊂ (0, 1]`
is consistent with `(l₁, l₂, 1, 1)`. For any candidate pair `(l₃, l₄)`:
- If a line passes at signed distance `|w| ≤ 1/2` from the origin, we select two distinct rays
  `(sA₁, sA₂)` and `(sB₁, sB₂)` on which `r(t)² - dist(O, l)²` strictly exceeds `max 0 (1/4 - w²)`
  for small `t > 0`, and apply the intermediate value theorem (`intermediate_value_Icc`) to find
  two distinct centers `O₁ ≠ O₂` yielding identical `Reveal.chord` outputs.
- If `l₃` has `|w₃| > 1/2`, it misses all consistent circles in a small neighborhood `[0, δ₁]` of
  `t = 0`, reducing to the same case analysis for `l₄` on `[0, δ₁]`.
-/

namespace OMA.P_mo_140435

open OMA.S_mo_140435

private def l1 : PlaneLine := ⟨0, 1, 0, Or.inr one_ne_zero⟩
private def l2 : PlaneLine := ⟨1, 0, 0, Or.inl one_ne_zero⟩

private noncomputable def rad (t : ℝ) : ℝ := Real.sqrt (t ^ 2 + 1 / 4)

private lemma rad_pos (t : ℝ) : 0 < rad t := by
  unfold rad
  exact Real.sqrt_pos.mpr (by positivity)

private lemma rad_sq (t : ℝ) : rad t ^ 2 = t ^ 2 + 1 / 4 := by
  unfold rad
  exact Real.sq_sqrt (by positivity)

private lemma rad_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : rad t ≤ 1 := by
  unfold rad
  rw [Real.sqrt_le_one]
  nlinarith

private lemma rad_le_half_add {t : ℝ} (ht0 : 0 ≤ t) (_ht : t ≤ 1 / 2) : rad t ≤ 1 / 2 + t := by
  unfold rad
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith

private lemma consistent_ray {s₁ s₂ t : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Consistent l1 l2 1 1 (s₁ * t, s₂ * t) (rad t) := by
  have hs1sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs2sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hs1abs : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs2abs : |s₂| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hd1 : l1.distTo (s₁ * t, s₂ * t) = t := by
    simp [l1, PlaneLine.distTo, abs_mul, hs2abs, abs_of_nonneg ht0]
  have hd2 : l2.distTo (s₁ * t, s₂ * t) = t := by
    simp [l2, PlaneLine.distTo, abs_mul, hs1abs, abs_of_nonneg ht0]
  have hlt : t < rad t := by
    unfold rad
    have ht14 : t ^ 2 < t ^ 2 + 1 / 4 := by linarith
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0).symm
      _ < Real.sqrt (t ^ 2 + 1 / 4) := Real.sqrt_lt_sqrt (sq_nonneg t) ht14
  refine ⟨rad_pos t, rad_le_one ht0 ht, ?_, ?_⟩
  · simp [reveal, hd1, hlt, rad_sq]
    norm_num
  · simp [reveal, hd2, hlt, rad_sq]
    norm_num

private noncomputable def lineNorm (l : PlaneLine) : ℝ := Real.sqrt (l.a ^ 2 + l.b ^ 2)

private lemma lineNorm_pos (l : PlaneLine) : 0 < lineNorm l := by
  unfold lineNorm
  apply Real.sqrt_pos.mpr
  rcases l.ne with ha | hb
  · have := sq_pos_of_ne_zero ha
    linarith [sq_nonneg l.b]
  · have := sq_pos_of_ne_zero hb
    linarith [sq_nonneg l.a]

private lemma unit_normal_sq (l : PlaneLine) :
    (l.a / lineNorm l) ^ 2 + (l.b / lineNorm l) ^ 2 = 1 := by
  have hN : lineNorm l ≠ 0 := (lineNorm_pos l).ne'
  have hN2 : lineNorm l ^ 2 = l.a ^ 2 + l.b ^ 2 := by
    unfold lineNorm
    exact Real.sq_sqrt (by positivity)
  field_simp [hN]
  linarith [hN2]

private lemma distTo_sq_eq (l : PlaneLine) (s₁ s₂ t : ℝ) :
    l.distTo (s₁ * t, s₂ * t) ^ 2 =
      ((s₁ * (l.a / lineNorm l) + s₂ * (l.b / lineNorm l)) * t - l.c / lineNorm l) ^ 2 := by
  have hN : 0 < lineNorm l := lineNorm_pos l
  unfold PlaneLine.distTo
  change (|l.a * (s₁ * t) + l.b * (s₂ * t) - l.c| / lineNorm l) ^ 2 = _
  rw [div_pow, sq_abs]
  have hNne : lineNorm l ≠ 0 := hN.ne'
  field_simp [hNne]

private noncomputable def chordGap (u v w s₁ s₂ t : ℝ) : ℝ :=
  t ^ 2 + 1 / 4 - ((s₁ * u + s₂ * v) * t - w) ^ 2

private lemma reveal_eq_chord_of_gap_pos (l : PlaneLine) (s₁ s₂ t : ℝ)
    (hgap : 0 < chordGap (l.a / lineNorm l) (l.b / lineNorm l) (l.c / lineNorm l) s₁ s₂ t) :
    reveal l (s₁ * t, s₂ * t) (rad t) =
      Reveal.chord (2 * Real.sqrt (chordGap (l.a / lineNorm l) (l.b / lineNorm l) (l.c / lineNorm l) s₁ s₂ t)) := by
  have hdsq := distTo_sq_eq l s₁ s₂ t
  have hgap' : l.distTo (s₁ * t, s₂ * t) ^ 2 < rad t ^ 2 := by
    unfold chordGap at hgap
    rw [hdsq, rad_sq]
    linarith
  have hd_nn : 0 ≤ l.distTo (s₁ * t, s₂ * t) := by unfold PlaneLine.distTo; positivity
  have hr_pos : 0 < rad t := rad_pos t
  have hlt : l.distTo (s₁ * t, s₂ * t) < rad t := by
    have habs : |l.distTo (s₁ * t, s₂ * t)| < |rad t| := sq_lt_sq.mp hgap'
    rwa [abs_of_nonneg hd_nn, abs_of_pos hr_pos] at habs
  simp only [reveal, hlt, ↓reduceIte]
  congr 2
  unfold chordGap
  rw [hdsq, rad_sq]

private lemma reveal_eq_miss_of_rad_lt_dist (l : PlaneLine) (O : ℝ × ℝ) (r : ℝ)
    (hlt : r < l.distTo O) : reveal l O r = Reveal.miss := by
  have h1 : ¬ l.distTo O < r := by linarith
  have h2 : l.distTo O ≠ r := by linarith
  simp [reveal, h1, h2]

private lemma gap_continuous (u v w s₁ s₂ : ℝ) :
    Continuous (fun t : ℝ => chordGap u v w s₁ s₂ t) := by
  unfold chordGap
  fun_prop

private lemma choose_rays (u v w : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ sA₁ sA₂ sB₁ sB₂ : ℝ,
      (sA₁ = 1 ∨ sA₁ = -1) ∧ (sA₂ = 1 ∨ sA₂ = -1) ∧
      (sB₁ = 1 ∨ sB₁ = -1) ∧ (sB₂ = 1 ∨ sB₂ = -1) ∧
      (sA₁ * sB₁ = -1 ∨ sA₂ * sB₂ = -1) ∧
      w * (sA₁ * u + sA₂ * v) = |w| * (|u| + |v|) ∧
      w * (sB₁ * u + sB₂ * v) = |w| * |(|u| - |v|)| ∧
      (sA₁ * u + sA₂ * v) ^ 2 ≤ 2 ∧
      (sB₁ * u + sB₂ * v) ^ 2 ≤ 1 := by
  set sw : ℝ := if 0 ≤ w then 1 else -1
  set su : ℝ := if 0 ≤ u then 1 else -1
  set sv : ℝ := if 0 ≤ v then 1 else -1
  have hsw : sw = 1 ∨ sw = -1 := by unfold sw; split_ifs <;> simp
  have hsu : su = 1 ∨ su = -1 := by unfold su; split_ifs <;> simp
  have hsv : sv = 1 ∨ sv = -1 := by unfold sv; split_ifs <;> simp
  have hsw_w : sw * w = |w| := by
    unfold sw; split_ifs with h <;> [simp [abs_of_nonneg h]; simp [abs_of_neg (lt_of_not_ge h)]]
  have hsu_u : su * u = |u| := by
    unfold su; split_ifs with h <;> [simp [abs_of_nonneg h]; simp [abs_of_neg (lt_of_not_ge h)]]
  have hsv_v : sv * v = |v| := by
    unfold sv; split_ifs with h <;> [simp [abs_of_nonneg h]; simp [abs_of_neg (lt_of_not_ge h)]]
  have hsw2 : sw ^ 2 = 1 := by rcases hsw with h | h <;> simp [h]
  have hsu2 : su ^ 2 = 1 := by rcases hsu with h | h <;> simp [h]
  have hsv2 : sv ^ 2 = 1 := by rcases hsv with h | h <;> simp [h]
  have hpA_eq : (sw * su) * u + (sw * sv) * v = sw * (|u| + |v|) := by
    calc (sw * su) * u + (sw * sv) * v = sw * (su * u + sv * v) := by ring
      _ = sw * (|u| + |v|) := by rw [hsu_u, hsv_v]
  have hpA_sq : ((sw * su) * u + (sw * sv) * v) ^ 2 ≤ 2 := by
    rw [hpA_eq, mul_pow, hsw2, one_mul]
    calc (|u| + |v|) ^ 2 ≤ 2 * (|u| ^ 2 + |v| ^ 2) := by nlinarith [sq_nonneg (|u| - |v|)]
      _ = 2 * (u ^ 2 + v ^ 2) := by rw [sq_abs, sq_abs]
      _ = 2 := by rw [huv]; ring
  by_cases huv_le : |u| ≤ |v|
  · refine ⟨sw * su, sw * sv, -(sw * su), sw * sv, ?_, ?_, ?_, ?_, Or.inl ?_, ?_, ?_, hpA_sq, ?_⟩
    · rcases hsw with h1 | h1 <;> rcases hsu with h2 | h2 <;> simp [h1, h2]
    · rcases hsw with h1 | h1 <;> rcases hsv with h2 | h2 <;> simp [h1, h2]
    · rcases hsw with h1 | h1 <;> rcases hsu with h2 | h2 <;> simp [h1, h2]
    · rcases hsw with h1 | h1 <;> rcases hsv with h2 | h2 <;> simp [h1, h2]
    · calc (sw * su) * (-(sw * su)) = -(sw ^ 2 * su ^ 2) := by ring
        _ = -1 := by rw [hsw2, hsu2]; norm_num
    · rw [hpA_eq]; calc w * (sw * (|u| + |v|)) = (sw * w) * (|u| + |v|) := by ring
        _ = |w| * (|u| + |v|) := by rw [hsw_w]
    · have heq : -(sw * su) * u + (sw * sv) * v = sw * |(|u| - |v|)| := by
        rw [abs_of_nonpos (sub_nonpos.mpr huv_le)]
        calc -(sw * su) * u + (sw * sv) * v = sw * (-(su * u) + sv * v) := by ring
          _ = sw * (-(|u| - |v|)) := by rw [hsu_u, hsv_v]; ring
      rw [heq]; calc w * (sw * |(|u| - |v|)|) = (sw * w) * |(|u| - |v|)| := by ring
        _ = |w| * |(|u| - |v|)| := by rw [hsw_w]
    · have heq : -(sw * su) * u + (sw * sv) * v = sw * |(|u| - |v|)| := by
        rw [abs_of_nonpos (sub_nonpos.mpr huv_le)]
        calc -(sw * su) * u + (sw * sv) * v = sw * (-(su * u) + sv * v) := by ring
          _ = sw * (-(|u| - |v|)) := by rw [hsu_u, hsv_v]; ring
      rw [heq, mul_pow, hsw2, one_mul, sq_abs]
      calc (|u| - |v|) ^ 2 ≤ |u| ^ 2 + |v| ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg v]
        _ = u ^ 2 + v ^ 2 := by rw [sq_abs, sq_abs]
        _ = 1 := huv
  · refine ⟨sw * su, sw * sv, sw * su, -(sw * sv), ?_, ?_, ?_, ?_, Or.inr ?_, ?_, ?_, hpA_sq, ?_⟩
    · rcases hsw with h1 | h1 <;> rcases hsu with h2 | h2 <;> simp [h1, h2]
    · rcases hsw with h1 | h1 <;> rcases hsv with h2 | h2 <;> simp [h1, h2]
    · rcases hsw with h1 | h1 <;> rcases hsu with h2 | h2 <;> simp [h1, h2]
    · rcases hsw with h1 | h1 <;> rcases hsv with h2 | h2 <;> simp [h1, h2]
    · calc (sw * sv) * (-(sw * sv)) = -(sw ^ 2 * sv ^ 2) := by ring
        _ = -1 := by rw [hsw2, hsv2]; norm_num
    · rw [hpA_eq]; calc w * (sw * (|u| + |v|)) = (sw * w) * (|u| + |v|) := by ring
        _ = |w| * (|u| + |v|) := by rw [hsw_w]
    · have heq : (sw * su) * u + -(sw * sv) * v = sw * |(|u| - |v|)| := by
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge huv_le))]
        calc (sw * su) * u + -(sw * sv) * v = sw * (su * u - sv * v) := by ring
          _ = sw * (|u| - |v|) := by rw [hsu_u, hsv_v]
      rw [heq]; calc w * (sw * |(|u| - |v|)|) = (sw * w) * |(|u| - |v|)| := by ring
        _ = |w| * |(|u| - |v|)| := by rw [hsw_w]
    · have heq : (sw * su) * u + -(sw * sv) * v = sw * |(|u| - |v|)| := by
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge huv_le))]
        calc (sw * su) * u + -(sw * sv) * v = sw * (su * u - sv * v) := by ring
          _ = sw * (|u| - |v|) := by rw [hsu_u, hsv_v]
      rw [heq, mul_pow, hsw2, one_mul, sq_abs]
      calc (|u| - |v|) ^ 2 ≤ |u| ^ 2 + |v| ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg v]
        _ = u ^ 2 + v ^ 2 := by rw [sq_abs, sq_abs]
        _ = 1 := huv

private lemma exists_same_chord_of_le_half (l : PlaneLine) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hw : |l.c / lineNorm l| ≤ 1 / 2) :
    ∃ sA₁ sA₂ tA sB₁ sB₂ tB : ℝ,
      (sA₁ = 1 ∨ sA₁ = -1) ∧ (sA₂ = 1 ∨ sA₂ = -1) ∧
      (sB₁ = 1 ∨ sB₁ = -1) ∧ (sB₂ = 1 ∨ sB₂ = -1) ∧
      0 < tA ∧ tA ≤ δ ∧ 0 < tB ∧ tB ≤ δ ∧
      (sA₁ * tA, sA₂ * tA) ≠ (sB₁ * tB, sB₂ * tB) ∧
      reveal l (sA₁ * tA, sA₂ * tA) (rad tA) = reveal l (sB₁ * tB, sB₂ * tB) (rad tB) ∧
      reveal l (sA₁ * tA, sA₂ * tA) (rad tA) ≠ Reveal.miss := by
  set u := l.a / lineNorm l
  set v := l.b / lineNorm l
  set w := l.c / lineNorm l
  have huv : u ^ 2 + v ^ 2 = 1 := unit_normal_sq l
  by_cases hw0 : w = 0
  · refine ⟨1, 1, δ, -1, -1, δ, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      hδ0, le_rfl, hδ0, le_rfl, ?_, ?_, ?_⟩
    · intro h
      have h1 := congrArg Prod.fst h
      simp only at h1
      linarith
    · have huv_abs : (u + v) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u - v), huv]
      have hg1 : 0 < chordGap u v w 1 1 δ := by
        unfold chordGap
        rw [hw0, sub_zero]
        have hmul : (1 * u + 1 * v) ^ 2 * δ ^ 2 ≤ 2 * δ ^ 2 := by
          have : (1 * u + 1 * v) ^ 2 = (u + v) ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right huv_abs (sq_nonneg δ)
        nlinarith [sq_nonneg δ]
      have hg2 : chordGap u v w (-1) (-1) δ = chordGap u v w 1 1 δ := by
        unfold chordGap
        rw [hw0]
        ring
      have hg2_pos : 0 < chordGap u v w (-1) (-1) δ := hg2.symm ▸ hg1
      rw [reveal_eq_chord_of_gap_pos l 1 1 δ hg1, reveal_eq_chord_of_gap_pos l (-1) (-1) δ hg2_pos, hg2]
    · have huv_abs : (u + v) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u - v), huv]
      have hg1 : 0 < chordGap u v w 1 1 δ := by
        unfold chordGap
        rw [hw0, sub_zero]
        have hmul : (1 * u + 1 * v) ^ 2 * δ ^ 2 ≤ 2 * δ ^ 2 := by
          have : (1 * u + 1 * v) ^ 2 = (u + v) ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right huv_abs (sq_nonneg δ)
        nlinarith [sq_nonneg δ]
      rw [reveal_eq_chord_of_gap_pos l 1 1 δ hg1]
      intro h
      cases h
  · have hw_pos : 0 < |w| := abs_pos.mpr hw0
    obtain ⟨sA₁, sA₂, sB₁, sB₂, hsA₁, hsA₂, hsB₁, hsB₂, hs_opp, hw_pA, hw_pB, hpA_sq_le, hpB_sq_le⟩ :=
      choose_rays u v w huv
    have huv_sum_ge : 1 ≤ |u| + |v| := by
      have hsq : 1 ≤ (|u| + |v|) ^ 2 := by
        calc (1 : ℝ) = u ^ 2 + v ^ 2 := huv.symm
          _ = |u| ^ 2 + |v| ^ 2 := by rw [sq_abs, sq_abs]
          _ ≤ (|u| + |v|) ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg v]
      nlinarith [abs_nonneg u, abs_nonneg v]
    set t₀ := min δ |w|
    have ht0_pos : 0 < t₀ := lt_min hδ0 hw_pos
    have ht0_le_d : t₀ ≤ δ := min_le_left _ _
    have ht0_le_w : t₀ ≤ |w| := min_le_right _ _
    have hgap0 : 0 ≤ 1 / 4 - w ^ 2 := by
      have : w ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg w) hw 2
      linarith
    have hgA0 : chordGap u v w sA₁ sA₂ 0 = 1 / 4 - w ^ 2 := by
      unfold chordGap; ring
    have hgB0 : chordGap u v w sB₁ sB₂ 0 = 1 / 4 - w ^ 2 := by
      unfold chordGap; ring
    have hgA_gt : ∀ t, 0 < t → t ≤ t₀ → 1 / 4 - w ^ 2 < chordGap u v w sA₁ sA₂ t := by
      intro t ht_pos ht_le
      have hdiff : chordGap u v w sA₁ sA₂ t - (1 / 4 - w ^ 2) =
          (1 - (sA₁ * u + sA₂ * v) ^ 2) * t ^ 2 + 2 * (w * (sA₁ * u + sA₂ * v)) * t := by
        unfold chordGap; ring
      have h1 : -1 ≤ 1 - (sA₁ * u + sA₂ * v) ^ 2 := by linarith
      have h2 : |w| ≤ w * (sA₁ * u + sA₂ * v) := by
        rw [hw_pA]
        exact le_mul_of_one_le_right hw_pos.le huv_sum_ge
      have h3 : -t ^ 2 ≤ (1 - (sA₁ * u + sA₂ * v) ^ 2) * t ^ 2 := by nlinarith [sq_nonneg t]
      have h4 : 2 * |w| * t ≤ 2 * (w * (sA₁ * u + sA₂ * v)) * t :=
        mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      have h5 : 0 < -t ^ 2 + 2 * |w| * t := by
        have ht_lt : t < 2 * |w| := by linarith [ht_le, ht0_le_w, hw_pos]
        nlinarith
      linarith
    have hgB_gt : ∀ t, 0 < t → 1 / 4 - w ^ 2 < chordGap u v w sB₁ sB₂ t := by
      intro t ht_pos
      have hdiff : chordGap u v w sB₁ sB₂ t - (1 / 4 - w ^ 2) =
          (1 - (sB₁ * u + sB₂ * v) ^ 2) * t ^ 2 + 2 * (w * (sB₁ * u + sB₂ * v)) * t := by
        unfold chordGap; ring
      have h1 : 0 ≤ (1 - (sB₁ * u + sB₂ * v) ^ 2) * t ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hpB_sq_le) (sq_nonneg t)
      by_cases huv_eq : |u| = |v|
      · have hpB0 : (sB₁ * u + sB₂ * v) = 0 := by
          have hmul : w * (sB₁ * u + sB₂ * v) = 0 := by rw [hw_pB, huv_eq, sub_self, abs_zero, mul_zero]
          exact (mul_eq_zero.mp hmul).resolve_left hw0
        rw [hpB0] at hdiff
        nlinarith [sq_pos_of_pos ht_pos]
      · have habs_pos : 0 < |(|u| - |v|)| := abs_pos.mpr (sub_ne_zero.mpr huv_eq)
        have hwpB_pos : 0 < w * (sB₁ * u + sB₂ * v) := by
          rw [hw_pB]
          exact mul_pos hw_pos habs_pos
        have h2 : 0 < 2 * (w * (sB₁ * u + sB₂ * v)) * t := by positivity
        linarith
    set m := min (chordGap u v w sA₁ sA₂ t₀) (chordGap u v w sB₁ sB₂ t₀)
    have hm_gt_base : 1 / 4 - w ^ 2 < m :=
      lt_min (hgA_gt t₀ ht0_pos le_rfl) (hgB_gt t₀ ht0_pos)
    have hm_pos : 0 < m := by linarith
    have hm_mem_A : m ∈ Set.Icc (chordGap u v w sA₁ sA₂ 0) (chordGap u v w sA₁ sA₂ t₀) :=
      ⟨by rw [hgA0]; exact hm_gt_base.le, min_le_left _ _⟩
    have hm_mem_B : m ∈ Set.Icc (chordGap u v w sB₁ sB₂ 0) (chordGap u v w sB₁ sB₂ t₀) :=
      ⟨by rw [hgB0]; exact hm_gt_base.le, min_le_right _ _⟩
    obtain ⟨tA, htA_mem, htA_eq⟩ :=
      intermediate_value_Icc ht0_pos.le (gap_continuous u v w sA₁ sA₂).continuousOn hm_mem_A
    obtain ⟨tB, htB_mem, htB_eq⟩ :=
      intermediate_value_Icc ht0_pos.le (gap_continuous u v w sB₁ sB₂).continuousOn hm_mem_B
    dsimp only at htA_eq htB_eq
    have htA_pos : 0 < tA := by
      rcases lt_or_eq_of_le htA_mem.1 with h | h
      · exact h
      · exfalso; rw [← h, hgA0] at htA_eq; linarith only [hm_gt_base, htA_eq]
    have htB_pos : 0 < tB := by
      rcases lt_or_eq_of_le htB_mem.1 with h | h
      · exact h
      · exfalso; rw [← h, hgB0] at htB_eq; linarith only [hm_gt_base, htB_eq]
    have hm_A_pos : 0 < chordGap u v w sA₁ sA₂ tA := htA_eq.symm ▸ hm_pos
    have hm_B_pos : 0 < chordGap u v w sB₁ sB₂ tB := htB_eq.symm ▸ hm_pos
    refine ⟨sA₁, sA₂, tA, sB₁, sB₂, tB, hsA₁, hsA₂, hsB₁, hsB₂,
      htA_pos, htA_mem.2.trans ht0_le_d, htB_pos, htB_mem.2.trans ht0_le_d, ?_, ?_, ?_⟩
    · intro heq
      rcases hs_opp with h1 | h2
      · have hfst := congrArg Prod.fst heq
        simp only at hfst
        have hprod : (sA₁ * tA) * (sB₁ * tB) < 0 := by
          rw [show (sA₁ * tA) * (sB₁ * tB) = (sA₁ * sB₁) * (tA * tB) by ring, h1, neg_one_mul]
          exact neg_lt_zero.mpr (mul_pos htA_pos htB_pos)
        have hsq : 0 ≤ (sA₁ * tA) * (sB₁ * tB) := by
          rw [← hfst]
          exact mul_self_nonneg _
        linarith only [hprod, hsq]
      · have hsnd := congrArg Prod.snd heq
        simp only at hsnd
        have hprod : (sA₂ * tA) * (sB₂ * tB) < 0 := by
          rw [show (sA₂ * tA) * (sB₂ * tB) = (sA₂ * sB₂) * (tA * tB) by ring, h2, neg_one_mul]
          exact neg_lt_zero.mpr (mul_pos htA_pos htB_pos)
        have hsq : 0 ≤ (sA₂ * tA) * (sB₂ * tB) := by
          rw [← hsnd]
          exact mul_self_nonneg _
        linarith only [hprod, hsq]
    · have hrA : reveal l (sA₁ * tA, sA₂ * tA) (rad tA) = Reveal.chord (2 * Real.sqrt m) := by
        rw [reveal_eq_chord_of_gap_pos l sA₁ sA₂ tA hm_A_pos]
        dsimp only [u, v, w] at htA_eq
        rw [htA_eq]
      have hrB : reveal l (sB₁ * tB, sB₂ * tB) (rad tB) = Reveal.chord (2 * Real.sqrt m) := by
        rw [reveal_eq_chord_of_gap_pos l sB₁ sB₂ tB hm_B_pos]
        dsimp only [u, v, w] at htB_eq
        rw [htB_eq]
      exact hrA.trans hrB.symm
    · rw [reveal_eq_chord_of_gap_pos l sA₁ sA₂ tA hm_A_pos]
      intro h
      cases h

private lemma miss_on_small (l : PlaneLine) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hw : 1 / 2 < |l.c / lineNorm l|) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧
      ∀ s₁ s₂ t : ℝ, (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) → 0 ≤ t → t ≤ δ₁ →
        reveal l (s₁ * t, s₂ * t) (rad t) = Reveal.miss := by
  set u := l.a / lineNorm l
  set v := l.b / lineNorm l
  set w := l.c / lineNorm l
  have huv : u ^ 2 + v ^ 2 = 1 := unit_normal_sq l
  have hu_le : |u| ≤ 1 := by
    have : |u| ^ 2 ≤ 1 := by rw [sq_abs]; linarith [sq_nonneg v, huv]
    nlinarith [abs_nonneg u]
  have hv_le : |v| ≤ 1 := by
    have : |v| ^ 2 ≤ 1 := by rw [sq_abs]; linarith [sq_nonneg u, huv]
    nlinarith [abs_nonneg v]
  set δ₁ := min δ ((|w| - 1 / 2) / 4)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ0 (by linarith)
  refine ⟨δ₁, hδ₁_pos, min_le_left _ _, ?_⟩
  intro s₁ s₂ t hs₁ hs₂ ht0 ht1
  have hs1abs : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs2abs : |s₂| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hp_bound : |s₁ * u + s₂ * v| ≤ 2 := by
    calc |s₁ * u + s₂ * v| ≤ |s₁ * u| + |s₂ * v| := abs_add_le _ _
      _ = |s₁| * |u| + |s₂| * |v| := by rw [abs_mul, abs_mul]
      _ = |u| + |v| := by rw [hs1abs, hs2abs, one_mul, one_mul]
      _ ≤ 2 := by linarith
  have hN : 0 < lineNorm l := lineNorm_pos l
  have hd_eq : l.distTo (s₁ * t, s₂ * t) = |(s₁ * u + s₂ * v) * t - w| := by
    unfold PlaneLine.distTo
    change |l.a * (s₁ * t) + l.b * (s₂ * t) - l.c| / lineNorm l = _
    rw [← abs_of_pos hN, ← abs_div]
    congr 1
    have hNne : lineNorm l ≠ 0 := hN.ne'
    dsimp only [u, v, w]
    field_simp [hNne]
  have hd_lb : |w| - 2 * t ≤ l.distTo (s₁ * t, s₂ * t) := by
    rw [hd_eq]
    have htri : |w| - |(s₁ * u + s₂ * v) * t| ≤ |(s₁ * u + s₂ * v) * t - w| := by
      have := abs_sub_abs_le_abs_sub w ((s₁ * u + s₂ * v) * t)
      rw [abs_sub_comm] at this
      exact this
    have hmul : |(s₁ * u + s₂ * v) * t| ≤ 2 * t := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_right hp_bound ht0
    linarith
  have hr_ub : rad t ≤ 1 / 2 + t := rad_le_half_add ht0 (ht1.trans ((min_le_left _ _).trans (by linarith)))
  have hδ₁_w : δ₁ ≤ (|w| - 1 / 2) / 4 := min_le_right _ _
  have hlt : rad t < l.distTo (s₁ * t, s₂ * t) := by linarith
  exact reveal_eq_miss_of_rad_lt_dist l (s₁ * t, s₂ * t) (rad t) hlt

end OMA.P_mo_140435

open OMA.P_mo_140435 OMA.S_mo_140435 in
/-- Disproof of `OMA.S_mo_140435.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140435.main) := by
  intro hall
  have hpar : l1.a * l2.b - l1.b * l2.a ≠ 0 := by simp [l1, l2]
  obtain ⟨l3, l4, hdet⟩ := hall l1 l2 hpar 1 1 (by norm_num) (by norm_num) (by norm_num)
  by_cases hw3 : |l3.c / lineNorm l3| ≤ 1 / 2
  · obtain ⟨sA₁, sA₂, tA, sB₁, sB₂, tB, hsA₁, hsA₂, hsB₁, hsB₂,
      htA0, htA, htB0, htB, hne, hrev, hnm⟩ :=
      exists_same_chord_of_le_half l3 (by norm_num) le_rfl hw3
    have hCA := consistent_ray hsA₁ hsA₂ htA0.le (htA.trans (by norm_num))
    have hCB := consistent_ray hsB₁ hsB₂ htB0.le (htB.trans (by norm_num))
    have hout : outcome l3 l4 (sA₁ * tA, sA₂ * tA) (rad tA) =
        outcome l3 l4 (sB₁ * tB, sB₂ * tB) (rad tB) := by
      unfold outcome
      cases hrA : reveal l3 (sA₁ * tA, sA₂ * tA) (rad tA) with
      | miss => exact absurd hrA hnm
      | chord d =>
        have hrB : reveal l3 (sB₁ * tB, sB₂ * tB) (rad tB) = Reveal.chord d := hrev.symm.trans hrA
        simp [hrB]
      | touch p =>
        have hrB : reveal l3 (sB₁ * tB, sB₂ * tB) (rad tB) = Reveal.touch p := hrev.symm.trans hrA
        simp [hrB]
    exact hne (hdet _ _ _ _ hCA hCB hout)
  · obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hmiss3⟩ :=
      miss_on_small l3 (by norm_num) le_rfl (lt_of_not_ge hw3)
    by_cases hw4 : |l4.c / lineNorm l4| ≤ 1 / 2
    · obtain ⟨sA₁, sA₂, tA, sB₁, sB₂, tB, hsA₁, hsA₂, hsB₁, hsB₂,
        htA0, htA, htB0, htB, hne, hrev, _⟩ :=
        exists_same_chord_of_le_half l4 hδ₁_pos hδ₁_le hw4
      have hCA := consistent_ray hsA₁ hsA₂ htA0.le (htA.trans (hδ₁_le.trans (by norm_num)))
      have hCB := consistent_ray hsB₁ hsB₂ htB0.le (htB.trans (hδ₁_le.trans (by norm_num)))
      have hmA := hmiss3 sA₁ sA₂ tA hsA₁ hsA₂ htA0.le htA
      have hmB := hmiss3 sB₁ sB₂ tB hsB₁ hsB₂ htB0.le htB
      have hout : outcome l3 l4 (sA₁ * tA, sA₂ * tA) (rad tA) =
          outcome l3 l4 (sB₁ * tB, sB₂ * tB) (rad tB) := by
        simp [outcome, hmA, hmB, hrev]
      exact hne (hdet _ _ _ _ hCA hCB hout)
    · obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hmiss4⟩ :=
        miss_on_small l4 hδ₁_pos hδ₁_le (lt_of_not_ge hw4)
      have hCA := consistent_ray (Or.inl rfl) (Or.inl rfl) hδ₂_pos.le
        (hδ₂_le.trans (hδ₁_le.trans (by norm_num)))
      have hCB := consistent_ray (Or.inr rfl) (Or.inr rfl) hδ₂_pos.le
        (hδ₂_le.trans (hδ₁_le.trans (by norm_num)))
      have hm3A := hmiss3 1 1 δ₂ (Or.inl rfl) (Or.inl rfl) hδ₂_pos.le (hδ₂_le.trans le_rfl)
      have hm3B := hmiss3 (-1) (-1) δ₂ (Or.inr rfl) (Or.inr rfl) hδ₂_pos.le (hδ₂_le.trans le_rfl)
      have hm4A := hmiss4 1 1 δ₂ (Or.inl rfl) (Or.inl rfl) hδ₂_pos.le le_rfl
      have hm4B := hmiss4 (-1) (-1) δ₂ (Or.inr rfl) (Or.inr rfl) hδ₂_pos.le le_rfl
      have hout : outcome l3 l4 (1 * δ₂, 1 * δ₂) (rad δ₂) =
          outcome l3 l4 (-1 * δ₂, -1 * δ₂) (rad δ₂) := by
        unfold outcome
        rw [hm3A, hm3B, hm4A, hm4B]
      have hne : (1 * δ₂, 1 * δ₂) ≠ (-1 * δ₂, -1 * δ₂) := by
        intro h
        have h1 := congrArg Prod.fst h
        simp only at h1
        linarith
      exact hne (hdet _ _ _ _ hCA hCB hout)
