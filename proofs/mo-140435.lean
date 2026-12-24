import OMAStatements.S_mo_140435

namespace OMA.S_mo_140435

lemma N2_pos (l : PlaneLine) : 0 < l.a ^ 2 + l.b ^ 2 := by
  rcases l.ne with h | h
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity

lemma distTo_eq (l : PlaneLine) (x y : ℝ) :
    l.distTo (x, y) = |l.a * x + l.b * y - l.c| / Real.sqrt (l.a ^ 2 + l.b ^ 2) := rfl

lemma reveal_chord (l : PlaneLine) (x y r : ℝ) (hr : 0 < r)
    (h : 0 < r ^ 2 * (l.a ^ 2 + l.b ^ 2) - (l.a * x + l.b * y - l.c) ^ 2) :
    reveal l (x, y) r = Reveal.chord (2 * Real.sqrt
      ((r ^ 2 * (l.a ^ 2 + l.b ^ 2) - (l.a * x + l.b * y - l.c) ^ 2) / (l.a ^ 2 + l.b ^ 2))) := by
  have hN := N2_pos l
  have hs := Real.sqrt_pos.mpr hN
  have hsq := Real.sq_sqrt hN.le
  have hlt : l.distTo (x, y) < r := by
    rw [distTo_eq, div_lt_iff₀ hs]
    have : r * Real.sqrt (l.a ^ 2 + l.b ^ 2) = Real.sqrt (r ^ 2 * (l.a ^ 2 + l.b ^ 2)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
    rw [this, Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
  unfold reveal
  rw [if_pos hlt]
  congr 3
  rw [distTo_eq, div_pow, sq_abs, hsq]
  field_simp

lemma reveal_miss (l : PlaneLine) (x y r : ℝ) (hr : 0 < r)
    (h : r ^ 2 * (l.a ^ 2 + l.b ^ 2) < (l.a * x + l.b * y - l.c) ^ 2) :
    reveal l (x, y) r = Reveal.miss := by
  have hN := N2_pos l
  have hs := Real.sqrt_pos.mpr hN
  have hlt : r < l.distTo (x, y) := by
    rw [distTo_eq, lt_div_iff₀ hs]
    have : r * Real.sqrt (l.a ^ 2 + l.b ^ 2) = Real.sqrt (r ^ 2 * (l.a ^ 2 + l.b ^ 2)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
    have hE : 0 < |l.a * x + l.b * y - l.c| := by
      rw [abs_pos]; intro h0; rw [h0] at h; nlinarith [hN]
    rw [this, Real.sqrt_lt' hE, sq_abs]; exact h
  unfold reveal
  rw [if_neg (by linarith), if_neg (by linarith)]

def L1 : PlaneLine := ⟨0, 1, 0, Or.inr one_ne_zero⟩
def L2 : PlaneLine := ⟨1, 0, 0, Or.inl one_ne_zero⟩

lemma cons (x y : ℝ) (hxy : x ^ 2 = y ^ 2) (hx : x ^ 2 ≤ 3 / 4) :
    Consistent L1 L2 1 1 (x, y) (Real.sqrt (x ^ 2 + 1 / 4)) := by
  have hr : 0 < Real.sqrt (x ^ 2 + 1 / 4) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : Real.sqrt (x ^ 2 + 1 / 4) ^ 2 = x ^ 2 + 1 / 4 := Real.sq_sqrt (by positivity)
  have h14 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [Real.sqrt_le_one]; linarith
  · rw [reveal_chord _ _ _ _ hr (by simp [L1]; nlinarith)]
    simp only [L1]; rw [hr2]; congr 1
    rw [show (x ^ 2 + 1 / 4) * ((0:ℝ) ^ 2 + 1 ^ 2) - (0 * x + 1 * y - 0) ^ 2 = 1 / 4 by nlinarith]
    norm_num [h14]
  · rw [reveal_chord _ _ _ _ hr (by simp [L2]; nlinarith)]
    simp only [L2]; rw [hr2]; congr 1
    rw [show (x ^ 2 + 1 / 4) * ((1:ℝ) ^ 2 + 0 ^ 2) - (1 * x + 0 * y - 0) ^ 2 = 1 / 4 by nlinarith]
    norm_num [h14]


lemma near_miss (a b c : ℝ) (h : (a ^ 2 + b ^ 2) / 4 < c ^ 2) :
    ∃ η > 0, ∀ x y : ℝ, |x| < η → |y| < η →
      (x ^ 2 + 1 / 4) * (a ^ 2 + b ^ 2) < (a * x + b * y - c) ^ 2 := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => (p.1 ^ 2 + 1 / 4) * (a ^ 2 + b ^ 2)) (0, 0) := by fun_prop
  have hd : ContinuousAt (fun p : ℝ × ℝ => (a * p.1 + b * p.2 - c) ^ 2) (0, 0) := by fun_prop
  have := hc.eventually_lt hd (by simp; linarith)
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp this
  refine ⟨ε, hε, fun x y hx hy => ?_⟩
  refine H (y := (x, y)) ?_
  rw [Prod.dist_eq]; simp [Real.dist_eq]; exact ⟨hx, hy⟩

lemma key_generic (a b c σ : ℝ) (hab : a * b ≠ 0) (hc : c ≠ 0) (hσ : σ ^ 2 = 1)
    (hσX : 0 ≤ σ * ((a ^ 2 - b ^ 2) * (a * b))) (hK : c ^ 2 ≤ (a ^ 2 + b ^ 2) / 4)
    (η : ℝ) (hη : 0 < η) :
    ∃ s s' : ℝ, |s| < η ∧ |s'| < η ∧ (s, s) ≠ (s', -s') ∧
      0 < (s ^ 2 + 1 / 4) * (a ^ 2 + b ^ 2) - (a * s + b * s - c) ^ 2 ∧
      (s ^ 2 + 1 / 4) * (a ^ 2 + b ^ 2) - (a * s + b * s - c) ^ 2 =
      (s' ^ 2 + 1 / 4) * (a ^ 2 + b ^ 2) - (a * s' + b * (-s') - c) ^ 2 := by
  set S : ℝ → ℝ := fun t => (σ * t) * c / (a * b * (1 + (σ * t) ^ 2)) * ((a - b) + (σ * t) * (a + b)) with hS
  set S' : ℝ → ℝ := fun t => (σ * t) * c / (a * b * (1 + (σ * t) ^ 2)) * ((a + b) - (σ * t) * (a - b)) with hS'
  have hS0 : ContinuousAt (fun t => |S t|) 0 := by
    apply ContinuousAt.abs
    apply ContinuousAt.mul _ (by fun_prop)
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simpa using hab
  have hS0' : ContinuousAt (fun t => |S' t|) 0 := by
    apply ContinuousAt.abs
    apply ContinuousAt.mul _ (by fun_prop)
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simpa using hab
  have e1 := hS0.eventually_lt (continuousAt_const (y := η)) (by simp [hS, hη])
  have e2 := hS0'.eventually_lt (continuousAt_const (y := η)) (by simp [hS', hη])
  have e3 : ∀ᶠ t in nhds (0:ℝ), t < 1 := gt_mem_nhds one_pos
  have e := ((e1.and e2).and e3)
  have e' : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t ∧ ((|S t| < η ∧ |S' t| < η) ∧ t < 1) :=
    (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds e)
  obtain ⟨t, ht0, ⟨h1, h2⟩, ht1⟩ := e'.exists
  refine ⟨S t, S' t, h1, h2, ?_, ?_, ?_⟩
  · intro heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hs0 : S t = 0 := by linarith
    have hs0' : S' t = 0 := by linarith
    have hk : σ * t * c / (a * b * (1 + (σ * t) ^ 2)) ≠ 0 := by
      have : σ ≠ 0 := by rintro rfl; norm_num at hσ
      have : 1 + (σ * t) ^ 2 ≠ 0 := by positivity
      have : t ≠ 0 := ht0.ne'
      positivity
    simp only [hS, hS', mul_eq_zero, hk, false_or] at hs0 hs0'
    have : (a + b) * (1 + (σ * t) ^ 2) = 0 := by linear_combination hs0' + σ * t * hs0
    have hab0 : a + b = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · nlinarith [sq_nonneg (σ * t)]
    have : a - b = 0 := by rw [hab0] at hs0; linarith
    apply hab; nlinarith
  · have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    have hd : 1 + (σ * t) ^ 2 ≠ 0 := by positivity
    set ε := σ * t with hε
    have hid : (S t ^ 2 + 1 / 4) * (a ^ 2 + b ^ 2) - (a * S t + b * S t - c) ^ 2
        = ((a ^ 2 + b ^ 2) / 4 - c ^ 2) + 2 * c ^ 2 * (ε * ((a ^ 2 - b ^ 2) * (a * b)) * (1 - ε ^ 2)
            + 4 * ε ^ 2 * (a * b) ^ 2) / ((a * b) ^ 2 * (1 + ε ^ 2) ^ 2) := by
      simp only [hS]
      field_simp
      ring
    rw [hid]
    have hε2 : ε ^ 2 < 1 := by rw [hε, mul_pow, hσ]; nlinarith
    have hεX : 0 ≤ ε * ((a ^ 2 - b ^ 2) * (a * b)) := by
      rw [hε, mul_comm σ t, mul_assoc]; exact mul_nonneg ht0.le hσX
    have hε0 : ε ≠ 0 := by
      have : σ ≠ 0 := by rintro rfl; norm_num at hσ
      rw [hε]; exact mul_ne_zero this ht0.ne'
    have : 0 < 2 * c ^ 2 * (ε * ((a ^ 2 - b ^ 2) * (a * b)) * (1 - ε ^ 2)
            + 4 * ε ^ 2 * (a * b) ^ 2) / ((a * b) ^ 2 * (1 + ε ^ 2) ^ 2) := by
      apply div_pos _ (by positivity)
      apply mul_pos (by positivity)
      have : 0 < 4 * ε ^ 2 * (a * b) ^ 2 := by positivity
      nlinarith [mul_nonneg hεX (by linarith : (0:ℝ) ≤ 1 - ε ^ 2)]
    linarith
  · have hd : 1 + (σ * t) ^ 2 ≠ 0 := by positivity
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    simp only [hS, hS']
    field_simp
    ring

noncomputable def Q (l : PlaneLine) (x y : ℝ) : ℝ :=
  (x ^ 2 + 1 / 4) * (l.a ^ 2 + l.b ^ 2) - (l.a * x + l.b * y - l.c) ^ 2

lemma reveal_fam (l : PlaneLine) (x y : ℝ) (h : 0 < Q l x y) :
    reveal l (x, y) (Real.sqrt (x ^ 2 + 1 / 4)) =
      Reveal.chord (2 * Real.sqrt (Q l x y / (l.a ^ 2 + l.b ^ 2))) := by
  have hr : 0 < Real.sqrt (x ^ 2 + 1 / 4) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : Real.sqrt (x ^ 2 + 1 / 4) ^ 2 = x ^ 2 + 1 / 4 := Real.sq_sqrt (by positivity)
  unfold Q at h ⊢
  rw [reveal_chord _ _ _ _ hr (by rw [hr2]; exact h), hr2]

lemma reveal_fam_miss (l : PlaneLine) (x y : ℝ)
    (h : (x ^ 2 + 1 / 4) * (l.a ^ 2 + l.b ^ 2) < (l.a * x + l.b * y - l.c) ^ 2) :
    reveal l (x, y) (Real.sqrt (x ^ 2 + 1 / 4)) = Reveal.miss := by
  have hr : 0 < Real.sqrt (x ^ 2 + 1 / 4) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : Real.sqrt (x ^ 2 + 1 / 4) ^ 2 = x ^ 2 + 1 / 4 := Real.sq_sqrt (by positivity)
  exact reveal_miss _ _ _ _ hr (by rw [hr2]; exact h)

lemma pair (l : PlaneLine) (hK : l.c ^ 2 ≤ (l.a ^ 2 + l.b ^ 2) / 4) (η : ℝ) (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) :
    ∃ x y x' y' : ℝ, x ^ 2 = y ^ 2 ∧ x' ^ 2 = y' ^ 2 ∧ |x| < η ∧ |x'| < η ∧
      (x, y) ≠ (x', y') ∧ 0 < Q l x y ∧ Q l x y = Q l x' y' := by
  have hN := N2_pos l
  obtain ⟨a, b, c, hne⟩ := l
  simp only [Q] at hK hN ⊢
  by_cases hc : c = 0
  · subst hc
    refine ⟨η / 2, η / 2, -(η / 2), -(η / 2), rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_pos (by positivity)]; linarith
    · rw [abs_neg, abs_of_pos (by positivity)]; linarith
    · intro h; simp only [Prod.mk.injEq] at h; linarith [h.1]
    · have h1 : (η / 2) ^ 2 < 1 / 4 := by nlinarith
      nlinarith [sq_nonneg (a - b), mul_pos (by linarith : (0:ℝ) < 1 / 4 - (η / 2) ^ 2) hN]
    · ring
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by simpa using hne
    rcases lt_or_gt_of_ne (mul_ne_zero hb hc) with hbc | hbc
    · refine ⟨η / 2, -(η / 2), -(η / 2), -(η / 2), by ring, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [abs_of_pos (by positivity)]; linarith
      · rw [abs_neg, abs_of_pos (by positivity)]; linarith
      · intro h; simp only [Prod.mk.injEq] at h; linarith [h.1]
      · nlinarith [mul_pos hη (neg_pos.mpr hbc)]
      · ring
    · refine ⟨η / 2, η / 2, -(η / 2), η / 2, rfl, by ring, ?_, ?_, ?_, ?_, ?_⟩
      · rw [abs_of_pos (by positivity)]; linarith
      · rw [abs_neg, abs_of_pos (by positivity)]; linarith
      · intro h; simp only [Prod.mk.injEq] at h; linarith [h.1]
      · nlinarith [mul_pos hη hbc]
      · ring
  by_cases hb : b = 0
  · subst hb
    rcases lt_or_gt_of_ne (mul_ne_zero ha hc) with hac | hac
    · refine ⟨-(η / 2), -(η / 2), -(η / 2), η / 2, rfl, by ring, ?_, ?_, ?_, ?_, ?_⟩
      · rw [abs_neg, abs_of_pos (by positivity)]; linarith
      · rw [abs_neg, abs_of_pos (by positivity)]; linarith
      · intro h; simp only [Prod.mk.injEq] at h; linarith [h.2]
      · nlinarith [mul_pos hη (neg_pos.mpr hac)]
      · ring
    · refine ⟨η / 2, η / 2, η / 2, -(η / 2), rfl, by ring, ?_, ?_, ?_, ?_, ?_⟩
      · rw [abs_of_pos (by positivity)]; linarith
      · rw [abs_of_pos (by positivity)]; linarith
      · intro h; simp only [Prod.mk.injEq] at h; linarith [h.2]
      · nlinarith [mul_pos hη hac]
      · ring
  rcases le_or_gt 0 ((a ^ 2 - b ^ 2) * (a * b)) with hX | hX
  · obtain ⟨s, s', h1, h2, h3, h4, h5⟩ :=
      key_generic a b c 1 (mul_ne_zero ha hb) hc (by norm_num) (by linarith) hK η hη
    exact ⟨s, s, s', -s', rfl, by ring, h1, h2, h3, h4, h5⟩
  · obtain ⟨s, s', h1, h2, h3, h4, h5⟩ :=
      key_generic a b c (-1) (mul_ne_zero ha hb) hc (by norm_num) (by linarith) hK η hη
    exact ⟨s, s, s', -s', rfl, by ring, h1, h2, h3, h4, h5⟩

lemma sq_le_of_abs (x : ℝ) (h : |x| < 1 / 2) : x ^ 2 ≤ 3 / 4 := by
  have := sq_abs x; nlinarith [abs_nonneg x]

lemma bad (l₃ l₄ : PlaneLine) : ∃ x y x' y' : ℝ, x ^ 2 = y ^ 2 ∧ x' ^ 2 = y' ^ 2 ∧
    |x| < 1 / 2 ∧ |x'| < 1 / 2 ∧ (x, y) ≠ (x', y') ∧
    outcome l₃ l₄ (x, y) (Real.sqrt (x ^ 2 + 1 / 4)) =
      outcome l₃ l₄ (x', y') (Real.sqrt (x' ^ 2 + 1 / 4)) := by
  by_cases h3 : l₃.c ^ 2 ≤ (l₃.a ^ 2 + l₃.b ^ 2) / 4
  · obtain ⟨x, y, x', y', e1, e2, h1, h2, h3, h4, h5⟩ := pair l₃ h3 (1 / 2) (by norm_num) le_rfl
    refine ⟨x, y, x', y', e1, e2, h1, h2, h3, ?_⟩
    unfold outcome
    rw [reveal_fam l₃ x y h4, reveal_fam l₃ x' y' (h5 ▸ h4 : 0 < Q l₃ x' y'), h5]
  push_neg at h3
  obtain ⟨η, hη, H⟩ := near_miss _ _ _ h3
  have hη' : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  have hm1 : ∀ x y : ℝ, |x| < min η (1 / 2) → |y| < min η (1 / 2) →
      reveal l₃ (x, y) (Real.sqrt (x ^ 2 + 1 / 4)) = Reveal.miss := fun x y hx hy =>
    reveal_fam_miss _ _ _ (H x y (lt_of_lt_of_le hx (min_le_left _ _))
      (lt_of_lt_of_le hy (min_le_left _ _)))
  by_cases h4 : l₄.c ^ 2 ≤ (l₄.a ^ 2 + l₄.b ^ 2) / 4
  · obtain ⟨x, y, x', y', e1, e2, h1, h2, h3, h4, h5⟩ :=
      pair l₄ h4 (min η (1 / 2)) hη' (min_le_right _ _)
    have hy : |y| = |x| := (sq_eq_sq_iff_abs_eq_abs y x).mp e1.symm
    have hy' : |y'| = |x'| := (sq_eq_sq_iff_abs_eq_abs y' x').mp e2.symm
    have hm := min_le_right η (1 / 2)
    refine ⟨x, y, x', y', e1, e2, by linarith, by linarith, h3, ?_⟩
    unfold outcome
    rw [hm1 x y h1 (hy ▸ h1), hm1 x' y' h2 (hy' ▸ h2)]
    rw [reveal_fam l₄ x y h4, reveal_fam l₄ x' y' (h5 ▸ h4 : 0 < Q l₄ x' y'), h5]
  push_neg at h4
  obtain ⟨η₂, hη₂, H₂⟩ := near_miss _ _ _ h4
  set s := min (min η (1 / 2)) η₂ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < min η (1 / 2) := by
    have := min_le_left (min η (1 / 2)) η₂; linarith
  have hs2 : s < η₂ := by
    have := min_le_right (min η (1 / 2)) η₂; linarith
  have hm := min_le_right η (1 / 2)
  have a1 : |s| = s := abs_of_pos hs0
  have a2 : |-s| = s := by rw [abs_neg, a1]
  refine ⟨s, s, -s, -s, rfl, rfl, by linarith, by linarith, ?_, ?_⟩
  · intro h; simp only [Prod.mk.injEq] at h; linarith [h.1]
  unfold outcome
  rw [hm1 s s (by linarith) (by linarith), hm1 (-s) (-s) (by linarith) (by linarith),
    reveal_fam_miss _ _ _ (H₂ s s (by linarith) (by linarith)),
    reveal_fam_miss _ _ _ (H₂ (-s) (-s) (by linarith) (by linarith))]

end OMA.S_mo_140435

open OMA.S_mo_140435 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140435.main) := by
  intro hmain
  obtain ⟨l₃, l₄, H⟩ := hmain L1 L2 (by simp [L1, L2]) 1 1 (by norm_num) le_rfl one_pos
  obtain ⟨x, y, x', y', e1, e2, h1, h2, hne, ho⟩ := bad l₃ l₄
  exact hne (H _ _ _ _ (cons x y e1 (sq_le_of_abs x h1)) (cons x' y' e2 (sq_le_of_abs x' h2)) ho)
