import OMAReductions.R_oeis_a361826_R1

open Real

namespace A361826H1

lemma cos_shift (k : ℕ) (x : ℝ) : cos x = cos (2 * π * k - x) := by
  have : 2 * π * k - x = -(x - k * (2 * π)) := by ring
  rw [this, cos_neg, cos_sub_nat_mul_two_pi]

lemma sin_shift (k : ℕ) (x : ℝ) : sin x = -sin (2 * π * k - x) := by
  have : 2 * π * k - x = -(x - k * (2 * π)) := by ring
  rw [this, sin_neg, sin_sub_nat_mul_two_pi, neg_neg]



lemma N_gt_two {N c : ℝ} (hc : ∀ x, cos x = cos (c - x)) (hs : ∀ x, sin x = -sin (c - x))
    (hc2 : 2 * π ≤ c) (hN : c < N ^ 2) (hN0 : 0 < N) : 2 < N := by
  have := Real.pi_gt_three
  nlinarith

lemma right_anti {N c : ℝ} (hc : ∀ x, cos x = cos (c - x)) (hs : ∀ x, sin x = -sin (c - x))
    (hc2 : 2 * π ≤ c) (hN : c < N ^ 2) (hN0 : 0 < N) : StrictAntiOn (fun x => N * cos x - √x) (Set.Icc c (c + π / 2)) := by
  intro x hx y hy hxy
  have hpi := Real.pi_pos
  have h1 : cos y < cos x := by
    rw [hc x, hc y, ← cos_neg (c - x), ← cos_neg (c - y)]
    apply Real.strictAntiOn_cos
    · constructor <;> linarith [hx.1, hx.2]
    · constructor <;> linarith [hy.1, hy.2]
    · linarith
  have h2 : √x ≤ √y := Real.sqrt_le_sqrt hxy.le
  simp only
  nlinarith

lemma left_neg {N c : ℝ} (hc : ∀ x, cos x = cos (c - x)) (hs : ∀ x, sin x = -sin (c - x))
    (hc2 : 2 * π ≤ c) (hN : c < N ^ 2) (hN0 : 0 < N) : ∀ x ∈ Set.Icc (c - π / 2) (c - π / 2 + 1 / N ^ 2), N * cos x - √x < 0 := by
  intro x hx
  have hpi := Real.pi_gt_three
  have hN2 := N_gt_two hc hs hc2 hN hN0
  have hcos : cos x ≤ 1 / N ^ 2 := by
    rw [hc x, ← sin_pi_div_two_sub]
    have := Real.sin_le (x := π / 2 - (c - x)) (by linarith [hx.1])
    linarith [hx.2]
  have hsq : 2 < √x := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [hx.1]
  have : N * cos x ≤ N * (1 / N ^ 2) := mul_le_mul_of_nonneg_left hcos hN0.le
  have h3 : N * (1 / N ^ 2) < 1 := by
    rw [show N * (1 / N ^ 2) = 1 / N by field_simp]
    rw [div_lt_one hN0]; linarith
  linarith

lemma right_pos {N c : ℝ} (hc : ∀ x, cos x = cos (c - x)) (hs : ∀ x, sin x = -sin (c - x))
    (hc2 : 2 * π ≤ c) (hN : c < N ^ 2) (hN0 : 0 < N) : ∀ x ∈ Set.Icc (c - 1 / N ^ 2) c, 0 < N * cos x - √x := by
  intro x hx
  have hpi := Real.pi_gt_three
  have hN2 := N_gt_two hc hs hc2 hN hN0
  set t := c - x with ht
  have ht0 : 0 ≤ t := by linarith [hx.2]
  have htb : t ≤ 1 / N ^ 2 := by linarith [hx.1]
  have hNt : N ^ 2 * t ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htb; linarith
  have ht6 : t ≤ 1 / 4 := by
    have : 1 / N ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have hcx : cos x = cos t := hc x
  have hpos : 0 < 1 - t ^ 2 / 2 := by nlinarith
  have hx0 : 0 ≤ x := by linarith
  have key : x < (N * cos x) ^ 2 := by
    rw [hcx, mul_pow]
    have h1 : (1 - t ^ 2 / 2) ^ 2 ≤ cos t ^ 2 := by
      apply pow_le_pow_left₀ hpos.le hcos
    have h2 : 1 - t ^ 2 ≤ (1 - t ^ 2 / 2) ^ 2 := by nlinarith
    have h3 : N ^ 2 * t ^ 2 ≤ t := by nlinarith
    have : x = c - t := by rw [ht]; ring
    nlinarith
  have hNc : 0 < N * cos x := by rw [hcx]; nlinarith
  have : √x < N * cos x := (Real.sqrt_lt' hNc).2 key
  linarith

lemma mid_mono {N c : ℝ} (hc : ∀ x, cos x = cos (c - x)) (hs : ∀ x, sin x = -sin (c - x))
    (hc2 : 2 * π ≤ c) (hN : c < N ^ 2) (hN0 : 0 < N) : StrictMonoOn (fun x => N ^ 2 * cos x ^ 2 - x)
    (Set.Icc (c - π / 2 + 1 / N ^ 2) (c - 1 / N ^ 2)) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hN2 := N_gt_two hc hs hc2 hN hN0
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact Continuous.continuousOn (by fun_prop)
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun x => N ^ 2 * cos x ^ 2 - x)
        (N ^ 2 * (2 * cos x * (-sin x)) - 1) x := by
      have hf : (fun x => N ^ 2 * cos x ^ 2 - x) = (fun x => N ^ 2 * (cos x * cos x) - x) := by
        funext y; ring
      rw [hf]
      have h1 : HasDerivAt (fun y => cos y * cos y) (-sin x * cos x + cos x * -sin x) x :=
        (hasDerivAt_cos x).mul (hasDerivAt_cos x)
      have h2 : HasDerivAt (fun y => N ^ 2 * (cos y * cos y))
          (N ^ 2 * (-sin x * cos x + cos x * -sin x)) x := h1.const_mul _
      have h3 : HasDerivAt (fun y => N ^ 2 * (cos y * cos y) - y)
          (N ^ 2 * (-sin x * cos x + cos x * -sin x) - 1) x := h2.sub (hasDerivAt_id' x)
      exact h3.congr_deriv (by ring)
    rw [hd.deriv]
    set t := c - x with ht
    have ht1 : 1 / N ^ 2 < t := by linarith [hx.2]
    have ht2 : t < π / 2 - 1 / N ^ 2 := by linarith [hx.1]
    have hβ : 0 < 1 / N ^ 2 := by positivity
    have e : 2 * cos x * (-sin x) = sin (2 * t) := by
      rw [hc x, hs x, sin_two_mul]; ring
    rw [e]
    have hsin : 1 / N ^ 2 < sin (2 * t) := by
      rcases le_or_gt (2 * t) (π / 2) with h | h
      · have := Real.mul_le_sin (x := 2 * t) (by linarith) h
        have : 2 / π * (2 * t) > 1 / N ^ 2 := by
          rw [gt_iff_lt, ← sub_pos]
          have : 2 / π * (2 * t) - 1 / N ^ 2 = (4 * t - π * (1 / N ^ 2)) / π := by
            field_simp; ring
          rw [this]; apply div_pos _ (by linarith); nlinarith
        linarith
      · have := Real.mul_le_sin (x := π - 2 * t) (by linarith) (by linarith)
        rw [sin_pi_sub] at this
        have : 2 / π * (π - 2 * t) > 1 / N ^ 2 := by
          rw [gt_iff_lt, ← sub_pos]
          have : 2 / π * (π - 2 * t) - 1 / N ^ 2 = (2 * (π - 2 * t) - π * (1 / N ^ 2)) / π := by
            field_simp
          rw [this]; apply div_pos _ (by linarith); nlinarith
        linarith
    have : N ^ 2 * (1 / N ^ 2) = 1 := by field_simp
    have h' : N ^ 2 * (1 / N ^ 2) < N ^ 2 * sin (2 * t) :=
      mul_lt_mul_of_pos_left hsin (by positivity)
    linarith


lemma core_count {N c : ℝ} (hc : ∀ x, cos x = cos (c - x)) (hs : ∀ x, sin x = -sin (c - x))
    (hc2 : 2 * π ≤ c) (hN : c < N ^ 2) (hN0 : 0 < N) :
    ({x : ℝ | 0 ≤ x ∧ N * cos x = √x} ∩ Set.Icc (c - π / 2) (c + π / 2)).ncard = 2 := by
  have hpi := Real.pi_gt_three
  have hN2 := N_gt_two hc hs hc2 hN hN0
  have hβ0 : 0 < 1 / N ^ 2 := by positivity
  have hβ4 : 1 / N ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hcont : Continuous (fun x => N * cos x - √x) := by fun_prop
  have hpq : c - π / 2 + 1 / N ^ 2 ≤ c - 1 / N ^ 2 := by linarith
  -- the root left of the centre
  have hfp := left_neg hc hs hc2 hN hN0 (c - π / 2 + 1 / N ^ 2) ⟨by linarith, le_refl _⟩
  have hfq := right_pos hc hs hc2 hN hN0 (c - 1 / N ^ 2) ⟨le_refl _, by linarith⟩
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc hpq hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hfp.le, hfq.le⟩)
  -- the root right of the centre
  have hfc := right_pos hc hs hc2 hN hN0 c ⟨by linarith, le_refl _⟩
  have hfe : N * cos (c + π / 2) - √(c + π / 2) ≤ 0 := by
    have : cos (c + π / 2) = 0 := by
      rw [hc, show c - (c + π / 2) = -(π / 2) by ring, cos_neg, cos_pi_div_two]
    rw [this, mul_zero, zero_sub, neg_nonpos]
    exact Real.sqrt_nonneg _
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' (show c ≤ c + π / 2 by linarith)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hfe, hfc.le⟩)
  simp only at hfa hfb hfc
  have hcb : c < b := by
    rcases eq_or_lt_of_le hb.1 with h | h
    · rw [← h] at hfb; linarith
    · exact h
  have hab : a ≠ b := by
    intro h; linarith [ha.2]
  have hsq : ∀ x, 0 ≤ x → N * cos x - √x = 0 → N ^ 2 * cos x ^ 2 - x = 0 := by
    intro x hx0 hx
    have e : N * cos x = √x := by linarith
    have : (N * cos x) ^ 2 = x := by rw [e, Real.sq_sqrt hx0]
    nlinarith
  have hset : {x : ℝ | 0 ≤ x ∧ N * cos x = √x} ∩ Set.Icc (c - π / 2) (c + π / 2) = {a, b} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hxe⟩, hx1, hx2⟩
      have hf : N * cos x - √x = 0 := by rw [hxe]; ring
      rcases le_or_gt c x with hcx | hcx
      · right
        exact right_anti hc hs hc2 hN hN0 |>.injOn ⟨hcx, hx2⟩ hb (hf.trans hfb.symm)
      · left
        rcases lt_or_ge x (c - π / 2 + 1 / N ^ 2) with h1 | h1
        · have := left_neg hc hs hc2 hN hN0 x ⟨hx1, h1.le⟩
          linarith
        rcases lt_or_ge (c - 1 / N ^ 2) x with h2 | h2
        · have := right_pos hc hs hc2 hN hN0 x ⟨h2.le, hcx.le⟩
          linarith
        have ha0 : 0 ≤ a := by linarith [ha.1]
        exact mid_mono hc hs hc2 hN hN0 |>.injOn ⟨h1, h2⟩ ha
          ((hsq x hx0 hf).trans (hsq a ha0 hfa).symm)
    · rintro (rfl | rfl)
      · refine ⟨⟨by linarith [ha.1], by linarith⟩, by linarith [ha.1], by linarith [ha.2]⟩
      · refine ⟨⟨by linarith [hb.1], by linarith⟩, by linarith [hb.1], hb.2⟩
  rw [hset, Set.ncard_pair hab]

end A361826H1

open A361826H1

theorem OMA.solution : OMA.R_oeis_a361826_R1.H1 := by
  intro n k hn hk hlt
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  exact core_count (cos_shift k) (sin_shift k) (by nlinarith) hlt (by exact_mod_cast hn)
