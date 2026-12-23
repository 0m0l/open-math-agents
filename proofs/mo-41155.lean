import OMAStatements.S_mo_41155

open Complex MeasureTheory Set
open scoped ComplexOrder

namespace OMA41155

noncomputable def bd (e : ℝ) (F : ℂ → ℂ) : ℂ :=
  (∫ x in (0:ℝ)..e, F (x : ℂ)) - (∫ x in (0:ℝ)..e, F (x + e * I)) +
    I * (∫ y in (0:ℝ)..e, F (e + y * I)) - I * (∫ y in (0:ℝ)..e, F (y * I))

def Sq (e : ℝ) : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ e ∧ 0 ≤ z.im ∧ z.im ≤ e}

lemma sq1 {e x : ℝ} (hx : x ∈ Icc 0 e) : (x : ℂ) ∈ Sq e := by
  obtain ⟨h0, h1⟩ := hx
  exact ⟨by simpa using h0, by simpa using h1, by simp, by simpa using h0.trans h1⟩

lemma sq2 {e x : ℝ} (hx : x ∈ Icc 0 e) : (x + e * I : ℂ) ∈ Sq e := by
  obtain ⟨h0, h1⟩ := hx
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h0.trans h1, by simp⟩

lemma sq3 {e x : ℝ} (hx : x ∈ Icc 0 e) : (e + x * I : ℂ) ∈ Sq e := by
  obtain ⟨h0, h1⟩ := hx
  exact ⟨by simpa using h0.trans h1, by simp, by simpa using h0, by simpa using h1⟩

lemma sq4 {e x : ℝ} (hx : x ∈ Icc 0 e) : (x * I : ℂ) ∈ Sq e := by
  obtain ⟨h0, h1⟩ := hx
  exact ⟨by simp, by simpa using h0.trans h1, by simpa using h0, by simpa using h1⟩

lemma bd_congr {e : ℝ} (he : 0 ≤ e) {F G : ℂ → ℂ} (h : ∀ z ∈ Sq e, F z = G z) :
    bd e F = bd e G := by
  unfold bd
  have key : ∀ γ : ℝ → ℂ, (∀ x ∈ Icc 0 e, γ x ∈ Sq e) →
      ∫ x in (0:ℝ)..e, F (γ x) = ∫ x in (0:ℝ)..e, G (γ x) := by
    intro γ hγ
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le he] at hx
    exact h _ (hγ x hx)
  rw [key (fun x => (x : ℂ)) (fun x hx => sq1 hx), key (fun x => (x + e * I : ℂ)) (fun x hx => sq2 hx),
    key (fun x => (e + x * I : ℂ)) (fun x hx => sq3 hx), key (fun x => (x * I : ℂ)) (fun x hx => sq4 hx)]

lemma bd_holo {e : ℝ} (he : 0 ≤ e) {F : ℂ → ℂ} (h : ∀ z ∈ Sq e, DifferentiableAt ℂ F z) :
    bd e F = 0 := by
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F 0 (e + e * I) (by
    intro z hz
    refine (h z ?_).differentiableWithinAt
    simp only [mem_reProdIm, zero_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, uIcc_of_le he, zero_im, add_im, mul_im, zero_add, mem_Icc] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩)
  simpa [bd] using H

lemma bd_main {e : ℝ} (he : 0 ≤ e) {F G : ℂ → ℂ} (C : ℂ)
    (hG : ∀ z ∈ Sq e, DifferentiableAt ℂ G z)
    (h : ∀ z ∈ Sq e, F z = G z + z.im * C) : bd e F = - (e : ℂ) ^ 2 * C := by
  rw [bd_congr he h]
  have h0 := bd_holo he hG
  have key : ∀ γ : ℝ → ℂ, Continuous γ → (∀ x ∈ Icc 0 e, γ x ∈ Sq e) →
      ∫ x in (0:ℝ)..e, (G (γ x) + (γ x).im * C) =
        (∫ x in (0:ℝ)..e, G (γ x)) + (∫ x in (0:ℝ)..e, ((γ x).im : ℂ)) * C := by
    intro γ hc hγ
    rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const]
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le he]
      intro x hx
      exact ((hG _ (hγ x hx)).continuousAt.comp hc.continuousAt).continuousWithinAt
    · apply Continuous.intervalIntegrable
      fun_prop
  have k1 := key (fun x => (x : ℂ)) (by fun_prop) (fun x hx => sq1 hx)
  have k2 := key (fun x => (x + e * I : ℂ)) (by fun_prop) (fun x hx => sq2 hx)
  have k3 := key (fun x => (e + x * I : ℂ)) (by fun_prop) (fun x hx => sq3 hx)
  have k4 := key (fun x => (x * I : ℂ)) (by fun_prop) (fun x hx => sq4 hx)
  unfold bd at h0 ⊢
  rw [k1, k2, k3, k4]
  simp only [ofReal_im, add_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add, ofReal_zero, intervalIntegral.integral_zero, intervalIntegral.integral_const,
    sub_zero, real_smul]
  linear_combination h0

lemma bd_integral {e : ℝ} (he : 0 ≤ e) (H : ℝ → ℂ → ℂ)
    (hH : ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2) (Icc 0 e ×ˢ Sq e)) (c : ℂ)
    (hb : ∀ x ∈ Icc 0 e, bd e (H x) = c) :
    bd e (fun w => ∫ x in (0:ℝ)..e, H x w) = e * c := by
  have key : ∀ γ : ℝ → ℂ, Continuous γ → (∀ x ∈ Icc 0 e, γ x ∈ Sq e) →
      (∫ y in (0:ℝ)..e, ∫ x in (0:ℝ)..e, H x (γ y)) =
        (∫ x in (0:ℝ)..e, ∫ y in (0:ℝ)..e, H x (γ y)) ∧
      IntervalIntegrable (fun x => ∫ y in (0:ℝ)..e, H x (γ y)) volume 0 e := by
    intro γ hc hγ
    have hco : ContinuousOn (fun p : ℝ × ℝ => H p.1 (γ p.2)) (Icc 0 e ×ˢ Icc 0 e) := by
      refine hH.comp (f := fun p : ℝ × ℝ => (p.1, γ p.2)) (by fun_prop) ?_
      intro p hp
      exact ⟨hp.1, hγ _ hp.2⟩
    have hin : IntegrableOn (fun p : ℝ × ℝ => H p.1 (γ p.2)) (uIoc 0 e ×ˢ uIoc 0 e) := by
      refine (hco.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
      rw [uIoc_of_le he]
      exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    refine ⟨(MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun x y => H x (γ y)) hin).symm, ?_⟩
    rw [intervalIntegrable_iff]
    have h2 : Integrable (fun p : ℝ × ℝ => H p.1 (γ p.2))
        ((volume.restrict (uIoc 0 e)).prod (volume.restrict (uIoc 0 e))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hin
    have h3 := h2.integral_prod_left
    simpa only [intervalIntegral.integral_of_le he, uIoc_of_le he, IntegrableOn] using h3
  obtain ⟨a1, b1⟩ := key (fun x => (x : ℂ)) (by fun_prop) (fun x hx => sq1 hx)
  obtain ⟨a2, b2⟩ := key (fun x => (x + e * I : ℂ)) (by fun_prop) (fun x hx => sq2 hx)
  obtain ⟨a3, b3⟩ := key (fun x => (e + x * I : ℂ)) (by fun_prop) (fun x hx => sq3 hx)
  obtain ⟨a4, b4⟩ := key (fun x => (x * I : ℂ)) (by fun_prop) (fun x hx => sq4 hx)
  have hc : ∫ x in (0:ℝ)..e, bd e (H x) = e * c := by
    rw [intervalIntegral.integral_congr (g := fun _ => c)]
    · simp
    · intro x hx
      rw [uIcc_of_le he] at hx
      exact hb x hx
  rw [← hc]
  unfold bd
  rw [intervalIntegral.integral_sub ((b1.sub b2).add (b3.const_mul I)) (b4.const_mul I),
    intervalIntegral.integral_add (b1.sub b2) (b3.const_mul I),
    intervalIntegral.integral_sub b1 b2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rw [a1, a2, a3, a4]

lemma sum_shift (N : ℕ) (a : ℤ → ℂ) (h : ∀ k, a (k + N) = a k) :
    ∑ k ∈ Finset.range N, a ((k : ℤ) + 1) = ∑ k ∈ Finset.range N, a (k : ℤ) := by
  have h1 := Finset.sum_range_succ (fun k : ℕ => a (k : ℤ)) N
  have h2 := Finset.sum_range_succ' (fun k : ℕ => a (k : ℤ)) N
  have h3 : a (N : ℤ) = a 0 := by simpa using h 0
  push_cast at h1 h2
  rw [h1, h3] at h2
  exact (add_right_cancel h2).symm

noncomputable def P (e : ℝ) (k l : ℤ) : ℂ := (k : ℂ) * e + (l : ℂ) * e * I

lemma P_succ_left (e : ℝ) (k l : ℤ) : P e (k + 1) l = P e k l + e := by
  unfold P; push_cast; ring

lemma P_succ_right (e : ℝ) (k l : ℤ) : P e k (l + 1) = P e k l + e * I := by
  unfold P; push_cast; ring

lemma P_add_left {N : ℕ} (hN : 0 < N) (k l : ℤ) :
    P (1 / N) (k + N) l = P (1 / N) k l + 1 := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold P; push_cast; field_simp; ring

lemma P_add_right {N : ℕ} (hN : 0 < N) (k l : ℤ) :
    P (1 / N) k (l + N) = P (1 / N) k l + I := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold P; push_cast; field_simp; ring

lemma cancel {N : ℕ} (hN : 0 < N) (K : ℤ → ℤ → ℂ → ℂ)
    (h1 : ∀ k l z, K (k + N) l z = K k l z) (h2 : ∀ k l z, K k (l + N) z = K k l z)
    (p1 : ∀ k l z, K k l (z + 1) = K k l z) (p2 : ∀ k l z, K k l (z + I) = K k l z)
    (e : ℝ) (he : e = 1 / N) :
    ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, bd e (fun z => K k l (P e k l + z)) =
    ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (((∫ x in (0:ℝ)..e, K k l (P e k l + x)) - ∫ x in (0:ℝ)..e, K k (l - 1) (P e k l + x)) -
       I * ((∫ y in (0:ℝ)..e, K k l (P e k l + y * I)) -
        ∫ y in (0:ℝ)..e, K (k - 1) l (P e k l + y * I))) := by
  have top : ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (∫ x in (0:ℝ)..e, K k l (P e k l + (x + e * I))) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (∫ x in (0:ℝ)..e, K k (l - 1) (P e k l + x)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have := sum_shift N (fun l => ∫ x in (0:ℝ)..e, K k (l - 1) (P e k l + x)) (by
      intro l
      subst he
      simp only [P_add_right hN]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [show l + N - 1 = l - 1 + N by ring, h2,
        show P (1 / N) k l + I + x = P (1 / N) k l + x + I by ring, p2])
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [P_succ_right, add_sub_cancel_right]
    congr 1; ring
  have right : ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (∫ y in (0:ℝ)..e, K k l (P e k l + (e + y * I))) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (∫ y in (0:ℝ)..e, K (k - 1) l (P e k l + y * I)) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (f := fun k l : ℕ => (∫ y in (0:ℝ)..e, K (k - 1) l (P e k l + y * I)))]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := sum_shift N (fun k => ∫ y in (0:ℝ)..e, K (k - 1) l (P e k l + y * I)) (by
      intro k
      subst he
      simp only [P_add_left hN]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [show k + N - 1 = k - 1 + N by ring, h1,
        show P (1 / N) k l + 1 + x * I = P (1 / N) k l + x * I + 1 by ring, p1])
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [P_succ_left, add_sub_cancel_right]
    congr 1; ring
  unfold bd
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, top, right, mul_sub]
  ring

lemma edge1 {e x : ℝ} (hx : x ∈ Icc 0 e) (k l : ℤ) : P e k l + x - P e k l ∈ Sq e := by
  simpa using sq1 hx

lemma edge2 {e x : ℝ} (hx : x ∈ Icc 0 e) (k l : ℤ) : P e k l + x - P e k (l - 1) ∈ Sq e := by
  have h := P_succ_right e k (l - 1)
  rw [sub_add_cancel] at h
  rw [h, show P e k (l - 1) + e * I + x - P e k (l - 1) = x + e * I by ring]
  exact sq2 hx

lemma edge3 {e x : ℝ} (hx : x ∈ Icc 0 e) (k l : ℤ) : P e k l + x * I - P e k l ∈ Sq e := by
  simpa using sq4 hx

lemma edge4 {e x : ℝ} (hx : x ∈ Icc 0 e) (k l : ℤ) : P e k l + x * I - P e (k - 1) l ∈ Sq e := by
  have h := P_succ_left e (k - 1) l
  rw [sub_add_cancel] at h
  rw [h, show P e (k - 1) l + e + x * I - P e (k - 1) l = e + x * I by ring]
  exact sq3 hx

theorem core {ι : Type} (N : ℕ) (hN : 0 < N) (e : ℝ) (he : e = 1 / N)
    (σ : ℤ → ℤ → ℤ → ℤ → ι)
    (s1 : ∀ k l a b, σ (k + N) l a b = σ k l a b)
    (s2 : ∀ k l a b, σ k (l + N) a b = σ k l a b)
    (s3 : ∀ k l a b, σ k l (a + N) b = σ k l a b)
    (s4 : ∀ k l a b, σ k l a (b + N) = σ k l a b)
    (W : ι → Set (ℂ × ℂ))
    (hW : ∀ k l a b z w, z - P e k l ∈ Sq e → w - P e a b ∈ Sq e → (z, w) ∈ W (σ k l a b))
    (g : ι → ι → ℂ → ℂ → ℂ) (Y Y' : ι → ℂ → ℂ → ℂ)
    (g1 : ∀ i j z w, g i j (z + 1) w = g i j z w)
    (g2 : ∀ i j z w, g i j (z + I) w = g i j z w)
    (g3 : ∀ i j z w, g i j z (w + 1) = g i j z w)
    (g4 : ∀ i j z w, g i j z (w + I) = g i j z w)
    (y1 : ∀ i z w, Y i (z + 1) w = Y i z w)
    (y2 : ∀ i z w, Y i (z + I) w = Y i z w)
    (y3 : ∀ i z w, Y i z (w + 1) = Y i z w)
    (y4 : ∀ i z w, Y i z (w + I) = Y i z w)
    (y1' : ∀ i z w, Y' i (z + 1) w = Y' i z w)
    (y2' : ∀ i z w, Y' i (z + I) w = Y' i z w)
    (y3' : ∀ i z w, Y' i z (w + 1) = Y' i z w)
    (y4' : ∀ i z w, Y' i z (w + I) = Y' i z w)
    (hg : ∀ i j z w, (z, w) ∈ W i → (z, w) ∈ W j →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => g i j p.1 p.2) (z, w))
    (hY : ∀ k l a b, ∃ m : ℂ, ∀ z w, z - P e k l ∈ Sq e → w - P e a b ∈ Sq e →
      Y (σ k l a b) z w = z.im + m)
    (hY' : ∀ k l a b, ∃ m : ℂ, ∀ z w, z - P e k l ∈ Sq e → w - P e a b ∈ Sq e →
      Y' (σ k l a b) z w = w.im + m)
    (coc : ∀ i j k z w, (z, w) ∈ W i → (z, w) ∈ W j → (z, w) ∈ W k →
      (Y j z w - Y i z w) * (Y' k z w - Y' j z w) = g j k z w - g i k z w + g i j z w) :
    False := by
  have he0 : 0 ≤ e := by rw [he]; positivity
  choose m hm using hY
  choose m' hm' using hY'
  obtain ⟨D, hD⟩ : ∃ D : ι → ι → ℂ → ℂ → ℂ, ∀ i j z w,
      D i j z w = g i j z w - Y i z w * (Y' j z w - Y' i z w) := ⟨_, fun _ _ _ _ => rfl⟩
  have hcoc : ∀ i j k z w, (z, w) ∈ W i → (z, w) ∈ W j → (z, w) ∈ W k →
      D i k z w = D i j z w + D j k z w := by
    intro i j k z w hi hj hk
    have := coc i j k z w hi hj hk
    rw [hD, hD, hD]
    linear_combination this
  -- continuity of the difference cochain
  have hDc : ∀ k l a b k' l' a' b', ContinuousOn
      (fun p : ℂ × ℂ => D (σ k l a b) (σ k' l' a' b') p.1 p.2)
      {p | (p.1 - P e k l ∈ Sq e ∧ p.1 - P e k' l' ∈ Sq e) ∧
        (p.2 - P e a b ∈ Sq e ∧ p.2 - P e a' b' ∈ Sq e)} := by
    intro k l a b k' l' a' b'
    simp only [hD]
    refine ContinuousOn.sub ?_ (ContinuousOn.mul ?_ (ContinuousOn.sub ?_ ?_))
    · intro p hp
      exact (hg _ _ p.1 p.2 (hW _ _ _ _ _ _ hp.1.1 hp.2.1)
        (hW _ _ _ _ _ _ hp.1.2 hp.2.2)).continuousAt.continuousWithinAt
    · refine ContinuousOn.congr (f := fun p : ℂ × ℂ => (p.1.im : ℂ) + m k l a b) (by fun_prop) ?_
      intro p hp
      exact hm _ _ _ _ _ _ hp.1.1 hp.2.1
    · refine ContinuousOn.congr (f := fun p : ℂ × ℂ => (p.2.im : ℂ) + m' k' l' a' b')
        (by fun_prop) ?_
      intro p hp
      exact hm' _ _ _ _ _ _ hp.1.2 hp.2.2
    · refine ContinuousOn.congr (f := fun p : ℂ × ℂ => (p.2.im : ℂ) + m' k l a b)
        (by fun_prop) ?_
      intro p hp
      exact hm' _ _ _ _ _ _ hp.1.1 hp.2.1
  have hDi : ∀ (γ : ℝ → ℂ), Continuous γ → ∀ k l a b k' l' a' b' w,
      (∀ x ∈ Icc 0 e, γ x - P e k l ∈ Sq e) → (∀ x ∈ Icc 0 e, γ x - P e k' l' ∈ Sq e) →
      w - P e a b ∈ Sq e → w - P e a' b' ∈ Sq e →
      IntervalIntegrable (fun x => D (σ k l a b) (σ k' l' a' b') (γ x) w) volume 0 e := by
    intro γ hγ k l a b k' l' a' b' w h1 h2 h3 h4
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he0]
    refine (hDc k l a b k' l' a' b').comp (f := fun x : ℝ => (γ x, w)) (by fun_prop) ?_
    intro x hx
    exact ⟨⟨h1 x hx, h2 x hx⟩, ⟨h3, h4⟩⟩
  obtain ⟨H, hH⟩ : ∃ H : ℤ → ℤ → ℝ → ℂ → ℂ, ∀ a b x w, H a b x w =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (D (σ k (l - 1) a b) (σ k l a b) (P e k l + x) w -
          I * D (σ (k - 1) l a b) (σ k l a b) (P e k l + x * I) w -
          e * Y' (σ k l a b) (P e k l) w) := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℤ → ℤ → ℂ → ℂ, ∀ a b w, M a b w = ∫ x in (0:ℝ)..e, H a b x w :=
    ⟨_, fun _ _ _ => rfl⟩
  have hP0 : ∀ k l, P e k l - P e k l ∈ Sq e := by
    intro k l
    simp [Sq, he0]
  have hMs : ∀ a b w, w - P e a b ∈ Sq e → M a b w =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        ((∫ x in (0:ℝ)..e, D (σ k (l - 1) a b) (σ k l a b) (P e k l + x) w) -
          I * (∫ x in (0:ℝ)..e, D (σ (k - 1) l a b) (σ k l a b) (P e k l + x * I) w) -
          e * (e * Y' (σ k l a b) (P e k l) w)) := by
    intro a b w hw
    have i1 : ∀ k l : ℤ, IntervalIntegrable
        (fun x : ℝ => D (σ k (l - 1) a b) (σ k l a b) (P e k l + x) w) volume 0 e :=
      fun k l => hDi (fun x => P e k l + x) (by fun_prop) _ _ _ _ _ _ _ _ _
        (fun x hx => edge2 hx k l) (fun x hx => edge1 hx k l) hw hw
    have i2 : ∀ k l : ℤ, IntervalIntegrable
        (fun x : ℝ => D (σ (k - 1) l a b) (σ k l a b) (P e k l + x * I) w) volume 0 e :=
      fun k l => hDi (fun x => P e k l + x * I) (by fun_prop) _ _ _ _ _ _ _ _ _
        (fun x hx => edge4 hx k l) (fun x hx => edge3 hx k l) hw hw
    have i3 : ∀ c : ℂ, IntervalIntegrable (fun _ : ℝ => c) volume 0 e :=
      fun c => intervalIntegrable_const
    rw [hM]
    simp only [hH]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [intervalIntegral.integral_sub ((i1 _ _).sub ((i2 _ _).const_mul I)) (i3 _),
          intervalIntegral.integral_sub (i1 _ _) ((i2 _ _).const_mul I),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp
      · intro l _
        exact ((i1 _ _).sub ((i2 _ _).const_mul I)).sub (i3 _)
    · intro k _
      have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := e) (Finset.range N)
        (f := fun (l : ℕ) (x : ℝ) => D (σ k (l - 1) a b) (σ k l a b) (P e k l + x) w -
          I * D (σ (k - 1) l a b) (σ k l a b) (P e k l + x * I) w -
          e * Y' (σ k l a b) (P e k l) w)
        (fun l _ => ((i1 k l).sub ((i2 k l).const_mul I)).sub (i3 _))
      refine this.congr ?_
      intro x _
      simp only [Finset.sum_apply]
  -- the function M is well defined on the edges of the second grid
  have F1 : ∀ a b a' b' w, w - P e a b ∈ Sq e → w - P e a' b' ∈ Sq e → M a b w = M a' b' w := by
    intro a b a' b' w hw hw'
    obtain ⟨K, hK⟩ : ∃ K : ℤ → ℤ → ℂ → ℂ, ∀ k l z,
        K k l z = D (σ k l a b) (σ k l a' b') z w := ⟨_, fun _ _ _ => rfl⟩
    have C := cancel hN K (by intro k l z; rw [hK, hK, s1, s1])
      (by intro k l z; rw [hK, hK, s2, s2])
      (by intro k l z; rw [hK, hK]; simp only [hD, g1, y1, y1'])
      (by intro k l z; rw [hK, hK]; simp only [hD, g2, y2, y2']) e he
    have B : ∀ k l, bd e (fun z => K k l (P e k l + z)) =
        e ^ 2 * (m' k l a' b' - m' k l a b) := by
      intro k l
      rw [bd_main he0 (G := fun z => g (σ k l a b) (σ k l a' b') (P e k l + z) w -
        ((P e k l).im + m k l a b) * (m' k l a' b' - m' k l a b))
        (-(m' k l a' b' - m' k l a b)) ?_ ?_]
      · ring
      · intro z hz
        have h1 : P e k l + z - P e k l ∈ Sq e := by simpa using hz
        have h0 := hg (σ k l a b) (σ k l a' b') (P e k l + z) w (hW _ _ _ _ _ _ h1 hw)
          (hW _ _ _ _ _ _ h1 hw')
        have h2 : DifferentiableAt ℂ
            (fun z : ℂ => g (σ k l a b) (σ k l a' b') (P e k l + z) w) z :=
          DifferentiableAt.comp (g := fun p : ℂ × ℂ => g (σ k l a b) (σ k l a' b') p.1 p.2) z
            (f := fun z => (P e k l + z, w)) h0 (by fun_prop)
        exact h2.sub_const _
      · intro z hz
        have h1 : P e k l + z - P e k l ∈ Sq e := by simpa using hz
        rw [hK, hD, hm _ _ _ _ _ _ h1 hw, hm' _ _ _ _ _ _ h1 hw', hm' _ _ _ _ _ _ h1 hw]
        rw [add_im]; push_cast; ring
    simp only [B] at C
    rw [hMs a b w hw, hMs a' b' w hw', eq_comm, ← sub_eq_zero]
    have hterm : ∀ k l : ℤ,
        ((∫ x in (0:ℝ)..e, D (σ k (l - 1) a' b') (σ k l a' b') (P e k l + x) w) -
          I * (∫ x in (0:ℝ)..e, D (σ (k - 1) l a' b') (σ k l a' b') (P e k l + x * I) w) -
          e * (e * Y' (σ k l a' b') (P e k l) w)) -
        ((∫ x in (0:ℝ)..e, D (σ k (l - 1) a b) (σ k l a b) (P e k l + x) w) -
          I * (∫ x in (0:ℝ)..e, D (σ (k - 1) l a b) (σ k l a b) (P e k l + x * I) w) -
          e * (e * Y' (σ k l a b) (P e k l) w)) =
        (((∫ x in (0:ℝ)..e, K k l (P e k l + x)) - ∫ x in (0:ℝ)..e, K k (l - 1) (P e k l + x)) -
          I * ((∫ y in (0:ℝ)..e, K k l (P e k l + y * I)) -
          ∫ y in (0:ℝ)..e, K (k - 1) l (P e k l + y * I))) -
        e ^ 2 * (m' k l a' b' - m' k l a b) := by
      intro k l
      have j1 : (∫ x in (0:ℝ)..e, D (σ k (l - 1) a' b') (σ k l a' b') (P e k l + x) w) -
          (∫ x in (0:ℝ)..e, D (σ k (l - 1) a b) (σ k l a b) (P e k l + x) w) =
          (∫ x in (0:ℝ)..e, K k l (P e k l + x)) - ∫ x in (0:ℝ)..e, K k (l - 1) (P e k l + x) := by
        simp only [hK]
        rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le he0] at hx
          have q1 := edge1 hx k l
          have q2 := edge2 hx k l
          have c1 := hcoc (σ k (l - 1) a b) (σ k l a b) (σ k l a' b') _ _ (hW _ _ _ _ _ _ q2 hw)
            (hW _ _ _ _ _ _ q1 hw) (hW _ _ _ _ _ _ q1 hw')
          have c2 := hcoc (σ k (l - 1) a b) (σ k (l - 1) a' b') (σ k l a' b') _ _
            (hW _ _ _ _ _ _ q2 hw) (hW _ _ _ _ _ _ q2 hw') (hW _ _ _ _ _ _ q1 hw')
          linear_combination c1 - c2
        · exact hDi _ (by fun_prop) _ _ _ _ _ _ _ _ _ (fun x hx => edge1 hx k l)
            (fun x hx => edge1 hx k l) hw hw'
        · exact hDi _ (by fun_prop) _ _ _ _ _ _ _ _ _ (fun x hx => edge2 hx k l)
            (fun x hx => edge2 hx k l) hw hw'
        · exact hDi _ (by fun_prop) _ _ _ _ _ _ _ _ _ (fun x hx => edge2 hx k l)
            (fun x hx => edge1 hx k l) hw' hw'
        · exact hDi _ (by fun_prop) _ _ _ _ _ _ _ _ _ (fun x hx => edge2 hx k l)
            (fun x hx => edge1 hx k l) hw hw
      have j2 : (∫ x in (0:ℝ)..e, D (σ (k - 1) l a' b') (σ k l a' b') (P e k l + x * I) w) -
          (∫ x in (0:ℝ)..e, D (σ (k - 1) l a b) (σ k l a b) (P e k l + x * I) w) =
          (∫ x in (0:ℝ)..e, K k l (P e k l + x * I)) -
            ∫ x in (0:ℝ)..e, K (k - 1) l (P e k l + x * I) := by
        simp only [hK]
        rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le he0] at hx
          have q1 := edge3 hx k l
          have q2 := edge4 hx k l
          have c1 := hcoc (σ (k - 1) l a b) (σ k l a b) (σ k l a' b') _ _ (hW _ _ _ _ _ _ q2 hw)
            (hW _ _ _ _ _ _ q1 hw) (hW _ _ _ _ _ _ q1 hw')
          have c2 := hcoc (σ (k - 1) l a b) (σ (k - 1) l a' b') (σ k l a' b') _ _
            (hW _ _ _ _ _ _ q2 hw) (hW _ _ _ _ _ _ q2 hw') (hW _ _ _ _ _ _ q1 hw')
          linear_combination c1 - c2
        · exact hDi _ (by fun_prop) _ _ _ _ _ _ _ _ _ (fun x hx => edge3 hx k l)
            (fun x hx => edge3 hx k l) hw hw'
        · exact hDi _ (by fun_prop) _ _ _ _ _ _ _ _ _ (fun x hx => edge4 hx k l)
            (fun x hx => edge4 hx k l) hw hw'
        · exact hDi _ (by fun_prop) _ _ _ _ _ _ _ _ _ (fun x hx => edge4 hx k l)
            (fun x hx => edge3 hx k l) hw' hw'
        · exact hDi _ (by fun_prop) _ _ _ _ _ _ _ _ _ (fun x hx => edge4 hx k l)
            (fun x hx => edge3 hx k l) hw hw
      rw [hm' _ _ _ _ _ _ (hP0 k l) hw, hm' _ _ _ _ _ _ (hP0 k l) hw']
      linear_combination j1 - I * j2
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, hterm]
    simp only [Finset.sum_sub_distrib] at C ⊢
    rw [← C]
    ring
  -- the boundary integrals of M
  have F2 : ∀ a b, bd e (fun w => M a b (P e a b + w)) = e * (e ^ 3 * N ^ 2) := by
    intro a b
    simp only [hM]
    refine bd_integral he0 (fun x w => H a b x (P e a b + w)) ?_ (e ^ 3 * N ^ 2) ?_
    · simp only [hH]
      refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ => ?_
      refine ContinuousOn.sub (ContinuousOn.sub ?_ (continuousOn_const.mul ?_))
        (continuousOn_const.mul ?_)
      · refine (hDc k (l - 1) a b k l a b).comp
          (f := fun p : ℝ × ℂ => (P e k l + p.1, P e a b + p.2)) (by fun_prop) ?_
        intro p hp
        exact ⟨⟨edge2 hp.1 k l, edge1 hp.1 k l⟩, by simpa using hp.2, by simpa using hp.2⟩
      · refine (hDc (k - 1) l a b k l a b).comp
          (f := fun p : ℝ × ℂ => (P e k l + p.1 * I, P e a b + p.2)) (by fun_prop) ?_
        intro p hp
        exact ⟨⟨edge4 hp.1 k l, edge3 hp.1 k l⟩, by simpa using hp.2, by simpa using hp.2⟩
      · refine ContinuousOn.congr
          (f := fun p : ℝ × ℂ => ((P e a b + p.2).im : ℂ) + m' k l a b) (by fun_prop) ?_
        intro p hp
        exact hm' _ _ _ _ _ _ (hP0 k l) (by simpa using hp.2)
    · intro x hx
      have hgd : ∀ k l k' l' : ℤ, ∀ z w, z - P e k l ∈ Sq e → z - P e k' l' ∈ Sq e → w ∈ Sq e →
          DifferentiableAt ℂ (fun w => g (σ k l a b) (σ k' l' a b) z (P e a b + w)) w := by
        intro k l k' l' z w h1 h2 h3
        have h4 : P e a b + w - P e a b ∈ Sq e := by simpa using h3
        have h0 := hg (σ k l a b) (σ k' l' a b) z (P e a b + w) (hW _ _ _ _ _ _ h1 h4)
          (hW _ _ _ _ _ _ h2 h4)
        exact DifferentiableAt.comp (g := fun p : ℂ × ℂ => g (σ k l a b) (σ k' l' a b) p.1 p.2) w
          (f := fun w => (z, P e a b + w)) h0 (by fun_prop)
      rw [bd_main he0 (G := fun w => ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        ((g (σ k (l - 1) a b) (σ k l a b) (P e k l + x) (P e a b + w) -
            ((P e k l + x).im + m k (l - 1) a b) * (m' k l a b - m' k (l - 1) a b)) -
          I * (g (σ (k - 1) l a b) (σ k l a b) (P e k l + x * I) (P e a b + w) -
            ((P e k l + x * I).im + m (k - 1) l a b) * (m' k l a b - m' (k - 1) l a b)) -
          e * ((P e a b).im + m' k l a b))) (-(e * N ^ 2)) ?_ ?_]
      · ring
      · intro w hw
        refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => ?_
        refine DifferentiableAt.sub (DifferentiableAt.sub ?_ (DifferentiableAt.const_mul ?_ _))
          (differentiableAt_const _)
        · exact (hgd _ _ _ _ _ _ (edge2 hx k l) (edge1 hx k l) hw).sub_const _
        · exact (hgd _ _ _ _ _ _ (edge4 hx k l) (edge3 hx k l) hw).sub_const _
      · intro w hw
        have h4 : P e a b + w - P e a b ∈ Sq e := by simpa using hw
        have hterm : ∀ k l : ℤ,
            D (σ k (l - 1) a b) (σ k l a b) (P e k l + x) (P e a b + w) -
              I * D (σ (k - 1) l a b) (σ k l a b) (P e k l + x * I) (P e a b + w) -
              e * Y' (σ k l a b) (P e k l) (P e a b + w) =
            ((g (σ k (l - 1) a b) (σ k l a b) (P e k l + x) (P e a b + w) -
                ((P e k l + x).im + m k (l - 1) a b) * (m' k l a b - m' k (l - 1) a b)) -
              I * (g (σ (k - 1) l a b) (σ k l a b) (P e k l + x * I) (P e a b + w) -
                ((P e k l + x * I).im + m (k - 1) l a b) * (m' k l a b - m' (k - 1) l a b)) -
              e * ((P e a b).im + m' k l a b)) + w.im * (-e) := by
          intro k l
          rw [hD, hD, hm _ _ _ _ _ _ (edge2 hx k l) h4, hm' _ _ _ _ _ _ (edge1 hx k l) h4,
            hm' _ _ _ _ _ _ (edge2 hx k l) h4, hm _ _ _ _ _ _ (edge4 hx k l) h4,
            hm' _ _ _ _ _ _ (edge3 hx k l) h4, hm' _ _ _ _ _ _ (edge4 hx k l) h4,
            hm' _ _ _ _ _ _ (hP0 k l) h4, add_im (P e a b) w]
          push_cast
          ring
        simp only [hH, hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  have F3 := cancel hN M
    (by intro a b w; rw [hM, hM]; simp only [hH, s3])
    (by intro a b w; rw [hM, hM]; simp only [hH, s4])
    (by intro a b w; rw [hM, hM]; simp only [hH, hD, g3, y3, y3'])
    (by intro a b w; rw [hM, hM]; simp only [hH, hD, g4, y4, y4']) e he
  have F4 : ∀ a b : ℤ, (((∫ x in (0:ℝ)..e, M a b (P e a b + x)) -
      ∫ x in (0:ℝ)..e, M a (b - 1) (P e a b + x)) -
       I * ((∫ y in (0:ℝ)..e, M a b (P e a b + y * I)) -
        ∫ y in (0:ℝ)..e, M (a - 1) b (P e a b + y * I))) = 0 := by
    intro a b
    have e1 : (∫ x in (0:ℝ)..e, M a b (P e a b + x)) =
        ∫ x in (0:ℝ)..e, M a (b - 1) (P e a b + x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le he0] at hx
      exact F1 _ _ _ _ _ (edge1 hx _ _) (edge2 hx _ _)
    have e2 : (∫ y in (0:ℝ)..e, M a b (P e a b + y * I)) =
        ∫ y in (0:ℝ)..e, M (a - 1) b (P e a b + y * I) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le he0] at hx
      exact F1 _ _ _ _ _ (edge3 hx _ _) (edge4 hx _ _)
    rw [e1, e2]; simp
  simp only [F2, F4, Finset.sum_const, Finset.card_range, smul_zero] at F3
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [he] at F3
  push_cast at F3
  simp only [nsmul_eq_mul] at F3
  field_simp at F3
  norm_num at F3

def Lam : AddSubgroup (Fin 2 → ℂ) where
  carrier := {z | ∀ i, ∃ a b : ℤ, z i = a + b * I}
  add_mem' := by
    intro x y hx hy i
    obtain ⟨a, b, h⟩ := hx i
    obtain ⟨c, d, h'⟩ := hy i
    exact ⟨a + c, b + d, by rw [Pi.add_apply, h, h']; push_cast; ring⟩
  zero_mem' := fun i => ⟨0, 0, by simp⟩
  neg_mem' := by
    intro x hx i
    obtain ⟨a, b, h⟩ := hx i
    exact ⟨-a, -b, by rw [Pi.neg_apply, h]; push_cast; ring⟩

lemma mem_Lam {z : Fin 2 → ℂ} : z ∈ Lam ↔ ∀ i, ∃ a b : ℤ, z i = a + b * I := Iff.rfl

lemma Lam_closed : IsClosed (Lam : Set (Fin 2 → ℂ)) := by
  have h : (Lam : Set (Fin 2 → ℂ)) = ⋂ i, ((fun z : Fin 2 → ℂ => (z i).re) ⁻¹' range ((↑) : ℤ → ℝ) ∩
      (fun z : Fin 2 → ℂ => (z i).im) ⁻¹' range ((↑) : ℤ → ℝ)) := by
    ext z
    simp only [SetLike.mem_coe, mem_Lam, mem_iInter, mem_inter_iff, mem_preimage, mem_range]
    refine forall_congr' fun i => ⟨?_, ?_⟩
    · rintro ⟨a, b, h⟩
      exact ⟨⟨a, by simp [h]⟩, ⟨b, by simp [h]⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨a, b, Complex.ext ?_ ?_⟩
      · simp [ha]
      · simp [hb]
  rw [h]
  have hc : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  exact isClosed_iInter fun i => (hc.preimage (by fun_prop)).inter (hc.preimage (by fun_prop))

abbrev Tor : Type := (Fin 2 → ℂ) ⧸ Lam

noncomputable def pr (z : Fin 2 → ℂ) : Tor := QuotientAddGroup.mk z

instance instT2Tor : T2Space Tor := by
  have : IsClosed (Lam : Set (Fin 2 → ℂ)) := Lam_closed
  infer_instance

lemma pr_cont : Continuous pr := QuotientAddGroup.continuous_mk

lemma pr_open : IsOpenMap pr := QuotientAddGroup.isOpenMap_coe

lemma pr_eq {x y : Fin 2 → ℂ} : pr x = pr y ↔ y - x ∈ Lam := by
  unfold pr
  rw [QuotientAddGroup.eq, neg_add_eq_sub]

lemma pr_add {x c : Fin 2 → ℂ} (hc : c ∈ Lam) : pr (x + c) = pr x := by
  rw [eq_comm, pr_eq]
  simpa using hc

lemma pr_surj : Function.Surjective pr := QuotientAddGroup.mk_surjective

lemma exists_box (z : Fin 2 → ℂ) : ∃ c ∈ Lam, ∀ i, 0 ≤ (z i + c i).re ∧ (z i + c i).re ≤ 1 ∧
    0 ≤ (z i + c i).im ∧ (z i + c i).im ≤ 1 := by
  refine ⟨fun i => ((-⌊(z i).re⌋ : ℤ) : ℂ) + ((-⌊(z i).im⌋ : ℤ) : ℂ) * I, ?_, ?_⟩
  · intro i
    exact ⟨_, _, rfl⟩
  · intro i
    have h1 := Int.floor_le (z i).re
    have h2 := (Int.lt_floor_add_one (z i).re).le
    have h3 := Int.floor_le (z i).im
    have h4 := (Int.lt_floor_add_one (z i).im).le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

def Box : Set (Fin 2 → ℂ) := {z | ∀ i, 0 ≤ (z i).re ∧ (z i).re ≤ 1 ∧ 0 ≤ (z i).im ∧ (z i).im ≤ 1}

lemma Box_compact : IsCompact Box := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : Box = ⋂ i, {z : Fin 2 → ℂ | 0 ≤ (z i).re ∧ (z i).re ≤ 1 ∧ 0 ≤ (z i).im ∧ (z i).im ≤ 1} := by
      ext z; simp [Box]
    rw [this]
    refine isClosed_iInter fun i => ?_
    have h1 : IsClosed {z : Fin 2 → ℂ | 0 ≤ (z i).re} := isClosed_le (by fun_prop) (by fun_prop)
    have h2 : IsClosed {z : Fin 2 → ℂ | (z i).re ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
    have h3 : IsClosed {z : Fin 2 → ℂ | 0 ≤ (z i).im} := isClosed_le (by fun_prop) (by fun_prop)
    have h4 : IsClosed {z : Fin 2 → ℂ | (z i).im ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter (h3.inter h4))
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, ?_⟩
    intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hz i
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg h3]
    linarith

instance instCompactTor : CompactSpace Tor := by
  rw [← isCompact_univ_iff]
  have : (univ : Set Tor) = pr '' Box := by
    ext x
    simp only [mem_univ, true_iff]
    obtain ⟨z, rfl⟩ := pr_surj x
    obtain ⟨c, hc, h⟩ := exists_box z
    exact ⟨z + c, h, pr_add hc⟩
  rw [this]
  exact Box_compact.image pr_cont

lemma pr_local : IsLocalHomeomorph pr := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  refine ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num), ?_⟩
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_
    (pr_open.domRestrict Metric.isOpen_ball)
  · exact pr_cont.comp continuous_subtype_val
  · rintro ⟨y, hy⟩ ⟨z, hz⟩ h
    simp only [Set.domRestrict_apply] at h
    rw [pr_eq] at h
    have hd : ‖z - y‖ < 1 := by
      rw [← dist_eq_norm]
      have h1 := dist_triangle_right z y x
      rw [Metric.mem_ball] at hy hz
      linarith
    ext1
    have h0 : z - y = 0 := by
      funext i
      obtain ⟨a, b, hab⟩ := h i
      have hi := (norm_le_pi_norm (z - y) i).trans_lt hd
      rw [hab] at hi ⊢
      have ha := (Complex.abs_re_le_norm _).trans_lt hi
      have hb := (Complex.abs_im_le_norm _).trans_lt hi
      simp at ha hb
      have ha' : a = 0 := by
        rw [← Int.abs_lt_one_iff]; exact_mod_cast ha
      have hb' : b = 0 := by
        rw [← Int.abs_lt_one_iff]; exact_mod_cast hb
      simp [ha', hb']
    exact (sub_eq_zero.mp h0).symm

noncomputable def At : Tor → OpenPartialHomeomorph Tor (Fin 2 → ℂ) :=
  fun x => (Classical.choose (pr_local (Classical.choose (pr_surj x)))).symm

lemma At_symm (x : Tor) (z : Fin 2 → ℂ) : (At x).symm z = pr z := by
  have h := (Classical.choose_spec (pr_local (Classical.choose (pr_surj x)))).2
  unfold At
  rw [OpenPartialHomeomorph.symm_symm]
  exact (congrFun h z).symm

lemma At_mem (x : Tor) : x ∈ (At x).source := by
  have h1 := (Classical.choose_spec (pr_local (Classical.choose (pr_surj x)))).1
  have h2 := (Classical.choose_spec (pr_local (Classical.choose (pr_surj x)))).2
  have h3 := Classical.choose_spec (pr_surj x)
  have h4 := (Classical.choose (pr_local (Classical.choose (pr_surj x)))).map_source h1
  rw [← h2, h3] at h4
  exact h4

lemma pr_At {x y : Tor} (hy : y ∈ (At x).source) : pr (At x y) = y := by
  rw [← At_symm x]
  exact (At x).left_inv hy

lemma At_ev {x : Tor} {z : Fin 2 → ℂ} (h : pr z ∈ (At x).source) :
    ∀ᶠ w in nhds z, At x (pr w) = w + (At x (pr z) - z) := by
  have hc : At x (pr z) - z ∈ Lam := by
    rw [← pr_eq, pr_At h]
  have ht : z + (At x (pr z) - z) ∈ (At x).target := by
    rw [add_sub_cancel]
    exact (At x).map_source h
  have hcont : Continuous fun w : Fin 2 → ℂ => w + (At x (pr z) - z) := by fun_prop
  filter_upwards [hcont.continuousAt.eventually_mem ((At x).open_target.mem_nhds ht)] with w hw
  have := (At x).right_inv hw
  rwa [At_symm, pr_add hc] at this

lemma At_trans_ev {i j : Tor} {x : Tor} (hi : x ∈ (At i).source) (hj : x ∈ (At j).source) :
    (fun z => At j ((At i).symm z)) =ᶠ[nhds (At i x)] fun z => z + (At j x - At i x) := by
  have h : pr (At i x) ∈ (At j).source := by rwa [pr_At hi]
  filter_upwards [At_ev h] with w hw
  rw [At_symm, hw, pr_At hi]

lemma At_atlas : OMA.S_mo_41155.ComplexAtlas At := by
  refine ⟨At_mem, ?_⟩
  intro i j x hi hj
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (At_trans_ev hi hj)
  fun_prop

noncomputable def om : ContinuousAlternatingMap ℝ (Fin 2 → ℂ) ℝ (Fin 2) where
  toFun := fun v => ∑ i, ((v 0 i).re * (v 1 i).im - (v 0 i).im * (v 1 i).re)
  map_update_add' := by
    intro inst m i x y
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i <;> simp [Fin.sum_univ_two, Function.update] <;> ring
  map_update_smul' := by
    intro inst m i c x
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i <;> simp [Fin.sum_univ_two, Function.update] <;> ring
  cont := by
    change Continuous fun v : Fin 2 → Fin 2 → ℂ =>
      ∑ i, ((v 0 i).re * (v 1 i).im - (v 0 i).im * (v 1 i).re)
    fun_prop
  map_eq_zero_of_eq' := by
    intro v i j h hij
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    simp only [h01]
    refine Finset.sum_eq_zero fun i _ => ?_
    ring

lemma om_apply (v : Fin 2 → Fin 2 → ℂ) :
    om v = ∑ i, ((v 0 i).re * (v 1 i).im - (v 0 i).im * (v 1 i).re) := rfl

lemma At_kahler : OMA.S_mo_41155.HasKahlerForm At := by
  refine ⟨fun _ _ => om, fun _ => contDiffOn_const, ?_, ?_⟩
  · intro a b x ha hb
    simp only
    rw [((At_trans_ev ha hb).fderiv_eq (𝕜 := ℝ))]
    ext v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    simp [fderiv_add_const]
  · intro a u _
    refine ⟨?_, ?_, ?_⟩
    · unfold extDeriv
      rw [fderiv_fun_const]
      ext v
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · intro v w
      rw [om_apply, om_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring
    · intro v hv
      rw [om_apply]
      have h : ∀ i, (((![v, I • v] : Fin 2 → Fin 2 → ℂ) 0 i).re * ((![v, I • v] : Fin 2 → Fin 2 → ℂ) 1 i).im -
          ((![v, I • v] : Fin 2 → Fin 2 → ℂ) 0 i).im * ((![v, I • v] : Fin 2 → Fin 2 → ℂ) 1 i).re) = Complex.normSq (v i) := by
        intro i
        simp [Complex.normSq_apply]
      simp only [h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
        ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

noncomputable def gg (z z' : Fin 2 → ℂ) : ℂ :=
  Complex.exp (∑ k, (-2 * Real.pi * I * ((z' k - z k).im : ℂ) * z k +
    Real.pi * ((z' k - z k).im : ℂ) ^ 2))

lemma gg_self (z : Fin 2 → ℂ) : gg z z = 1 := by simp [gg]

lemma gg_cocycle {z1 z2 z3 : Fin 2 → ℂ} (h12 : z2 - z1 ∈ Lam) (h23 : z3 - z2 ∈ Lam) :
    gg z2 z3 * gg z1 z2 = gg z1 z3 := by
  unfold gg
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  choose m n h using h12
  choose m' n' h' using h23
  refine ⟨-∑ k, n' k * m k, ?_⟩
  have e2 : ∀ k, z2 k = z1 k + (m k + n k * I) := by
    intro k
    rw [← h k, Pi.sub_apply]; ring
  have e3 : ∀ k, z3 k = z1 k + (m k + n k * I) + (m' k + n' k * I) := by
    intro k
    rw [← h' k, ← h k, Pi.sub_apply, Pi.sub_apply]; ring
  have i1 : ∀ k, (z2 k - z1 k).im = n k := by
    intro k; rw [e2]; simp
  have i2 : ∀ k, (z3 k - z2 k).im = n' k := by
    intro k; rw [e3, e2]; simp
  have i3 : ∀ k, (z3 k - z1 k).im = n k + n' k := by
    intro k; rw [e3]; simp; ring
  simp only [i1, i2, i3]
  simp only [e2, Fin.sum_univ_two]
  push_cast
  linear_combination (-2 * Real.pi * (n' 0 * n 0 + n' 1 * n 1) : ℂ) * I_sq

noncomputable def GG : OMA.S_mo_41155.Frames 2 Tor :=
  fun i j x => !![gg (At i x) (At j x), 0; 0, 1]

lemma At_sub_mem {i j x : Tor} (hi : x ∈ (At i).source) (hj : x ∈ (At j).source) :
    At j x - At i x ∈ Lam := by
  rw [← pr_eq, pr_At hi, pr_At hj]

lemma bundle : OMA.S_mo_41155.BundleData At GG := by
  refine ⟨?_, ?_, ?_⟩
  · intro i x _
    simp only [GG, gg_self]
    exact Matrix.one_fin_two.symm
  · intro i j k x hi hj hk
    simp only [GG, Matrix.mul_fin_two]
    simp [gg_cocycle (At_sub_mem hi hj) (At_sub_mem hj hk)]
  · intro i j x hi hj s t
    have hev : (fun z => GG i j ((At i).symm z) s t) =ᶠ[nhds (At i x)]
        fun z => (!![gg z (z + (At j x - At i x)), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) s t := by
      filter_upwards [At_trans_ev hi hj, At_trans_ev hi hi] with z h1 h2
      simp only [GG]
      rw [h1, h2, sub_self, add_zero]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    fin_cases s <;> fin_cases t <;> simp [gg]
    fun_prop

noncomputable def phi (z : Fin 2 → ℂ) : ℝ :=
  Real.exp (-(2 * Real.pi * ∑ k, (z k).im ^ 2))

lemma phi_pos (z : Fin 2 → ℂ) : 0 < phi z := Real.exp_pos _

lemma phi_gg (z z' : Fin 2 → ℂ) :
    (starRingEnd ℂ) (gg z z') * phi z' * gg z z' = phi z := by
  unfold gg phi
  rw [← Complex.exp_conj, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp [Fin.sum_univ_two, pow_two]
    ring
  · simp [Fin.sum_univ_two, pow_two]
    ring

noncomputable def hh : OMA.S_mo_41155.HermitianData 2 2 Tor :=
  fun _ z => !![(phi z : ℂ), 0; 0, 1]

lemma im_smooth (k : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℂ => (z k).im) :=
  Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ k)

lemma phi_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z => (phi z : ℂ)) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) phi := by
    unfold phi
    refine Real.contDiff_exp.comp (ContDiff.neg (contDiff_const.mul ?_))
    exact ContDiff.sum fun k _ => (im_smooth k).pow 2
  exact Complex.ofRealCLM.contDiff.comp h

lemma metric : OMA.S_mo_41155.BundleMetric At GG hh := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a b
    apply ContDiff.contDiffOn
    fin_cases a <;> fin_cases b <;> simp only [hh]
    · exact phi_smooth
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  · intro i z _
    have h : hh i z = Matrix.diagonal ![(phi z : ℂ), 1] := by
      simp only [hh]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [h]
    apply Matrix.PosDef.diagonal
    intro a
    fin_cases a
    · simpa using phi_pos z
    · simp
  · intro i j x _ _
    simp only [hh, GG]
    rw [← phi_gg (At i x) (At j x)]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

open OMA.S_mo_41155 in
lemma minor_univ (a : MinorIndex 2 2) : a.val = Finset.univ :=
  Finset.eq_univ_of_card _ (by simpa using a.property)

open OMA.S_mo_41155 in
instance instSubMinor : Subsingleton (MinorIndex 2 2) :=
  ⟨fun a b => Subtype.ext ((minor_univ a).trans (minor_univ b).symm)⟩

open OMA.S_mo_41155 in
lemma minor_emb (a : MinorIndex 2 2) (i : Fin 2) : a.val.orderEmbOfFin a.property i = i := by
  have h := Finset.orderEmbOfFin_unique a.property (f := id)
    (fun x => by rw [minor_univ a]; exact Finset.mem_univ _) strictMono_id
  exact (congrFun h i).symm

open OMA.S_mo_41155 in
lemma gram_eq (p : Tor) (y : Fin 2 → ℂ) (a b : MinorIndex 2 2) :
    exteriorGram 2 (hh p y) a b = (phi y : ℂ) := by
  unfold exteriorGram
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, minor_emb]
  simp [hh]

lemma phi_hasFDeriv (z : Fin 2 → ℂ) : ∃ L : (Fin 2 → ℂ) →L[ℝ] ℂ,
    HasFDerivAt (fun y => (phi y : ℂ)) L z ∧
    ∀ v, L v = ((-(4 * Real.pi * ∑ k, (z k).im * (v k).im) * phi z : ℝ) : ℂ) := by
  have h1 : ∀ k, HasFDerivAt (fun y : Fin 2 → ℂ => (y k).im)
      (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k)) z := by
    intro k
    exact (Complex.imCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k)).hasFDerivAt
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => (h1 k).pow 2)
  have h3 := ((h2.const_mul (2 * Real.pi)).neg).exp
  have h4 := Complex.ofRealCLM.hasFDerivAt.comp z h3
  refine ⟨_, h4, ?_⟩
  intro v
  simp [phi, Fin.sum_univ_two]
  ring

lemma phi_fderiv (z v : Fin 2 → ℂ) : fderiv ℝ (fun y => (phi y : ℂ)) z v =
    ((-(4 * Real.pi * ∑ k, (z k).im * (v k).im) * phi z : ℝ) : ℂ) := by
  obtain ⟨L, hL, hv⟩ := phi_hasFDeriv z
  rw [hL.fderiv, hv]

lemma sum_single_one (z : Fin 2 → ℂ) (j : Fin 2) :
    ∑ k, (z k).im * ((Pi.single j (1 : ℂ) : Fin 2 → ℂ) k).im = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma sum_single_I (z : Fin 2 → ℂ) (j : Fin 2) :
    ∑ k, (z k).im * ((Pi.single j I : Fin 2 → ℂ) k).im = (z j).im := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [Pi.single_eq_of_ne h]
  · simp

lemma dZ_phi (z : Fin 2 → ℂ) (i : Fin 2) :
    OMA.S_mo_41155.partialZ (fun y => (phi y : ℂ)) z i = 2 * Real.pi * I * (z i).im * phi z := by
  unfold OMA.S_mo_41155.partialZ
  simp only [phi_fderiv, sum_single_one, sum_single_I]
  push_cast
  ring

lemma dBar_phi (z : Fin 2 → ℂ) (i : Fin 2) :
    OMA.S_mo_41155.partialBar (fun y => (phi y : ℂ)) z i =
      -(2 * Real.pi * I * (z i).im * phi z) := by
  unfold OMA.S_mo_41155.partialBar
  simp only [phi_fderiv, sum_single_one, sum_single_I]
  push_cast
  ring

lemma dBar_dZ_phi (z : Fin 2 → ℂ) (i j : Fin 2) :
    OMA.S_mo_41155.partialBar
      (fun w => OMA.S_mo_41155.partialZ (fun y => (phi y : ℂ)) w i) z j =
      -(Real.pi * ((if i = j then 1 else 0) - 4 * Real.pi * (z i).im * (z j).im) * phi z) := by
  simp only [dZ_phi]
  obtain ⟨L, hL, hv⟩ := phi_hasFDeriv z
  have h1 : HasFDerivAt (fun w : Fin 2 → ℂ => (((w i).im : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (Complex.imCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i))) z :=
    (Complex.ofRealCLM.comp (Complex.imCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i))).hasFDerivAt
  have h2 := (h1.const_mul (2 * Real.pi * I)).mul hL
  unfold OMA.S_mo_41155.partialBar
  have h3 : fderiv ℝ (fun w : Fin 2 → ℂ => 2 * (Real.pi : ℂ) * I * ((w i).im : ℂ) * (phi w : ℂ)) z = _ :=
    h2.fderiv
  rw [h3]
  have hs : ((Pi.single j I : Fin 2 → ℂ) i).im = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hs' : ((Pi.single j (1 : ℂ) : Fin 2 → ℂ) i).im = 0 := by
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  simp only [add_apply, smul_apply, hv, sum_single_one,
    sum_single_I, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.imCLM_apply, Complex.ofRealCLM_apply, hs, hs', smul_eq_mul]
  split_ifs
  · push_cast
    linear_combination (Real.pi * phi z - 4 * Real.pi ^ 2 * (z i).im * (z j).im * phi z : ℂ) * I_sq
  · push_cast
    linear_combination (- 4 * Real.pi ^ 2 * (z i).im * (z j).im * phi z : ℂ) * I_sq

open OMA.S_mo_41155 in
lemma curv_eq (p : Tor) (z : Fin 2 → ℂ) (i j : Fin 2) (a b : MinorIndex 2 2) :
    loweredCurvature (fun y => exteriorGram 2 (hh p y)) z i j a b =
      (Real.pi * (if i = j then 1 else 0) * phi z : ℂ) := by
  have hp : (phi z : ℂ) ≠ 0 := by exact_mod_cast (phi_pos z).ne'
  change (∑ c, (∑ d, partialBar (fun y => exteriorGram 2 (hh p y) a d) z j *
      (exteriorGram 2 (hh p z))⁻¹ d c) * partialZ (fun y => exteriorGram 2 (hh p y) c b) z i) -
      partialBar (fun w => partialZ (fun y => exteriorGram 2 (hh p y) a b) w i) z j = _
  rw [Fintype.sum_subsingleton _ a, Fintype.sum_subsingleton _ a, Matrix.inv_subsingleton,
    Matrix.diagonal_apply_eq]
  simp only [gram_eq, Ring.inverse_eq_inv']
  rw [dBar_dZ_phi, dZ_phi, dBar_phi]
  field_simp
  linear_combination (- 4 * Real.pi * (z i).im * (z j).im : ℂ) * I_sq

open OMA.S_mo_41155 in
lemma nakano : ExteriorNakanoPositive 2 At hh := by
  intro p z _ u hu
  simp only [curv_eq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hi
  have key : (∑ i, ∑ j, ∑ a : MinorIndex 2 2, ∑ b : MinorIndex 2 2,
      star (u j a) * (Real.pi * (if i = j then 1 else 0) * phi z : ℂ) * u i b) =
      ((∑ i, Real.pi * phi z * Complex.normSq (u i a) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Fintype.sum_subsingleton _ a, Fintype.sum_subsingleton _ a]
      rw [Complex.normSq_eq_conj_mul_self]
      simp only [if_true, Complex.star_def]
      ring
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [key, Complex.ofReal_re]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · exact mul_nonneg (mul_nonneg Real.pi_pos.le (phi_pos z).le) (Complex.normSq_nonneg _)
  · exact mul_pos (mul_pos Real.pi_pos (phi_pos z)) (Complex.normSq_pos.mpr ha)

lemma det_one (z : Fin 2 → ℂ) :
    LinearMap.det (fderiv ℂ (fun w => At (pr z) (pr w)) z).toLinearMap = 1 := by
  have h : (fun w => At (pr z) (pr w)) =ᶠ[nhds z] fun w => w + (At (pr z) (pr z) - z) :=
    At_ev (At_mem (pr z))
  rw [h.fderiv_eq, fderiv_add_const, fderiv_fun_id]
  exact LinearMap.det_id

open OMA.S_mo_41155 in
lemma hol_fun {m q : ℕ} (c : Cochain 2 m q Tor) (I' : Fin (q + 1) → Fin m) (i : Tor)
    (z : Fin 2 → ℂ) :
    (let y := (At i).symm z
     let T := fun w => At y ((At i).symm w)
     LinearMap.det (fderiv ℂ T z).toLinearMap • (GG y i y).mulVec (c I' y)) =
      ![gg (At (pr z) (pr z)) (At i (pr z)) * c I' (pr z) 0, c I' (pr z) 1] := by
  simp only [At_symm, det_one, one_smul, GG]
  ext s
  fin_cases s <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

open OMA.S_mo_41155 in
lemma hol_of {m q : ℕ} (U : Fin m → Set Tor) (c : Cochain 2 m q Tor)
    (h0 : ∀ I' x, c I' x 0 = 0)
    (h1 : ∀ I' z, (∀ j, pr z ∈ U (I' j)) → DifferentiableAt ℂ (fun z => c I' (pr z) 1) z) :
    HolomorphicTop At GG U c := by
  intro I' i x hx hU
  simp only [hol_fun, h0, mul_zero]
  rw [differentiableAt_pi]
  intro s
  fin_cases s
  · simp
  · simpa using h1 I' (At i x) (by rw [pr_At hx]; exact hU)

open OMA.S_mo_41155 in
lemma hol_to {m q : ℕ} (U : Fin m → Set Tor) (c : Cochain 2 m q Tor)
    (h : HolomorphicTop At GG U c) (I' : Fin (q + 1) → Fin m) (z : Fin 2 → ℂ)
    (hz : ∀ j, pr z ∈ U (I' j)) : DifferentiableAt ℂ (fun z => c I' (pr z) 1) z := by
  have h1 := h I' (pr z) (pr z) (At_mem _) hz
  simp only [hol_fun] at h1
  rw [differentiableAt_pi] at h1
  have h2 : DifferentiableAt ℂ (fun z => c I' (pr z) 1) (At (pr z) (pr z)) := by
    simpa using h1 1
  have hc : At (pr z) (pr z) - z ∈ Lam := by
    rw [← pr_eq, pr_At (At_mem _)]
  have h3 : (fun w => c I' (pr w) 1) =
      (fun w => c I' (pr w) 1) ∘ fun w => w + (At (pr z) (pr z) - z) := by
    funext w
    simp only [Function.comp_apply]
    rw [pr_add hc]
  rw [h3]
  refine DifferentiableAt.comp z ?_ (by fun_prop)
  rwa [add_sub_cancel]

open OMA.S_mo_41155 in
noncomputable def cc {m : ℕ} (p : Fin m → Tor) : Cochain 2 m 2 Tor := fun J x =>
  ![0, ((At (p (J 1)) x 0 - At (p (J 0)) x 0).im : ℂ) *
    ((At (p (J 2)) x 1 - At (p (J 1)) x 1).im : ℂ)]

open OMA.S_mo_41155 in
lemma cc_hol {m : ℕ} (p : Fin m → Tor) :
    HolomorphicTop At GG (fun i => (At (p i)).source) (cc p) := by
  refine hol_of _ _ (fun _ _ => by simp [cc]) ?_
  intro J z hz
  have hev : (fun w => cc p J (pr w) 1) =ᶠ[nhds z] fun _ => cc p J (pr z) 1 := by
    filter_upwards [At_ev (hz 0), At_ev (hz 1), At_ev (hz 2)] with w h0 h1 h2
    simp only [cc, h0, h1, h2]
    simp
  exact (differentiableAt_const _).congr_of_eventuallyEq hev

lemma succ4 :
    (0 : Fin 4).succAbove (0 : Fin 3) = 1 ∧
    (0 : Fin 4).succAbove (1 : Fin 3) = 2 ∧
    (0 : Fin 4).succAbove (2 : Fin 3) = 3 ∧
    (1 : Fin 4).succAbove (0 : Fin 3) = 0 ∧
    (1 : Fin 4).succAbove (1 : Fin 3) = 2 ∧
    (1 : Fin 4).succAbove (2 : Fin 3) = 3 ∧
    (2 : Fin 4).succAbove (0 : Fin 3) = 0 ∧
    (2 : Fin 4).succAbove (1 : Fin 3) = 1 ∧
    (2 : Fin 4).succAbove (2 : Fin 3) = 3 ∧
    (3 : Fin 4).succAbove (0 : Fin 3) = 0 ∧
    (3 : Fin 4).succAbove (1 : Fin 3) = 1 ∧
    (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by
  decide

lemma succ3 :
    (0 : Fin 3).succAbove (0 : Fin 2) = 1 ∧
    (0 : Fin 3).succAbove (1 : Fin 2) = 2 ∧
    (1 : Fin 3).succAbove (0 : Fin 2) = 0 ∧
    (1 : Fin 3).succAbove (1 : Fin 2) = 2 ∧
    (2 : Fin 3).succAbove (0 : Fin 2) = 0 ∧
    (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by
  decide

open OMA.S_mo_41155 in
lemma cc_cocycle {m : ℕ} (p : Fin m → Tor) (J : Fin 4 → Fin m) (x : Tor) :
    coboundary (cc p) J x = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := succ4
  ext s
  fin_cases s
  · simp [coboundary, cc]
  · simp only [coboundary, Finset.sum_apply, Pi.smul_apply]
    refine (Fin.sum_univ_four _).trans ?_
    simp only [cc, Function.comp_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    simp
    ring

lemma pr_shift (z w : ℂ) (a b c d : ℤ) :
    pr ![z + (a + b * I), w + (c + d * I)] = pr ![z, w] := by
  rw [eq_comm, pr_eq]
  intro i
  fin_cases i
  · exact ⟨a, b, by simp⟩
  · exact ⟨c, d, by simp⟩

lemma pr_s1 (z w : ℂ) : pr ![z + 1, w] = pr ![z, w] := by
  simpa using pr_shift z w 1 0 0 0

lemma pr_s2 (z w : ℂ) : pr ![z + I, w] = pr ![z, w] := by
  simpa using pr_shift z w 0 1 0 0

lemma pr_s3 (z w : ℂ) : pr ![z, w + 1] = pr ![z, w] := by
  simpa using pr_shift z w 0 0 1 0

lemma pr_s4 (z w : ℂ) : pr ![z, w + I] = pr ![z, w] := by
  simpa using pr_shift z w 0 0 0 1

lemma exists_cover : ∃ (m : ℕ) (p : Fin m → Tor), ∀ x, ∃ i, x ∈ (At (p i)).source := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Tor => (At x).source)
    (fun x => (At x).open_source) (fun x _ => mem_iUnion.mpr ⟨x, At_mem x⟩)
  refine ⟨t.card, fun i => (t.equivFin.symm i : Tor), fun x => ?_⟩
  have h := ht (mem_univ x)
  simp only [mem_iUnion] at h
  obtain ⟨y, hy, hx⟩ := h
  exact ⟨t.equivFin ⟨y, hy⟩, by simpa using hx⟩

lemma P_mod {N : ℕ} (hN : 0 < N) (k l : ℤ) :
    P (1 / N) k l =
      P (1 / N) (k % N) (l % N) + (((k / N : ℤ) : ℂ) + ((l / N : ℤ) : ℂ) * I) := by
  have h : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : (k : ℂ) = ((k % N : ℤ) : ℂ) + N * ((k / N : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv k N).symm
  have h2 : (l : ℂ) = ((l % N : ℤ) : ℂ) + N * ((l / N : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv l N).symm
  unfold P
  rw [h1, h2]
  push_cast
  field_simp
  ring

lemma P_box {N : ℕ} (hN : 0 < N) {k l : ℤ} (hk : 0 ≤ k) (hk' : k < N) (hl : 0 ≤ l) (hl' : l < N) :
    0 ≤ (P (1 / N) k l).re ∧ (P (1 / N) k l).re ≤ 1 ∧
      0 ≤ (P (1 / N) k l).im ∧ (P (1 / N) k l).im ≤ 1 := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : P (1 / N) k l = ((k / N : ℝ) : ℂ) + ((l / N : ℝ) : ℂ) * I := by
    unfold P; push_cast; ring
  have e1 : (P (1 / N) k l).re = k / N := by rw [hr]; simp
  have e2 : (P (1 / N) k l).im = l / N := by rw [hr]; simp
  have a1 : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have a2 : (k : ℝ) ≤ N := by exact_mod_cast hk'.le
  have a3 : (0 : ℝ) ≤ l := by exact_mod_cast hl
  have a4 : (l : ℝ) ≤ N := by exact_mod_cast hl'.le
  rw [e1, e2]
  exact ⟨div_nonneg a1 h.le, (div_le_one h).mpr a2, div_nonneg a3 h.le, (div_le_one h).mpr a4⟩

lemma Sq_norm {e : ℝ} {z : ℂ} (hz : z ∈ Sq e) : ‖z‖ ≤ 2 * e := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg h1, abs_of_nonneg h3]
  linarith

lemma grid {l : ℕ} (V : Fin l → Set Tor) (hV : ∀ i, IsOpen (V i)) (hc : ∀ x, ∃ i, x ∈ V i) :
    ∃ N : ℕ, 0 < N ∧ ∃ σ : ℤ → ℤ → ℤ → ℤ → Fin l,
      (∀ k l a b, σ (k + N) l a b = σ k l a b) ∧ (∀ k l a b, σ k (l + N) a b = σ k l a b) ∧
      (∀ k l a b, σ k l (a + N) b = σ k l a b) ∧ (∀ k l a b, σ k l a (b + N) = σ k l a b) ∧
      ∀ k l a b z w, z - P (1 / N) k l ∈ Sq (1 / N) → w - P (1 / N) a b ∈ Sq (1 / N) →
        pr ![z, w] ∈ V (σ k l a b) := by
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric (c := fun i => pr ⁻¹' V i) Box_compact
    (fun i => (hV i).preimage pr_cont) (by
      intro z _
      obtain ⟨i, hi⟩ := hc (pr z)
      exact mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 2 / δ).trans hN
  have hN1 : 0 < N := by exact_mod_cast hN0
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN1.ne'
  have hNp : (0 : ℤ) < N := by exact_mod_cast hN1
  have hsmall : 2 * (1 / N : ℝ) < δ := by
    rw [div_lt_iff₀ hδ] at hN
    rw [mul_one_div, div_lt_iff₀ hN0]
    linarith
  have key : ∀ k l a b : ℤ, ∃ i, 0 ≤ k → k < N → 0 ≤ l → l < N → 0 ≤ a → a < N → 0 ≤ b → b < N →
      ∀ z w, z - P (1 / N) k l ∈ Sq (1 / N) → w - P (1 / N) a b ∈ Sq (1 / N) →
        pr ![z, w] ∈ V i := by
    intro k l a b
    by_cases h : (0 ≤ k ∧ k < N ∧ 0 ≤ l ∧ l < N) ∧ (0 ≤ a ∧ a < N ∧ 0 ≤ b ∧ b < N)
    · obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩ := h
      have hbox : (![P (1 / N) k l, P (1 / N) a b] : Fin 2 → ℂ) ∈ Box := by
        intro s
        fin_cases s
        · exact P_box hN1 h1 h2 h3 h4
        · exact P_box hN1 h5 h6 h7 h8
      obtain ⟨i, hi⟩ := H _ hbox
      refine ⟨i, fun _ _ _ _ _ _ _ _ z w hz hw => ?_⟩
      apply hi
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
      intro s
      fin_cases s
      · exact (Sq_norm hz).trans_lt hsmall
      · exact (Sq_norm hw).trans_lt hsmall
    · obtain ⟨i, _⟩ := hc (pr 0)
      refine ⟨i, fun h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
      exact absurd ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩ h
  choose σ hσ using key
  refine ⟨N, hN1, fun k l a b => σ (k % N) (l % N) (a % N) (b % N), ?_, ?_, ?_, ?_, ?_⟩
  · intro k l a b
    simp only [Int.add_emod_right]
  · intro k l a b
    simp only [Int.add_emod_right]
  · intro k l a b
    simp only [Int.add_emod_right]
  · intro k l a b
    simp only [Int.add_emod_right]
  · intro k l a b z w hz hw
    have h1 := hσ (k % N) (l % N) (a % N) (b % N) (Int.emod_nonneg _ hNz) (Int.emod_lt_of_pos _ hNp)
      (Int.emod_nonneg _ hNz) (Int.emod_lt_of_pos _ hNp) (Int.emod_nonneg _ hNz)
      (Int.emod_lt_of_pos _ hNp) (Int.emod_nonneg _ hNz) (Int.emod_lt_of_pos _ hNp)
      (z - (((k / N : ℤ) : ℂ) + ((l / N : ℤ) : ℂ) * I))
      (w - (((a / N : ℤ) : ℂ) + ((b / N : ℤ) : ℂ) * I))
      (by rw [P_mod hN1 k l] at hz; convert hz using 1; ring)
      (by rw [P_mod hN1 a b] at hw; convert hw using 1; ring)
    rw [← pr_shift _ _ (k / N) (l / N) (a / N) (b / N), sub_add_cancel, sub_add_cancel] at h1
    exact h1

lemma lift_const {x : Tor} {S : Set (Fin 2 → ℂ)} (hS : IsPreconnected S)
    (h : ∀ z ∈ S, pr z ∈ (At x).source) (s : Fin 2) :
    ∃ m : ℂ, ∀ z ∈ S, (((At x (pr z)) s).im : ℂ) = ((z s).im : ℂ) + m := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz => absurd hz (notMem_empty z)⟩
  · refine ⟨(((At x (pr z₀)) s).im : ℂ) - ((z₀ s).im : ℂ), fun z hz => ?_⟩
    have key := hS.induction₂
      (fun u v => ((At x (pr u)) s).im - (u s).im = ((At x (pr v)) s).im - (v s).im)
      (by
        intro u hu
        filter_upwards [mem_nhdsWithin_of_mem_nhds (At_ev (h u hu))] with w hw
        rw [hw]
        simp)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) hz hz₀
    have key' : ((((At x (pr z)) s).im - (z s).im : ℝ) : ℂ) =
        ((((At x (pr z₀)) s).im - (z₀ s).im : ℝ) : ℂ) := congrArg _ key
    push_cast at key'
    linear_combination key'

lemma Sq_convex (e : ℝ) (p : ℂ) : Convex ℝ {z : ℂ | z - p ∈ Sq e} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨h1', h2', h3', h4'⟩ := hy
  simp only [sub_re, sub_im] at h1 h2 h3 h4 h1' h2' h3' h4'
  obtain rfl : b = 1 - a := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> nlinarith

lemma cube_pre (e : ℝ) (p q : ℂ) :
    IsPreconnected {v : Fin 2 → ℂ | v 0 - p ∈ Sq e ∧ v 1 - q ∈ Sq e} := by
  have h1 := (Sq_convex e p).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0)
  have h2 := (Sq_convex e q).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1)
  exact (h1.inter h2).isPreconnected

open OMA.S_mo_41155 in
lemma cob_eq {m : ℕ} (b : Cochain 2 m 1 Tor) (i j k : Fin m) (x : Tor) :
    coboundary b ![i, j, k] x 1 = b ![j, k] x 1 - b ![i, k] x 1 + b ![i, j] x 1 := by
  obtain ⟨-, -, a3, a4, a5, a6⟩ := succ3
  have e0 : (![i, j, k] : Fin 3 → Fin m) ∘ (0 : Fin 3).succAbove = ![j, k] := by
    funext t; fin_cases t <;> simp
  have e1 : (![i, j, k] : Fin 3 → Fin m) ∘ (1 : Fin 3).succAbove = ![i, k] := by
    funext t; fin_cases t <;> simp [a3, a4]
  have e2 : (![i, j, k] : Fin 3 → Fin m) ∘ (2 : Fin 3).succAbove = ![i, j] := by
    funext t; fin_cases t <;> simp [a5, a6]
  simp only [coboundary, Finset.sum_apply, Pi.smul_apply]
  refine (Fin.sum_univ_three _).trans ?_
  rw [e0, e1, e2]
  simp
  ring

open OMA.S_mo_41155 in
lemma no_primitive {m l : ℕ} (p : Fin m → Tor) (V : Fin l → Set Tor) (a : Fin l → Fin m)
    (hV : Cover V) (hsub : ∀ i, V i ⊆ (At (p (a i))).source)
    (b : Cochain 2 l 1 Tor) (hb : HolomorphicTop At GG V b)
    (hbc : ∀ I x, (∀ j, x ∈ V (I j)) → cc p (a ∘ I) x = coboundary b I x) : False := by
  obtain ⟨N, hN, σ, s1, s2, s3, s4, hσ⟩ := grid V hV.1 hV.2
  have lift : ∀ (s : Fin 2) (k l' a' b' : ℤ), ∃ m : ℂ, ∀ z w,
      z - P (1 / N) k l' ∈ Sq (1 / N) → w - P (1 / N) a' b' ∈ Sq (1 / N) →
      (((At (p (a (σ k l' a' b'))) (pr ![z, w])) s).im : ℂ) = (((![z, w] : Fin 2 → ℂ) s).im : ℂ) + m := by
    intro s k l' a' b'
    obtain ⟨m, hm⟩ := lift_const (x := p (a (σ k l' a' b')))
      (cube_pre (1 / N) (P (1 / N) k l') (P (1 / N) a' b')) (by
        intro v hv
        apply hsub
        have h1 := hσ k l' a' b' (v 0) (v 1) hv.1 hv.2
        have h2 : (![v 0, v 1] : Fin 2 → ℂ) = v := by
          funext t; fin_cases t <;> rfl
        rwa [h2] at h1) s
    exact ⟨m, fun z w hz hw => hm ![z, w] ⟨hz, hw⟩⟩
  refine core N hN (1 / N) rfl σ s1 s2 s3 s4 (fun i => {q | pr ![q.1, q.2] ∈ V i}) hσ
    (fun i j z w => b ![i, j] (pr ![z, w]) 1)
    (fun i z w => (((At (p (a i)) (pr ![z, w])) 0).im : ℂ))
    (fun i z w => (((At (p (a i)) (pr ![z, w])) 1).im : ℂ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (lift 0) (lift 1) ?_
  · intro i j z w; simp only [pr_s1]
  · intro i j z w; simp only [pr_s2]
  · intro i j z w; simp only [pr_s3]
  · intro i j z w; simp only [pr_s4]
  · intro i z w; simp only [pr_s1]
  · intro i z w; simp only [pr_s2]
  · intro i z w; simp only [pr_s3]
  · intro i z w; simp only [pr_s4]
  · intro i z w; simp only [pr_s1]
  · intro i z w; simp only [pr_s2]
  · intro i z w; simp only [pr_s3]
  · intro i z w; simp only [pr_s4]
  · intro i j z w hi hj
    have h0 := hol_to V b hb ![i, j] ![z, w] (by
      intro t
      fin_cases t
      · exact hi
      · exact hj)
    exact DifferentiableAt.comp (g := fun v : Fin 2 → ℂ => b ![i, j] (pr v) 1) (z, w)
      (f := fun q : ℂ × ℂ => (![q.1, q.2] : Fin 2 → ℂ)) h0 (by
        rw [differentiableAt_pi]
        intro t
        fin_cases t
        · exact differentiableAt_fst
        · exact differentiableAt_snd)
  · intro i j k z w hi hj hk
    have h1 := congrFun (hbc ![i, j, k] (pr ![z, w]) (by
      intro t
      fin_cases t
      · exact hi
      · exact hj
      · exact hk)) 1
    rw [cob_eq] at h1
    rw [← h1]
    simp [cc]

end OMA41155

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41155.main) := by
  intro H
  obtain ⟨m, p, hp⟩ := OMA41155.exists_cover
  obtain ⟨l, V, a, hV, hsub, b, hb, hbc⟩ := H 2 2 2 OMA41155.Tor OMA41155.At OMA41155.GG OMA41155.hh
    (by norm_num) le_rfl OMA41155.At_atlas OMA41155.At_kahler OMA41155.bundle OMA41155.metric
    OMA41155.nakano 1 (by norm_num) m (fun i => (OMA41155.At (p i)).source)
    ⟨fun i => (OMA41155.At (p i)).open_source, hp⟩ (OMA41155.cc p) (OMA41155.cc_hol p)
    (fun I x _ => OMA41155.cc_cocycle p I x)
  exact OMA41155.no_primitive p V a hV hsub b hb hbc
