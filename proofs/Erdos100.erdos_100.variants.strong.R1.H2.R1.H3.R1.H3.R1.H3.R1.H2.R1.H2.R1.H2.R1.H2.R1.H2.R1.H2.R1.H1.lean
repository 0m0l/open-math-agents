import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- gap_le, gap_le_of_mem: copied from the proved slab case of the parent tree

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

lemma gap_le {S : Finset ℝ} (hne : S.Nonempty) {c : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|) :
    ((S.card : ℝ) - 1) * c ≤ S.max' hne - S.min' hne := by
  induction hn : S.card generalizing S with
  | zero => exact absurd hn (Finset.card_ne_zero.mpr hne)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul]
      linarith [Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)]
    | succ k' =>
      set m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      set T := S.erase m
      have hTcard : T.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hmS, hn]
        omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → c ≤ |s - t| :=
        fun s hs t ht hst => hsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
      have hih := ih hTne hTsep hTcard
      set m' := T.min' hTne
      have hm'T : m' ∈ T := Finset.min'_mem T hTne
      have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'T
      have hm'ne : m' ≠ m := Finset.ne_of_mem_erase hm'T
      have hm_le : m ≤ m' := Finset.min'_le S m' hm'S
      have hgap : c ≤ m' - m := by
        have h := hsep m' hm'S m hmS hm'ne
        rwa [abs_of_nonneg (by linarith)] at h
      have hmax : T.max' hTne ≤ S.max' hne :=
        Finset.le_max' S (T.max' hTne) (Finset.mem_of_mem_erase (Finset.max'_mem T hTne))
      push_cast at hih ⊢
      linarith

lemma gap_le_of_mem {S : Finset ℝ} (hne : S.Nonempty) {c lo hi : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|)
    (hlo : ∀ s ∈ S, lo ≤ s) (hhi : ∀ s ∈ S, s ≤ hi) :
    ((S.card : ℝ) - 1) * c ≤ hi - lo := by
  have h := gap_le hne hsep
  linarith [hlo _ (Finset.min'_mem S hne), hhi _ (Finset.max'_mem S hne)]

/-- Counting: an injective image with gap 1 in [lo, hi] has at most hi - lo + 1 points. -/
lemma count_le {S : Finset ℝ} {f : ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hinj : ∀ s ∈ S, ∀ t ∈ S, f s = f t → s = t)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, f s ≠ f t → 1 ≤ |f s - f t|)
    (hlo : ∀ s ∈ S, lo ≤ f s) (hhi : ∀ s ∈ S, f s ≤ hi) :
    (S.card : ℝ) ≤ hi - lo + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  have hc : (S.image f).card = S.card :=
    Finset.card_image_of_injOn (fun s hs t ht h => hinj s hs t ht h)
  have h := gap_le_of_mem (S := S.image f) (hne.image f) (c := 1) (lo := lo) (hi := hi)
    (by
      intro x hx y hy hxy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact hsep s hs t ht hxy)
    (by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact hlo s hs)
    (by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact hhi s hs)
  rw [hc] at h
  linarith

/-- One viewer at angle w, antipodes z within d on one side: at most r d^2 / 4 + 1 points. -/
lemma side_count {S : Finset ℝ} {r w d : ℝ} (hr : 0 < r) (hd0 : 0 ≤ d) (hd : d ≤ Real.pi)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, 2 * r * Real.cos ((w - s) / 2) ≠ 2 * r * Real.cos ((w - t) / 2) →
      1 ≤ |2 * r * Real.cos ((w - s) / 2) - 2 * r * Real.cos ((w - t) / 2)|)
    (hS : (∀ s ∈ S, w ≤ s ∧ s ≤ w + d) ∨ (∀ s ∈ S, w - d ≤ s ∧ s ≤ w)) :
    (S.card : ℝ) ≤ r * d ^ 2 / 4 + 1 := by
  have key : ∀ s ∈ S, |w - s| ≤ d := by
    intro s hs
    rcases hS with h | h <;> · rw [abs_le]; constructor <;> linarith [(h s hs).1, (h s hs).2]
  have hcosl : ∀ s ∈ S, 1 - (d / 2) ^ 2 / 2 ≤ Real.cos ((w - s) / 2) := by
    intro s hs
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (w - s) / 2)
    have h2 : ((w - s) / 2) ^ 2 ≤ (d / 2) ^ 2 := by
      have := sq_le_sq' (by linarith [(abs_le.mp (key s hs)).1]) (abs_le.mp (key s hs)).2
      nlinarith
    linarith
  have h := count_le (S := S) (f := fun s => 2 * r * Real.cos ((w - s) / 2))
    (lo := 2 * r * (1 - (d / 2) ^ 2 / 2)) (hi := 2 * r) (by nlinarith [mul_nonneg hr.le (sq_nonneg d)])
    (by
      intro s hs t ht h
      have h' : Real.cos ((w - s) / 2) = Real.cos ((w - t) / 2) :=
        mul_left_cancel₀ (by positivity : (2 * r) ≠ 0) h
      rcases hS with hS | hS
      · rw [← Real.cos_neg, ← Real.cos_neg ((w - t) / 2)] at h'
        have := Real.injOn_cos (x₁ := -((w - s) / 2)) (x₂ := -((w - t) / 2))
          ⟨by linarith [(hS s hs).1], by linarith [(hS s hs).2]⟩
          ⟨by linarith [(hS t ht).1], by linarith [(hS t ht).2]⟩ h'
        linarith
      · have := Real.injOn_cos (x₁ := (w - s) / 2) (x₂ := (w - t) / 2)
          ⟨by linarith [(hS s hs).2], by linarith [(hS s hs).1]⟩
          ⟨by linarith [(hS t ht).2], by linarith [(hS t ht).1]⟩ h'
        linarith)
    hsep
    (fun s hs => mul_le_mul_of_nonneg_left (hcosl s hs) (by positivity))
    (fun s _ => by
      have := Real.cos_le_one ((w - s) / 2)
      nlinarith)
  linarith [h]

/-- Chord function on the circle of radius r. -/
noncomputable def ch (r s t : ℝ) : ℝ := 2 * r * |Real.sin ((s - t) / 2)|

/-- Two ends of an arc of length al in [pi, 4 pi / 3] that holds all points. -/
lemma two_end {S : Finset ℝ} {r al : ℝ} (hr : 0 < r) (h1 : Real.pi ≤ al)
    (h2 : al ≤ 4 * Real.pi / 3) (hS : ∀ s ∈ S, 0 ≤ s ∧ s ≤ al)
    (hsep0 : ∀ s ∈ S, ∀ t ∈ S, 2 * r * Real.sin (s / 2) ≠ 2 * r * Real.sin (t / 2) →
      1 ≤ |2 * r * Real.sin (s / 2) - 2 * r * Real.sin (t / 2)|)
    (hsep1 : ∀ s ∈ S, ∀ t ∈ S, 2 * r * Real.sin ((al - s) / 2) ≠ 2 * r * Real.sin ((al - t) / 2) →
      1 ≤ |2 * r * Real.sin ((al - s) / 2) - 2 * r * Real.sin ((al - t) / 2)|) :
    (S.card : ℝ) ≤ 8 / 5 * r + 4 := by
  classical
  have hpi := Real.pi_pos
  -- half count for one end
  have half : ∀ (U : Finset ℝ), (∀ s ∈ U, al / 2 ≤ s ∧ s ≤ al) →
      (∀ s ∈ U, ∀ t ∈ U, 2 * r * Real.sin (s / 2) ≠ 2 * r * Real.sin (t / 2) →
        1 ≤ |2 * r * Real.sin (s / 2) - 2 * r * Real.sin (t / 2)|) →
      (U.card : ℝ) ≤ 2 * r * (1 - Real.sin (al / 4)) + 2 * r * (1 - Real.sin (al / 2)) + 2 := by
    intro U hU hsep
    have hcard := Finset.card_filter_add_card_filter_not (s := U) (fun s => s ≤ Real.pi)
    have e1 := count_le (S := U.filter (fun s => s ≤ Real.pi))
      (f := fun s => 2 * r * Real.sin (s / 2)) (lo := 2 * r * Real.sin (al / 4)) (hi := 2 * r)
      (by nlinarith [Real.sin_le_one (al / 4)])
      (by
        intro s hs t ht h
        have hs' := Finset.mem_filter.mp hs
        have ht' := Finset.mem_filter.mp ht
        have h' : Real.sin (s / 2) = Real.sin (t / 2) :=
          mul_left_cancel₀ (by positivity : (2 * r) ≠ 0) h
        have := Real.injOn_sin (x₁ := s / 2) (x₂ := t / 2)
          ⟨by linarith [(hU s hs'.1).1], by linarith [hs'.2]⟩
          ⟨by linarith [(hU t ht'.1).1], by linarith [ht'.2]⟩ h'
        linarith)
      (fun s hs t ht => hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1)
      (by
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith) (by linarith [hs'.2]) (by linarith [(hU s hs'.1).1])) (by positivity))
      (by
        intro s _
        have := Real.sin_le_one (s / 2)
        show 2 * r * Real.sin (s / 2) ≤ 2 * r
        nlinarith)
    have e2 := count_le (S := U.filter (fun s => ¬ s ≤ Real.pi))
      (f := fun s => 2 * r * Real.sin (s / 2)) (lo := 2 * r * Real.sin (al / 2)) (hi := 2 * r)
      (by nlinarith [Real.sin_le_one (al / 2)])
      (by
        intro s hs t ht h
        have hs' := Finset.mem_filter.mp hs
        have ht' := Finset.mem_filter.mp ht
        have hs2 := not_le.mp hs'.2
        have ht2 := not_le.mp ht'.2
        have h' : Real.sin (s / 2) = Real.sin (t / 2) :=
          mul_left_cancel₀ (by positivity : (2 * r) ≠ 0) h
        rw [← Real.sin_pi_sub, ← Real.sin_pi_sub (t / 2)] at h'
        have := Real.injOn_sin (x₁ := Real.pi - s / 2) (x₂ := Real.pi - t / 2)
          ⟨by linarith [(hU s hs'.1).2], by linarith⟩
          ⟨by linarith [(hU t ht'.1).2], by linarith⟩ h'
        linarith)
      (fun s hs t ht => hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1)
      (by
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hs2 := not_le.mp hs'.2
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.sin_pi_sub, ← Real.sin_pi_sub (s / 2)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith) (by linarith) (by linarith [(hU s hs'.1).2]))
      (by
        intro s _
        have := Real.sin_le_one (s / 2)
        show 2 * r * Real.sin (s / 2) ≤ 2 * r
        nlinarith)
    have hc : (U.card : ℝ) = ((U.filter (fun s => s ≤ Real.pi)).card : ℝ) +
        ((U.filter (fun s => ¬ s ≤ Real.pi)).card : ℝ) := by exact_mod_cast hcard.symm
    linarith
  -- upper half from 0, lower half from al
  have hup := half (S.filter (fun s => al / 2 ≤ s))
    (fun s hs => ⟨(Finset.mem_filter.mp hs).2, (hS s (Finset.mem_filter.mp hs).1).2⟩)
    (fun s hs t ht => hsep0 s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1)
  have hlow := half ((S.filter (fun s => ¬ al / 2 ≤ s)).image (fun s => al - s))
    (by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      have hs' := Finset.mem_filter.mp hs
      have := not_le.mp hs'.2
      constructor <;> linarith [(hS s hs'.1).1])
    (by
      intro x hx y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact hsep1 s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1)
  rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)] at hlow
  have hcard : (S.card : ℝ) = ((S.filter (fun s => al / 2 ≤ s)).card : ℝ) +
      ((S.filter (fun s => ¬ al / 2 ≤ s)).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (fun s => al / 2 ≤ s)).symm
  -- trigonometry: sin (al/4) + sin (al/2) ≥ 8/5
  have hs1 : Real.sqrt 2 / 2 ≤ Real.sin (al / 4) := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hc1 : 1 / 2 ≤ Real.cos (al / 4) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hsq := Real.sin_sq_add_cos_sq (al / 4)
  have hdb : Real.sin (al / 2) = 2 * Real.sin (al / 4) * Real.cos (al / 4) := by
    rw [← Real.sin_two_mul]; ring_nf
  have h2 : (1.414 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have htrig : (8 / 5 : ℝ) ≤ Real.sin (al / 4) + Real.sin (al / 2) := by
    rw [hdb]
    set s := Real.sin (al / 4)
    set c := Real.cos (al / 4)
    have hs7 : (0.707 : ℝ) ≤ s := by linarith
    have hc8 : c ≤ 0.7073 := by nlinarith
    -- (c - 1/2) (0.7073 - c) ≥ 0 bounds s from below
    by_contra hcon
    have hcon := not_le.mp hcon
    have h3 : s * (1 + 2 * c) < 8 / 5 := by linarith
    have h4 : (s * (1 + 2 * c)) ^ 2 < (8 / 5) ^ 2 :=
      pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
    have h5 : (s * (1 + 2 * c)) ^ 2 = (1 - c ^ 2) * (1 + 2 * c) ^ 2 := by
      rw [mul_pow, show s ^ 2 = 1 - c ^ 2 by linarith]
    have h6 : (4 : ℝ) ≤ (1 + 2 * c) ^ 2 := by nlinarith
    rw [h5] at h4
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hc8),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hc8)) (by linarith : (0:ℝ) ≤ c),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hc8)) (sq_nonneg c)]
  nlinarith


lemma ch_eq {r s t x : ℝ} (hr : 0 < r) (h0 : 0 ≤ x) (h1 : x ≤ 2 * Real.pi)
    (h : x = s - t ∨ x = t - s ∨ x = s - t + 2 * Real.pi ∨ x = t - s + 2 * Real.pi) :
    ch r s t = 2 * r * Real.sin (x / 2) := by
  have hnn : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  unfold ch
  congr 1
  rw [← abs_of_nonneg hnn]
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · rw [show (s - t) / 2 = -((t - s) / 2) by ring, Real.sin_neg, abs_neg]
  · rw [show (s - t + 2 * Real.pi) / 2 = (s - t) / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]
  · rw [show (t - s + 2 * Real.pi) / 2 = -((s - t) / 2) + Real.pi by ring, Real.sin_add_pi,
      Real.sin_neg, neg_neg]

lemma sin_ge {x : ℝ} (h1 : Real.pi / 3 ≤ x) (h2 : x ≤ 2 * Real.pi / 3) :
    (0.866 : ℝ) ≤ Real.sin x := by
  have hpi := Real.pi_pos
  have h3 : (1.732 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : Real.sqrt 3 / 2 ≤ Real.sin x := by
    rw [← Real.sin_pi_div_three]
    rcases le_total x (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
    · rw [← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  linarith

/-- Angles of a separated set on a circle of radius r, not in a half circle. -/
theorem circle_count {T : Finset ℝ} {r D : ℝ} (hr : 0 < r) (h0 : (0 : ℝ) ∈ T)
    (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 2 * Real.pi)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, ∀ u ∈ T, ∀ v ∈ T, ch r s t ≠ ch r u v → 1 ≤ |ch r s t - ch r u v|)
    (hD : ∀ s ∈ T, ∀ t ∈ T, ch r s t ≤ D)
    (hsemi : ¬ ∃ θ : ℝ, ∀ t ∈ T, ∃ s, 0 ≤ s ∧ s ≤ Real.pi ∧ (s + θ = t ∨ s + θ = t + 2 * Real.pi)) :
    (T.card : ℝ) ≤ 97 / 100 * D + 13 := by
  classical
  have hpi := Real.pi_pos
  set V : Finset ℝ := insert (2 * Real.pi) T with hV
  have hVT : ∀ w ∈ V, w = 2 * Real.pi ∨ w ∈ T := fun w hw => Finset.mem_insert.mp hw
  have h0V : (0 : ℝ) ∈ V := Finset.mem_insert_of_mem h0
  have h2V : 2 * Real.pi ∈ V := Finset.mem_insert_self _ _
  have hVb : ∀ w ∈ V, 0 ≤ w ∧ w ≤ 2 * Real.pi := by
    intro w hw
    rcases hVT w hw with rfl | h
    · constructor <;> linarith
    · exact ⟨(hT w h).1, (hT w h).2.le⟩
  have rep : ∀ w ∈ V, ∃ t0 ∈ T, ∀ y, ch r t0 y = ch r w y := by
    intro w hw
    rcases hVT w hw with rfl | h
    · refine ⟨0, h0, fun y => ?_⟩
      unfold ch
      rw [show (2 * Real.pi - y) / 2 = (0 - y) / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]
    · exact ⟨w, h, fun _ => rfl⟩
  have vsep : ∀ w ∈ V, ∀ s ∈ T, ∀ t ∈ T, ch r w s ≠ ch r w t → 1 ≤ |ch r w s - ch r w t| := by
    intro w hw s hs t ht
    obtain ⟨t0, ht0, h⟩ := rep w hw
    rw [← h s, ← h t]
    exact hsep t0 ht0 s hs t0 ht0 t ht
  have vD : ∀ w ∈ V, ∀ s ∈ T, ch r w s ≤ D := by
    intro w hw s hs
    obtain ⟨t0, ht0, h⟩ := rep w hw
    rw [← h s]
    exact hD t0 ht0 s hs
  by_cases hgap : ∀ w ∈ V, w < 2 * Real.pi → ∃ c ∈ V, w < c ∧ c ≤ w + 2 * Real.pi / 3
  · -- viewers everywhere: count the antipodes
    set anti : ℝ → ℝ := fun y => if y < Real.pi then y + Real.pi else y - Real.pi with hanti
    have ha : ∀ y, anti y = y + Real.pi ∧ y < Real.pi ∨ anti y = y - Real.pi ∧ Real.pi ≤ y := by
      intro y
      by_cases h : y < Real.pi
      · left; exact ⟨if_pos h, h⟩
      · right; exact ⟨if_neg h, not_lt.mp h⟩
    set Z : Finset ℝ := T.image anti with hZ
    have hZc : Z.card = T.card := by
      refine Finset.card_image_of_injOn (fun x hx y hy hxy => ?_)
      have hx' := hT x hx
      have hy' := hT y hy
      have hxy : anti x = anti y := hxy
      rcases ha x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ha y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rw [h1, h3] at hxy <;> linarith
    have hZb : ∀ z ∈ Z, 0 ≤ z ∧ z < 2 * Real.pi := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      have hy' := hT y hy
      rcases ha y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> constructor <;> linarith
    have hview : ∀ w ∈ V, ∀ z ∈ Z, |w - z| ≤ Real.pi →
        ∃ y ∈ T, 2 * r * Real.cos ((w - z) / 2) = ch r w y := by
      intro w _ z hz hwz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      refine ⟨y, hy, ?_⟩
      have hb := abs_le.mp hwz
      rw [ch_eq (x := Real.pi - (w - anti y)) hr (by linarith) (by linarith)
        (by
          rcases ha y with ⟨h1, _⟩ | ⟨h1, _⟩
          · right; right; right; rw [h1]; ring
          · right; left; rw [h1]; ring),
        show (Real.pi - (w - anti y)) / 2 = Real.pi / 2 - (w - anti y) / 2 by ring,
        Real.sin_pi_div_two_sub]
    have hside : ∀ w ∈ V, ∀ d : ℝ, 0 ≤ d → d ≤ Real.pi → ∀ S ⊆ Z,
        ((∀ s ∈ S, w ≤ s ∧ s ≤ w + d) ∨ (∀ s ∈ S, w - d ≤ s ∧ s ≤ w)) →
        (S.card : ℝ) ≤ r * d ^ 2 / 4 + 1 := by
      intro w hw d hd0 hd S hSZ hS
      refine side_count hr hd0 hd ?_ hS
      have hk : ∀ s ∈ S, |w - s| ≤ Real.pi := by
        intro s hs
        rcases hS with h | h <;> · rw [abs_le]; constructor <;> linarith [(h s hs).1, (h s hs).2]
      intro s hs t ht hne
      obtain ⟨y, hy, e1⟩ := hview w hw s (hSZ hs) (hk s hs)
      obtain ⟨y', hy', e2⟩ := hview w hw t (hSZ ht) (hk t ht)
      rw [e1, e2] at hne ⊢
      exact vsep w hw y hy y' hy' hne
    have block : ∀ u ∈ V, ∀ v ∈ V, u ≤ v → v ≤ u + 2 * Real.pi / 3 →
        ((Z.filter (fun z => z ≤ v)).card : ℝ) ≤
          (Z.filter (fun z => z ≤ u)).card + r * (v - u) * Real.pi / 12 + 2 := by
      intro u hu v hv huv hvu
      have b1 := hside u hu ((v - u) / 2) (by linarith) (by linarith)
        (Z.filter (fun z => u ≤ z ∧ z ≤ u + (v - u) / 2)) (Finset.filter_subset _ _)
        (Or.inl fun s hs => (Finset.mem_filter.mp hs).2)
      have b2 := hside v hv ((v - u) / 2) (by linarith) (by linarith)
        (Z.filter (fun z => v - (v - u) / 2 ≤ z ∧ z ≤ v)) (Finset.filter_subset _ _)
        (Or.inr fun s hs => (Finset.mem_filter.mp hs).2)
      have hsub : Z.filter (fun z => z ≤ v) ⊆ Z.filter (fun z => z ≤ u) ∪
          (Z.filter (fun z => u ≤ z ∧ z ≤ u + (v - u) / 2) ∪
            Z.filter (fun z => v - (v - u) / 2 ≤ z ∧ z ≤ v)) := by
        intro z hz
        obtain ⟨hz, hzv⟩ := Finset.mem_filter.mp hz
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases le_total z u with h | h
        · exact Or.inl ⟨hz, h⟩
        · rcases le_total z (u + (v - u) / 2) with h' | h'
          · exact Or.inr (Or.inl ⟨hz, h, h'⟩)
          · exact Or.inr (Or.inr ⟨hz, by linarith, hzv⟩)
      have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have hc' : ((Z.filter (fun z => z ≤ v)).card : ℝ) ≤ (Z.filter (fun z => z ≤ u)).card +
          ((Z.filter (fun z => u ≤ z ∧ z ≤ u + (v - u) / 2)).card +
            (Z.filter (fun z => v - (v - u) / 2 ≤ z ∧ z ≤ v)).card) := by exact_mod_cast hc
      have hq : r * (v - u) * (v - u) ≤ r * (v - u) * (2 * Real.pi / 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr.le (by linarith))
      nlinarith
    have step : ∀ w ∈ V, ∃ w' ∈ V, w ≤ w' ∧ w' ≤ w + 2 * Real.pi / 3 ∧
        ∀ x ∈ V, x ≤ w + 2 * Real.pi / 3 → x ≤ w' := by
      intro w hw
      have hne : (V.filter (fun x => x ≤ w + 2 * Real.pi / 3)).Nonempty :=
        ⟨w, Finset.mem_filter.mpr ⟨hw, by linarith⟩⟩
      have hm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
      exact ⟨_, hm.1, Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hw, by linarith⟩), hm.2,
        fun x hx hx' => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hx, hx'⟩)⟩
    -- two steps move by more than 2 pi / 3 or reach 2 pi
    have two : ∀ w ∈ V, ∃ w' ∈ V, (w + 2 * Real.pi / 3 < w' ∨ w' = 2 * Real.pi) ∧
        ((Z.filter (fun z => z ≤ w')).card : ℝ) ≤
          (Z.filter (fun z => z ≤ w)).card + r * (w' - w) * Real.pi / 12 + 4 := by
      intro w hw
      obtain ⟨b, hb, hwb, hbw, hbm⟩ := step w hw
      obtain ⟨c, hc, hbc, hcb, hcm⟩ := step b hb
      refine ⟨c, hc, ?_, ?_⟩
      · rcases (hVb b hb).2.lt_or_eq with h | h
        · obtain ⟨x, hx, hbx, hxb⟩ := hgap b hb h
          left
          by_contra hcon
          exact absurd (hbm x hx ((hcm x hx hxb).trans (not_lt.mp hcon))) (not_le.mpr hbx)
        · right
          exact le_antisymm (hVb c hc).2 (h ▸ hbc)
      · have e1 := block w hw b hb hwb hbw
        have e2 := block b hb c hc hbc hcb
        nlinarith
    obtain ⟨w1, hw1, a1, c1⟩ := two 0 h0V
    obtain ⟨w2, hw2, a2, c2⟩ := two w1 hw1
    obtain ⟨w3, hw3, a3, c3⟩ := two w2 hw2
    have hw3e : w3 = 2 * Real.pi := by
      have b1 := (hVb w1 hw1).2
      have b2 := (hVb w2 hw2).2
      have b3 := (hVb w3 hw3).2
      rcases a3 with a3 | a3
      · rcases a2 with a2 | a2
        · rcases a1 with a1 | a1 <;> linarith
        · linarith
      · exact a3
    have hall : Z.filter (fun z => z ≤ w3) = Z :=
      Finset.filter_true_of_mem fun z hz => by rw [hw3e]; exact (hZb z hz).2.le
    have hz0 : ((Z.filter (fun z => z ≤ 0)).card : ℝ) ≤ 1 := by
      have : (Z.filter (fun z => z ≤ 0)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        linarith [(hZb x hx'.1).1, (hZb y hy'.1).1, hx'.2, hy'.2]
      exact_mod_cast this
    rw [hall, hZc] at c3
    have htot : (T.card : ℝ) ≤ r * (2 * Real.pi) * Real.pi / 12 + 13 := by
      rw [hw3e] at c3
      nlinarith
    -- a point near the antipode of 0
    obtain ⟨b, hb, _, hbw, hbm⟩ := step 0 h0V
    obtain ⟨x, hx, hbx, hxb⟩ := hgap b hb (by linarith)
    have hx1 : 2 * Real.pi / 3 < x := by
      by_contra hcon
      exact absurd (hbm x hx (by linarith [not_lt.mp hcon])) (not_le.mpr hbx)
    have hd := vD x hx 0 h0
    rw [ch_eq (x := x) hr (by linarith) (by linarith) (Or.inl (by ring))] at hd
    have hs := sin_ge (x := x / 2) (by linarith) (by linarith)
    have hDr : 1.732 * r ≤ D := by nlinarith
    have hp2 : Real.pi ^ 2 ≤ 9.8697 := by nlinarith [Real.pi_lt_d4]
    nlinarith
  · -- a gap longer than 2 pi / 3
    push Not at hgap
    obtain ⟨w, hw, hw2, hwg⟩ := hgap
    have hwT : w ∈ T := (hVT w hw).resolve_left hw2.ne
    have hne : (V.filter (fun x => w < x)).Nonempty := ⟨_, Finset.mem_filter.mpr ⟨h2V, hw2⟩⟩
    obtain ⟨c, hc, hwc, hcm⟩ : ∃ c ∈ V, w < c ∧ ∀ x ∈ V, w < x → c ≤ x :=
      ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1,
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2,
        fun x hx hx' => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hx'⟩)⟩
    have hcg := hwg c hc hwc
    have hcb := hVb c hc
    have hwb := hT w hwT
    set al : ℝ := 2 * Real.pi - (c - w) with hal
    set f : ℝ → ℝ := fun y => if c ≤ y then y - c else y - c + 2 * Real.pi with hf
    have hfc : ∀ y ∈ T, (f y = y - c ∧ c ≤ y) ∨ (f y = y - c + 2 * Real.pi ∧ y ≤ w) := by
      intro y hy
      by_cases h : c ≤ y
      · left; exact ⟨if_pos h, h⟩
      · right
        refine ⟨if_neg h, ?_⟩
        by_contra hcon
        exact h (hcm y (Finset.mem_insert_of_mem hy) (not_le.mp hcon))
    have hfb : ∀ y ∈ T, 0 ≤ f y ∧ f y ≤ al := by
      intro y hy
      have hy' := hT y hy
      rcases hfc y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> constructor <;> linarith
    have hgpi : c - w < Real.pi := by
      by_contra hcon
      refine hsemi ⟨c, fun t ht => ⟨f t, (hfb t ht).1, by linarith [(hfb t ht).2], ?_⟩⟩
      rcases hfc t ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · left; ring
      · right; ring
    have e0 : ∀ y ∈ T, ch r c y = 2 * r * Real.sin (f y / 2) := by
      intro y hy
      refine ch_eq hr (hfb y hy).1 (by linarith [(hfb y hy).2]) ?_
      rcases hfc y hy with ⟨h1, _⟩ | ⟨h1, _⟩
      · right; left; exact h1
      · right; right; right; exact h1
    have e1 : ∀ y ∈ T, ch r w y = 2 * r * Real.sin ((al - f y) / 2) := by
      intro y hy
      refine ch_eq hr (by linarith [(hfb y hy).2]) (by linarith [(hfb y hy).1]) ?_
      rcases hfc y hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · right; right; left; rw [hal]; ring
      · left; rw [hal]; ring
    have hinj : (T.image f).card = T.card := by
      refine Finset.card_image_of_injOn (fun x hx y hy hxy => ?_)
      have hx' := hT x hx
      have hy' := hT y hy
      have hxy : f x = f y := hxy
      rcases hfc x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfc y hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rw [h1, h3] at hxy <;> linarith
    have hcount := two_end (S := T.image f) (al := al) hr (by linarith) (by linarith)
      (by
        intro s hs
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
        exact hfb y hy)
      (by
        intro s hs t ht
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp ht
        rw [← e0 y hy, ← e0 y' hy']
        exact vsep c hc y hy y' hy')
      (by
        intro s hs t ht
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp ht
        rw [← e1 y hy, ← e1 y' hy']
        exact vsep w hw y hy y' hy')
    rw [hinj] at hcount
    have hd := vD c hc w hwT
    rw [ch_eq (x := c - w) hr (by linarith) (by linarith) (Or.inl rfl)] at hd
    have hs := sin_ge (x := (c - w) / 2) (by linarith) (by linarith)
    nlinarith

open scoped EuclideanGeometry in
/-- The circle case for a planar set: r is any radius, B is not in a half circle. -/
theorem planar {B : Finset ℝ²} {a b r D : ℝ} (hr : 0 < r) (hne : B.Nonempty)
    (hsep : Erdos100.DistancesSeparated B)
    (hD : ∀ p ∈ B, ∀ q ∈ B, dist p q ≤ D)
    (hcirc : ∀ p ∈ B, (p 0 - a) ^ 2 + (p 1 - b) ^ 2 = r ^ 2)
    (hsemi : ¬ ∃ θ : ℝ, ∀ p ∈ B, ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.pi ∧
        p 0 = a + r * Real.cos (t + θ) ∧ p 1 = b + r * Real.sin (t + θ)) :
    (B.card : ℝ) ≤ 97 / 100 * D + 13 := by
  classical
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith
  have hang : ∀ p : ℝ², ∃ φ : ℝ, p ∈ B → p 0 = a + r * Real.cos φ ∧ p 1 = b + r * Real.sin φ := by
    intro p
    by_cases hp : p ∈ B
    · have h := hcirc p hp
      set z : ℂ := ⟨p 0 - a, p 1 - b⟩ with hz
      have hn : ‖z‖ = r := by
        have : ‖z‖ ^ 2 = r ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, ← h]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp this
      refine ⟨z.arg, fun _ => ⟨?_, ?_⟩⟩
      · have := Complex.norm_mul_cos_arg z
        rw [hn] at this
        rw [this]; simp [hz]
      · have := Complex.norm_mul_sin_arg z
        rw [hn] at this
        rw [this]; simp [hz]
    · exact ⟨0, fun h => absurd h hp⟩
  choose φ hφ using hang
  obtain ⟨p0, hp0⟩ := hne
  set τ : ℝ² → ℝ := fun p => toIcoMod h2pi 0 (φ p - φ p0) with hτ
  have hτe : ∀ p, ∃ k : ℤ, τ p + φ p0 = φ p - k * (2 * Real.pi) := by
    intro p
    refine ⟨toIcoDiv h2pi 0 (φ p - φ p0), ?_⟩
    have := self_sub_toIcoDiv_zsmul h2pi 0 (φ p - φ p0)
    rw [zsmul_eq_mul] at this
    show toIcoMod h2pi 0 (φ p - φ p0) + φ p0 = _
    linarith
  have hco : ∀ p ∈ B, p 0 = a + r * Real.cos (τ p + φ p0) ∧ p 1 = b + r * Real.sin (τ p + φ p0) := by
    intro p hp
    obtain ⟨k, hk⟩ := hτe p
    rw [hk, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    exact hφ p hp
  have hτb : ∀ p, 0 ≤ τ p ∧ τ p < 2 * Real.pi := by
    intro p
    have := toIcoMod_mem_Ico h2pi 0 (φ p - φ p0)
    rw [zero_add] at this
    exact this
  have hdist : ∀ p ∈ B, ∀ q ∈ B, dist p q = ch r (τ p) (τ q) := by
    intro p hp q hq
    have h1 := hco p hp
    have h2 := hco q hq
    have hnn : 0 ≤ ch r (τ p) (τ q) := by unfold ch; positivity
    rw [← sq_eq_sq₀ dist_nonneg hnn, EuclideanSpace.dist_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, h1.1, h1.2, h2.1, h2.2]
    unfold ch
    rw [mul_pow, sq_abs]
    have e1 := Real.cos_sub_cos (τ p + φ p0) (τ q + φ p0)
    have e2 := Real.sin_sub_sin (τ p + φ p0) (τ q + φ p0)
    rw [show (τ p + φ p0 - (τ q + φ p0)) / 2 = (τ p - τ q) / 2 by ring] at e1 e2
    have e3 := Real.sin_sq_add_cos_sq ((τ p + φ p0 + (τ q + φ p0)) / 2)
    calc _ = r ^ 2 * ((Real.cos (τ p + φ p0) - Real.cos (τ q + φ p0)) ^ 2 +
          (Real.sin (τ p + φ p0) - Real.sin (τ q + φ p0)) ^ 2) := by ring
      _ = _ := by
        rw [e1, e2]
        linear_combination (4 * r ^ 2 * Real.sin ((τ p - τ q) / 2) ^ 2) * e3
  have hinj : (B.image τ).card = B.card := by
    refine Finset.card_image_of_injOn (fun p hp q hq hpq => ?_)
    have hpq : τ p = τ q := hpq
    have h := hdist p hp q hq
    rw [hpq] at h
    exact dist_eq_zero.mp (by rw [h]; simp [ch])
  have h := circle_count (T := B.image τ) (r := r) (D := D) hr
    (Finset.mem_image.mpr ⟨p0, hp0, by simp [hτ]⟩)
    (by
      intro t ht
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
      exact hτb p)
    (by
      intro s hs t ht u hu v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hv
      rw [← hdist p hp q hq, ← hdist p' hp' q' hq']
      exact fun hne => hsep p q p' q' hp hq hp' hq' hne)
    (by
      intro s hs t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
      rw [← hdist p hp q hq]
      exact hD p hp q hq)
    (by
      rintro ⟨θ, hθ⟩
      refine hsemi ⟨θ + φ p0, fun p hp => ?_⟩
      obtain ⟨s, hs0, hs1, hs⟩ := hθ (τ p) (Finset.mem_image_of_mem τ hp)
      refine ⟨s, hs0, hs1, ?_⟩
      have h := hco p hp
      rcases hs with hs | hs
      · rw [show s + (θ + φ p0) = τ p + φ p0 by linarith]
        exact h
      · rw [show s + (θ + φ p0) = τ p + φ p0 + 2 * Real.pi by linarith, Real.cos_add_two_pi,
          Real.sin_add_two_pi]
        exact h)
  rwa [hinj] at h

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open scoped EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  filter_upwards [Filter.eventually_ge_atTop 1000] with n hn A hcard hsep harc hB
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨B, hBA, a, b, r, hr, hrn, hcirc, hBc⟩ := hB
  by_contra hlt
  have hlt := not_le.mp hlt
  have hBR : 99 * (n : ℝ) ≤ 100 * B.card := by exact_mod_cast hBc
  have h := OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.planar (B := B)
    (D := Metric.diam (A : Set ℝ²)) hr (Finset.card_pos.mp (by omega))
    (fun p q p' q' hp hq hp' hq' => hsep p q p' q' (hBA hp) (hBA hq) (hBA hp') (hBA hq'))
    (fun p hp q hq => Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (hBA hp) (hBA hq))
    hcirc
    (fun ⟨θ, hθ⟩ => absurd (harc B hBA a b r θ hr hrn hθ) (not_lt.mpr hBc))
  linarith
