import OMAStatements.S_mo_373584
import Mathlib

namespace OMA_Helpers

lemma cos_int (n : ℝ) (k : ℤ) (hk : n = k) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (n * (2 * Real.pi * x)) = 0 := by
  have hc : n * (2 * Real.pi) ≠ 0 := by positivity
  have h : ∀ x : ℝ, n * (2 * Real.pi * x) = (n * (2 * Real.pi)) * x := fun x => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) hc, integral_cos]
  have h2 : Real.sin (n * (2 * Real.pi) * 1) = 0 := by
    have := Real.sin_int_mul_pi (2 * k)
    rw [← this, hk]; push_cast; ring_nf
  rw [h2]; simp

lemma cube (a : ℝ) : (Real.cos (1 * a) + Real.cos (2 * a)) ^ 3 =
    3 / 4 + 9 / 4 * Real.cos (1 * a) + 9 / 4 * Real.cos (2 * a) + 1 * Real.cos (3 * a)
      + 3 / 4 * Real.cos (4 * a) + 3 / 4 * Real.cos (5 * a) + 1 / 4 * Real.cos (6 * a) := by
  have h2 : Real.cos (2 * a) = 2 * Real.cos a ^ 2 - 1 := Real.cos_two_mul a
  have h3 : Real.cos (3 * a) = 4 * Real.cos a ^ 3 - 3 * Real.cos a := Real.cos_three_mul a
  have h4 : Real.cos (4 * a) = 2 * Real.cos (2 * a) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have h6 : Real.cos (6 * a) = 2 * Real.cos (3 * a) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have h5 : Real.cos (5 * a) = 2 * Real.cos (4 * a) * Real.cos a - Real.cos (3 * a) := by
    have e1 := Real.cos_add (4 * a) a
    have e2 := Real.cos_sub (4 * a) a
    rw [show 4 * a + a = 5 * a by ring] at e1
    rw [show 4 * a - a = 3 * a by ring] at e2
    linarith
  rw [h5, h6, h4, h3, h2, one_mul]; ring

lemma sin_le (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Real.sin ((u + v) / 10) ≤ (u + v) / 10 - (u + v) ^ 3 / 6000 + 1 / 12000 := by
  have h2 : |u + v| ≤ 2 := (abs_add_le u v).trans (by linarith)
  have h1 : |(u + v) / 10| ≤ 1 / 5 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; linarith
  have h := (abs_le.mp (Real.sin_bound (h1.trans (by norm_num)))).2
  have h4 : |(u + v) / 10| ^ 5 ≤ (1 / 5) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) h1 5
  have e : ((u + v) / 10) ^ 3 / 6 = (u + v) ^ 3 / 6000 := by ring
  rw [e] at h
  linarith

lemma step (a b : ℝ) : ∫ x in (0 : ℝ)..1, (if x ≤ 2 / 3 then a else b) = 2 / 3 * a + 1 / 3 * b := by
  have h1 : Set.EqOn (fun _ : ℝ => a) (fun x : ℝ => if x ≤ 2 / 3 then a else b)
      (Set.uIoc 0 (2 / 3)) := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    simp [hx.2]
  have h2 : Set.EqOn (fun _ : ℝ => b) (fun x : ℝ => if x ≤ 2 / 3 then a else b)
      (Set.uIoc (2 / 3) 1) := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    simp [not_le.mpr hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2 / 3)
    (intervalIntegrable_const.congr h1) (intervalIntegrable_const.congr h2),
    ← intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ h1),
    ← intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ h2)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma anti_per (L : ℝ) (h : ℝ → ℝ) (ha : ∀ x, h (x + L / 2) = -h x) : Function.Periodic h L := by
  intro x
  rw [show x + L = x + L / 2 + L / 2 by ring, ha, ha, neg_neg]

lemma anti_int (L : ℝ) (h : ℝ → ℝ) (hL : 0 < L) (ha : ∀ x, h (x + L / 2) = -h x)
    (hi : IntervalIntegrable h MeasureTheory.volume 0 L) : ∫ x in (0 : ℝ)..L, h x = 0 := by
  have hm : L / 2 ∈ Set.uIcc 0 L := by
    rw [Set.uIcc_of_le hL.le]; constructor <;> linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := L / 2)
    (hi.mono_set (Set.uIcc_subset_uIcc_left hm)) (hi.mono_set (Set.uIcc_subset_uIcc_right hm))]
  have e := intervalIntegral.integral_comp_add_right (a := 0) (b := L / 2) h (L / 2)
  simp only [ha, intervalIntegral.integral_neg, zero_add, add_halves] at e
  rw [← e]; ring

lemma smooth_ex : ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ Function.Periodic f 1 ∧
      (∫ x in (0 : ℝ)..1, f x) = 0 ∧ (∫ x in (0 : ℝ)..1, Real.sin (f x)) ≠ 0 := by
  have c1 := cos_int 1 1 (by norm_num) (by norm_num)
  have c2 := cos_int 2 2 (by norm_num) (by norm_num)
  have c3 := cos_int 3 3 (by norm_num) (by norm_num)
  have c4 := cos_int 4 4 (by norm_num) (by norm_num)
  have c5 := cos_int 5 5 (by norm_num) (by norm_num)
  have c6 := cos_int 6 6 (by norm_num) (by norm_num)
  have ii : ∀ c n : ℝ, IntervalIntegrable (fun x : ℝ => c * Real.cos (n * (2 * Real.pi * x)))
      MeasureTheory.volume 0 1 := fun c n =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have key : ∀ a0 a1 a2 a3 a4 a5 a6 : ℝ, ∫ x in (0 : ℝ)..1,
      (a0 + a1 * Real.cos (1 * (2 * Real.pi * x)) + a2 * Real.cos (2 * (2 * Real.pi * x))
       + a3 * Real.cos (3 * (2 * Real.pi * x)) + a4 * Real.cos (4 * (2 * Real.pi * x))
       + a5 * Real.cos (5 * (2 * Real.pi * x)) + a6 * Real.cos (6 * (2 * Real.pi * x))) = a0 := by
    intro a0 a1 a2 a3 a4 a5 a6
    have i0 : IntervalIntegrable (fun _ : ℝ => a0) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    have i1 := i0.add (ii a1 1)
    have i2 := i1.add (ii a2 2)
    have i3 := i2.add (ii a3 3)
    have i4 := i3.add (ii a4 4)
    have i5 := i4.add (ii a5 5)
    rw [intervalIntegral.integral_add i5 (ii a6 6), intervalIntegral.integral_add i4 (ii a5 5),
      intervalIntegral.integral_add i3 (ii a4 4), intervalIntegral.integral_add i2 (ii a3 3),
      intervalIntegral.integral_add i1 (ii a2 2), intervalIntegral.integral_add i0 (ii a1 1)]
    simp only [intervalIntegral.integral_const_mul, c1, c2, c3, c4, c5, c6]
    simp
  refine ⟨fun x => (Real.cos (1 * (2 * Real.pi * x)) + Real.cos (2 * (2 * Real.pi * x))) / 10,
    by fun_prop, ?_, ?_, ?_⟩
  · intro x
    have e1 : Real.cos (1 * (2 * Real.pi * (x + 1))) = Real.cos (1 * (2 * Real.pi * x)) := by
      rw [← Real.cos_add_two_pi (1 * (2 * Real.pi * x))]; ring_nf
    have e2 : Real.cos (2 * (2 * Real.pi * (x + 1))) = Real.cos (2 * (2 * Real.pi * x)) := by
      rw [← Real.cos_add_two_pi (2 * (2 * Real.pi * x)),
        ← Real.cos_add_two_pi (2 * (2 * Real.pi * x) + 2 * Real.pi)]
      ring_nf
    simp only [e1, e2]
  · refine Eq.trans ?_ (key 0 (1 / 10) (1 / 10) 0 0 0 0)
    congr 1; ext x; ring
  · apply ne_of_lt
    have hle : ∫ x in (0 : ℝ)..1, Real.sin ((Real.cos (1 * (2 * Real.pi * x))
        + Real.cos (2 * (2 * Real.pi * x))) / 10) ≤ _ :=
      intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun x _ => sin_le _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
    refine hle.trans_lt ?_
    have e := key (1 / 12000 - 3 / 24000) (1 / 10 - 9 / 24000) (1 / 10 - 9 / 24000) (-1 / 6000)
      (-3 / 24000) (-3 / 24000) (-1 / 24000)
    refine lt_of_eq_of_lt (Eq.trans ?_ e) (by norm_num)
    congr 1; ext x; rw [cube]; ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_373584.main := by
  refine ⟨smooth_ex, ⟨?_, ?_⟩, ?_⟩
  · rw [step]; ring
  · simp only [apply_ite Real.sin]
    rw [step]; simp
  · intro L f hL hf
    have hs : ∀ x : ℝ, Real.sin (f (x + L / 2)) = -Real.sin (f x) := fun x => by
      rw [hf, Real.sin_neg]
    have hh : ∀ x : ℝ, Real.sinh (f (x + L / 2)) = -Real.sinh (f x) := fun x => by
      rw [hf, Real.sinh_neg]
    exact ⟨hs, hh, anti_per L _ hs, anti_per L _ hh, anti_int L _ hL hs, anti_int L _ hL hh⟩
