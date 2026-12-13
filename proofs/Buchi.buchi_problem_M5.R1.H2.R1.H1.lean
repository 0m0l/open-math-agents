import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Proof of `Buchi.buchi_problem_M5.R1.H2.R1.H1` by applying the fourth-order forward-difference
mean value theorem to `f(t) = sqrt(t^2 - D)` on `[x, x + 4]`.
-/

-- Step Buchi.buchi_problem_M5.R1.H2.R1.H1: hypothesis H1 of reduction Buchi.buchi_problem_M5.R1.H2.R1
-- Credit: @dicksonsam
-- H1 := ∀ x D y0 y1 y2 y3 y4 : ℤ, 0<x → 0<D →   0≤y0 → 0≤y1 → 0≤y2 → 0≤y3 → 0≤y4 →   y0^2=x^2-D → y1^2=(x+1)^2-D → y2^2=(x+2)^2-D →   y3^2=(x+3)^2-D → y4^2=(x+4)^2-D → y0^7≤15*(x+4)^4

private lemma mvt_unit {g g' : ℝ → ℝ} {u : ℝ}
    (hg : ∀ t ∈ Set.Icc u (u + 1), HasDerivAt g (g' t) t) :
    ∃ c ∈ Set.Ioo u (u + 1), g' c = g (u + 1) - g u := by
  have hcont : ContinuousOn g (Set.Icc u (u + 1)) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo u (u + 1), HasDerivAt g (g' t) t :=
    fun t ht => hg t (Set.Ioo_subset_Icc_self ht)
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith) hcont hderiv
  refine ⟨c, hc, ?_⟩
  simpa using heq

private lemma hasDerivAt_shift {f f' : ℝ → ℝ} {a t c : ℝ}
    (hf : ∀ u ∈ Set.Icc a (a + 4), HasDerivAt f (f' u) u)
    (htc : t + c ∈ Set.Icc a (a + 4)) :
    HasDerivAt (fun u => f (u + c)) (f' (t + c)) t :=
  ((hf (t + c) htc).comp t ((hasDerivAt_id t).add_const c)).congr_deriv (mul_one _)

private lemma exists_fourth_diff_eq_deriv {f0 f1 f2 f3 f4 : ℝ → ℝ} {a : ℝ}
    (h01 : ∀ t ∈ Set.Icc a (a + 4), HasDerivAt f0 (f1 t) t)
    (h12 : ∀ t ∈ Set.Icc a (a + 4), HasDerivAt f1 (f2 t) t)
    (h23 : ∀ t ∈ Set.Icc a (a + 4), HasDerivAt f2 (f3 t) t)
    (h34 : ∀ t ∈ Set.Icc a (a + 4), HasDerivAt f3 (f4 t) t) :
    ∃ ξ ∈ Set.Ioo a (a + 4),
      f0 (a + 4) - 4 * f0 (a + 3) + 6 * f0 (a + 2) - 4 * f0 (a + 1) + f0 a = f4 ξ := by
  let g3 : ℝ → ℝ := fun t => f0 (t + 3) - 3 * f0 (t + 2) + 3 * f0 (t + 1) - f0 t
  let g3' : ℝ → ℝ := fun t => f1 (t + 3) - 3 * f1 (t + 2) + 3 * f1 (t + 1) - f1 t
  have hg3 : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt g3 (g3' t) t := by
    intro t ht
    have d3 := hasDerivAt_shift h01 (by constructor <;> linarith [ht.1, ht.2] : t + 3 ∈ Set.Icc a (a + 4))
    have d2 := (hasDerivAt_shift h01 (by constructor <;> linarith [ht.1, ht.2] : t + 2 ∈ Set.Icc a (a + 4))).const_mul 3
    have d1 := (hasDerivAt_shift h01 (by constructor <;> linarith [ht.1, ht.2] : t + 1 ∈ Set.Icc a (a + 4))).const_mul 3
    have d0 := h01 t (by constructor <;> linarith [ht.1, ht.2])
    exact ((d3.sub d2).add d1).sub d0
  obtain ⟨c1, hc1, e1⟩ := mvt_unit hg3
  let g2 : ℝ → ℝ := fun t => f1 (t + 2) - 2 * f1 (t + 1) + f1 t
  let g2' : ℝ → ℝ := fun t => f2 (t + 2) - 2 * f2 (t + 1) + f2 t
  have hg2 : ∀ t ∈ Set.Icc c1 (c1 + 1), HasDerivAt g2 (g2' t) t := by
    intro t ht
    have d2 := hasDerivAt_shift h12 (by constructor <;> linarith [ht.1, ht.2, hc1.1, hc1.2] : t + 2 ∈ Set.Icc a (a + 4))
    have d1 := (hasDerivAt_shift h12 (by constructor <;> linarith [ht.1, ht.2, hc1.1, hc1.2] : t + 1 ∈ Set.Icc a (a + 4))).const_mul 2
    have d0 := h12 t (by constructor <;> linarith [ht.1, ht.2, hc1.1, hc1.2])
    exact (d2.sub d1).add d0
  obtain ⟨c2, hc2, e2⟩ := mvt_unit hg2
  let g1 : ℝ → ℝ := fun t => f2 (t + 1) - f2 t
  let g1' : ℝ → ℝ := fun t => f3 (t + 1) - f3 t
  have hg1 : ∀ t ∈ Set.Icc c2 (c2 + 1), HasDerivAt g1 (g1' t) t := by
    intro t ht
    have d1 := hasDerivAt_shift h23 (by constructor <;> linarith [ht.1, ht.2, hc1.1, hc1.2, hc2.1, hc2.2] : t + 1 ∈ Set.Icc a (a + 4))
    have d0 := h23 t (by constructor <;> linarith [ht.1, ht.2, hc1.1, hc1.2, hc2.1, hc2.2])
    exact d1.sub d0
  obtain ⟨c3, hc3, e3⟩ := mvt_unit hg1
  have hg0 : ∀ t ∈ Set.Icc c3 (c3 + 1), HasDerivAt f3 (f4 t) t := by
    intro t ht
    exact h34 t (by constructor <;> linarith [ht.1, ht.2, hc1.1, hc1.2, hc2.1, hc2.2, hc3.1, hc3.2])
  obtain ⟨c4, hc4, e4⟩ := mvt_unit hg0
  refine ⟨c4, ⟨by linarith [hc1.1, hc2.1, hc3.1, hc4.1], by linarith [hc1.2, hc2.2, hc3.2, hc4.2]⟩, ?_⟩
  have hlink1 : f0 (a + 4) - 4 * f0 (a + 3) + 6 * f0 (a + 2) - 4 * f0 (a + 1) + f0 a =
      g3 (a + 1) - g3 a := by
    dsimp only [g3]
    have h4 : a + 1 + 3 = a + 4 := by ring
    have h3 : a + 1 + 2 = a + 3 := by ring
    have h2 : a + 1 + 1 = a + 2 := by ring
    rw [h4, h3, h2]
    ring
  have hlink2 : g3' c1 = g2 (c1 + 1) - g2 c1 := by
    dsimp only [g3', g2]
    have h3 : c1 + 1 + 2 = c1 + 3 := by ring
    have h2 : c1 + 1 + 1 = c1 + 2 := by ring
    rw [h3, h2]
    ring
  have hlink3 : g2' c2 = g1 (c2 + 1) - g1 c2 := by
    dsimp only [g2', g1]
    have h2 : c2 + 1 + 1 = c2 + 2 := by ring
    rw [h2]
    ring
  have hlink4 : g1' c3 = f3 (c3 + 1) - f3 c3 := rfl
  linarith only [hlink1, e1, hlink2, e2, hlink3, e3, hlink4, e4]

private lemma hasDerivAt_f0 (D t : ℝ) (hpos : 0 < t ^ 2 - D) :
    HasDerivAt (fun u => Real.sqrt (u ^ 2 - D)) (t / Real.sqrt (t ^ 2 - D)) t := by
  have hinner : HasDerivAt (fun u => u ^ 2 - D) (2 * t) t :=
    ((hasDerivAt_pow 2 t).sub_const D).congr_deriv (by norm_num)
  have hcomp : HasDerivAt (fun u => Real.sqrt (u ^ 2 - D))
      (1 / (2 * Real.sqrt (t ^ 2 - D)) * (2 * t)) t :=
    (Real.hasDerivAt_sqrt hpos.ne').comp t hinner
  refine hcomp.congr_deriv ?_
  have hs : Real.sqrt (t ^ 2 - D) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp

private lemma hasDerivAt_f1 (D t : ℝ) (hpos : 0 < t ^ 2 - D) :
    HasDerivAt (fun u => u / Real.sqrt (u ^ 2 - D)) (-D / Real.sqrt (t ^ 2 - D) ^ 3) t := by
  have hs : Real.sqrt (t ^ 2 - D) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs2 : Real.sqrt (t ^ 2 - D) ^ 2 = t ^ 2 - D := Real.sq_sqrt hpos.le
  have hdiv := (hasDerivAt_id t).div (hasDerivAt_f0 D t hpos) hs
  refine hdiv.congr_deriv ?_
  set s := Real.sqrt (t ^ 2 - D)
  dsimp only [id]
  have hnum : 1 * s - t * (t / s) = -D / s := by
    rw [eq_div_iff hs]
    field_simp
    linarith only [hs2]
  rw [hnum]
  field_simp

private lemma hasDerivAt_f2 (D t : ℝ) (hpos : 0 < t ^ 2 - D) :
    HasDerivAt (fun u => -D / Real.sqrt (u ^ 2 - D) ^ 3)
      (3 * D * t / Real.sqrt (t ^ 2 - D) ^ 5) t := by
  have hs : Real.sqrt (t ^ 2 - D) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hpow0 := (hasDerivAt_pow 3 (Real.sqrt (t ^ 2 - D))).comp t (hasDerivAt_f0 D t hpos)
  have hpow : HasDerivAt (fun u => Real.sqrt (u ^ 2 - D) ^ 3)
      (3 * Real.sqrt (t ^ 2 - D) ^ 2 * (t / Real.sqrt (t ^ 2 - D))) t :=
    hpow0.congr_deriv (by norm_num)
  have hdiv := (hasDerivAt_const t (-D)).div hpow (pow_ne_zero 3 hs)
  refine hdiv.congr_deriv ?_
  field_simp
  ring

private lemma hasDerivAt_f3 (D t : ℝ) (hpos : 0 < t ^ 2 - D) :
    HasDerivAt (fun u => 3 * D * u / Real.sqrt (u ^ 2 - D) ^ 5)
      (-3 * D * (4 * t ^ 2 + D) / Real.sqrt (t ^ 2 - D) ^ 7) t := by
  have hs : Real.sqrt (t ^ 2 - D) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs2 : Real.sqrt (t ^ 2 - D) ^ 2 = t ^ 2 - D := Real.sq_sqrt hpos.le
  have htop : HasDerivAt (fun u => 3 * D * u) (3 * D) t :=
    ((hasDerivAt_id t).const_mul (3 * D)).congr_deriv (mul_one _)
  have hpow0 := (hasDerivAt_pow 5 (Real.sqrt (t ^ 2 - D))).comp t (hasDerivAt_f0 D t hpos)
  have hpow : HasDerivAt (fun u => Real.sqrt (u ^ 2 - D) ^ 5)
      (5 * Real.sqrt (t ^ 2 - D) ^ 4 * (t / Real.sqrt (t ^ 2 - D))) t :=
    hpow0.congr_deriv (by norm_num)
  have hdiv := htop.div hpow (pow_ne_zero 5 hs)
  refine hdiv.congr_deriv ?_
  set s := Real.sqrt (t ^ 2 - D)
  have h4 : 5 * s ^ 4 * (t / s) = 5 * s ^ 3 * t := by
    field_simp
  have hnum : 3 * D * s ^ 5 - 3 * D * t * (5 * s ^ 4 * (t / s)) =
      -3 * D * (4 * t ^ 2 + D) * s ^ 3 := by
    rw [h4, show s ^ 5 = s ^ 3 * s ^ 2 by ring, hs2]
    ring
  rw [hnum]
  field_simp

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H1 := by
  intro x D y0 y1 y2 y3 y4 hx hD hy0 hy1 hy2 hy3 hy4 e0 e1 e2 e3 e4
  by_cases h0 : y0 = 0
  · subst h0
    have hx4 : (0 : ℤ) ≤ (x + 4) ^ 4 := by positivity
    linarith only [hx4]
  have hy0_pos : (0 : ℤ) < y0 := lt_of_le_of_ne hy0 (Ne.symm h0)
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hy0R : (0 : ℝ) < (y0 : ℝ) := by exact_mod_cast hy0_pos
  have he0R : (y0 : ℝ) ^ 2 = (x : ℝ) ^ 2 - (D : ℝ) := by exact_mod_cast e0
  have he1R : (y1 : ℝ) ^ 2 = ((x : ℝ) + 1) ^ 2 - (D : ℝ) := by exact_mod_cast e1
  have he2R : (y2 : ℝ) ^ 2 = ((x : ℝ) + 2) ^ 2 - (D : ℝ) := by exact_mod_cast e2
  have he3R : (y3 : ℝ) ^ 2 = ((x : ℝ) + 3) ^ 2 - (D : ℝ) := by exact_mod_cast e3
  have he4R : (y4 : ℝ) ^ 2 = ((x : ℝ) + 4) ^ 2 - (D : ℝ) := by exact_mod_cast e4
  have hpos_on : ∀ t ∈ Set.Icc (x : ℝ) ((x : ℝ) + 4), 0 < t ^ 2 - (D : ℝ) := by
    intro t ht
    have hxt : (x : ℝ) ≤ t := ht.1
    nlinarith only [he0R, hy0R, hxR, hxt]
  obtain ⟨ξ, hξ, hdiff⟩ := exists_fourth_diff_eq_deriv
    (f0 := fun u => Real.sqrt (u ^ 2 - (D : ℝ)))
    (f1 := fun u => u / Real.sqrt (u ^ 2 - (D : ℝ)))
    (f2 := fun u => -(D : ℝ) / Real.sqrt (u ^ 2 - (D : ℝ)) ^ 3)
    (f3 := fun u => 3 * (D : ℝ) * u / Real.sqrt (u ^ 2 - (D : ℝ)) ^ 5)
    (f4 := fun u => -3 * (D : ℝ) * (4 * u ^ 2 + (D : ℝ)) / Real.sqrt (u ^ 2 - (D : ℝ)) ^ 7)
    (a := (x : ℝ))
    (fun t ht => hasDerivAt_f0 (D : ℝ) t (hpos_on t ht))
    (fun t ht => hasDerivAt_f1 (D : ℝ) t (hpos_on t ht))
    (fun t ht => hasDerivAt_f2 (D : ℝ) t (hpos_on t ht))
    (fun t ht => hasDerivAt_f3 (D : ℝ) t (hpos_on t ht))
  have hf0 : Real.sqrt ((x : ℝ) ^ 2 - (D : ℝ)) = (y0 : ℝ) := by
    rw [← he0R, Real.sqrt_sq (by exact_mod_cast hy0)]
  have hf1 : Real.sqrt (((x : ℝ) + 1) ^ 2 - (D : ℝ)) = (y1 : ℝ) := by
    rw [← he1R, Real.sqrt_sq (by exact_mod_cast hy1)]
  have hf2 : Real.sqrt (((x : ℝ) + 2) ^ 2 - (D : ℝ)) = (y2 : ℝ) := by
    rw [← he2R, Real.sqrt_sq (by exact_mod_cast hy2)]
  have hf3 : Real.sqrt (((x : ℝ) + 3) ^ 2 - (D : ℝ)) = (y3 : ℝ) := by
    rw [← he3R, Real.sqrt_sq (by exact_mod_cast hy3)]
  have hf4 : Real.sqrt (((x : ℝ) + 4) ^ 2 - (D : ℝ)) = (y4 : ℝ) := by
    rw [← he4R, Real.sqrt_sq (by exact_mod_cast hy4)]
  rw [hf0, hf1, hf2, hf3, hf4] at hdiff
  have hξ_pos : 0 < ξ ^ 2 - (D : ℝ) := hpos_on ξ (Set.Ioo_subset_Icc_self hξ)
  have hsξ_pos : 0 < Real.sqrt (ξ ^ 2 - (D : ℝ)) := Real.sqrt_pos.mpr hξ_pos
  have hf4_neg : -3 * (D : ℝ) * (4 * ξ ^ 2 + (D : ℝ)) / Real.sqrt (ξ ^ 2 - (D : ℝ)) ^ 7 < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith only [sq_nonneg ξ, hDR]
    · positivity
  have hz_neg : ((y4 - 4 * y3 + 6 * y2 - 4 * y1 + y0 : ℤ) : ℝ) < 0 := by
    push_cast
    linarith only [hdiff, hf4_neg]
  have hz_int_neg : y4 - 4 * y3 + 6 * y2 - 4 * y1 + y0 < 0 := by exact_mod_cast hz_neg
  have hz_int_le : y4 - 4 * y3 + 6 * y2 - 4 * y1 + y0 ≤ -1 := by omega
  have hz_real_le : ((y4 - 4 * y3 + 6 * y2 - 4 * y1 + y0 : ℤ) : ℝ) ≤ -1 := by
    exact_mod_cast hz_int_le
  have hf4_le : -3 * (D : ℝ) * (4 * ξ ^ 2 + (D : ℝ)) / Real.sqrt (ξ ^ 2 - (D : ℝ)) ^ 7 ≤ -1 := by
    push_cast at hz_real_le
    linarith only [hdiff, hz_real_le]
  have hs7_le : Real.sqrt (ξ ^ 2 - (D : ℝ)) ^ 7 ≤ 3 * (D : ℝ) * (4 * ξ ^ 2 + (D : ℝ)) := by
    have hpow_pos : 0 < Real.sqrt (ξ ^ 2 - (D : ℝ)) ^ 7 := by positivity
    have hmul := (div_le_iff₀ hpow_pos).mp hf4_le
    linarith only [hmul]
  have hy0_le_s : (y0 : ℝ) ≤ Real.sqrt (ξ ^ 2 - (D : ℝ)) := by
    rw [← hf0]
    apply Real.sqrt_le_sqrt
    nlinarith only [hξ.1, hxR]
  have hy07_le : (y0 : ℝ) ^ 7 ≤ Real.sqrt (ξ ^ 2 - (D : ℝ)) ^ 7 :=
    pow_le_pow_left₀ hy0R.le hy0_le_s 7
  have hD_le : (D : ℝ) ≤ ((x : ℝ) + 4) ^ 2 := by
    nlinarith only [he0R, hxR, sq_nonneg (y0 : ℝ)]
  have hξ2_le : ξ ^ 2 ≤ ((x : ℝ) + 4) ^ 2 := by
    nlinarith only [hξ.1, hξ.2, hxR]
  have hrhs_le : 3 * (D : ℝ) * (4 * ξ ^ 2 + (D : ℝ)) ≤ 15 * ((x : ℝ) + 4) ^ 4 := by
    have h1 : 4 * ξ ^ 2 + (D : ℝ) ≤ 5 * ((x : ℝ) + 4) ^ 2 := by linarith only [hξ2_le, hD_le]
    have h2 : 0 ≤ 4 * ξ ^ 2 + (D : ℝ) := by positivity
    have h3 : 3 * (D : ℝ) * (4 * ξ ^ 2 + (D : ℝ)) ≤
        3 * ((x : ℝ) + 4) ^ 2 * (5 * ((x : ℝ) + 4) ^ 2) :=
      mul_le_mul (by linarith only [hD_le]) h1 h2 (by positivity)
    have h4 : 3 * ((x : ℝ) + 4) ^ 2 * (5 * ((x : ℝ) + 4) ^ 2) = 15 * ((x : ℝ) + 4) ^ 4 := by ring
    linarith only [h3, h4]
  have hfinalR : ((y0 ^ 7 : ℤ) : ℝ) ≤ ((15 * (x + 4) ^ 4 : ℤ) : ℝ) := by
    push_cast
    exact (hy07_le.trans hs7_le).trans hrhs_le
  exact_mod_cast hfinalR
