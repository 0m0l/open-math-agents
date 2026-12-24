import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H2.R1.H3`

Verifies the adaptive 4-zone fixed-point Euler-Maclaurin-4 boundary certificate on
`[13/20, 2] × [-40, 40]` by kernel reduction (`decide +kernel`) and proves soundness:
any four functions `L : Fin 4 → ℂ → ℂ` and regularised `g : ℂ → ℂ` satisfying the EM4
properties are zero-free on `[13/20, 2] × [-40, 40]`, satisfy the left-edge vertical
integral bound `≤ 1.47 * 4π`, and satisfy `‖L'_k / L_k‖ ≤ 10` on the top edge `Im(s) = 40`.
-/


open scoped Real ComplexConjugate
open MeasureTheory Complex

namespace B5Step4C

-- ## 1. Rectangle boundary integrals and Cauchy pole formula

noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  ((∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I))) +
  I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectIntegral f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
    (by simpa [Complex.add_re, Complex.add_im] using hf)
  simpa [rectIntegral, Complex.add_re, Complex.add_im, smul_eq_mul] using h

lemma rectIntegral_const_mul (k : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectIntegral (fun z => k * f z) a b c d = k * rectIntegral f a b c d := by
  unfold rectIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_split_x {f : ℂ → ℂ} {a m b c d : ℝ}
    (hfc : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume a m)
    (hfc2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * I)) volume m b)
    (hfd : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume a m)
    (hfd2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume m b) :
    rectIntegral f a b c d = rectIntegral f a m c d + rectIntegral f m b c d := by
  unfold rectIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hfc hfc2,
      ← intervalIntegral.integral_add_adjacent_intervals hfd hfd2]
  ring

lemma rectIntegral_split_y {f : ℂ → ℂ} {a b c m d : ℝ}
    (hfb : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume c m)
    (hfb2 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume m d)
    (hfa : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume c m)
    (hfa2 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume m d) :
    rectIntegral f a b c d = rectIntegral f a b c m + rectIntegral f a b m d := by
  unfold rectIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hfb hfb2,
      ← intervalIntegral.integral_add_adjacent_intervals hfa hfa2]
  ring

lemma rectIntegral_shift_inv (z0 : ℂ) (ε : ℝ) :
    rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) (z0.im - ε) (z0.im + ε) =
    rectIntegral (fun w : ℂ => w⁻¹) (-ε) ε (-ε) ε := by
  unfold rectIntegral
  have h1 : ∀ y : ℝ, ∫ x in (z0.re - ε)..(z0.re + ε), (((x : ℂ) + ((z0.im + y : ℝ) : ℂ) * I) - z0)⁻¹ =
      ∫ u in (-ε)..ε, ((u : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro y
    have hc := intervalIntegral.integral_comp_add_right
      (f := fun x : ℝ => (((x : ℂ) + ((z0.im + y : ℝ) : ℂ) * I) - z0)⁻¹) (a := -ε) (b := ε) z0.re
    rw [show -ε + z0.re = z0.re - ε by ring, show ε + z0.re = z0.re + ε by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    apply Complex.ext
    · simp
    · simp
  have h2 : ∀ x : ℝ, ∫ y in (z0.im - ε)..(z0.im + ε), ((((z0.re + x : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹ =
      ∫ v in (-ε)..ε, ((x : ℂ) + (v : ℂ) * I)⁻¹ := by
    intro x
    have hc := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => ((((z0.re + x : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹) (a := -ε) (b := ε) z0.im
    rw [show -ε + z0.im = z0.im - ε by ring, show ε + z0.im = z0.im + ε by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 1
    apply Complex.ext
    · simp
    · simp
  have h1b : ∫ x in (z0.re - ε)..(z0.re + ε), (((x : ℂ) + ((z0.im - ε : ℝ) : ℂ) * I) - z0)⁻¹ =
      ∫ u in (-ε)..ε, ((u : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹ := by
    simpa [sub_eq_add_neg] using h1 (-ε)
  have h2l : ∫ y in (z0.im - ε)..(z0.im + ε), ((((z0.re - ε : ℝ) : ℂ) + (y : ℂ) * I) - z0)⁻¹ =
      ∫ v in (-ε)..ε, (((-ε : ℝ) : ℂ) + (v : ℂ) * I)⁻¹ := by
    simpa [sub_eq_add_neg] using h2 (-ε)
  rw [h1b, h1 ε, h2 ε, h2l]

lemma rectIntegral_inv_square {ε : ℝ} (hε : 0 < ε) :
    rectIntegral (fun w : ℂ => w⁻¹) (-ε) ε (-ε) ε = 2 * (Real.pi : ℂ) * I := by
  unfold rectIntegral
  have hcont_h : ∀ (s : ℝ), s ≠ 0 → ContinuousOn (fun x : ℝ => (((x : ℂ) + (s : ℂ) * I)⁻¹)) (Set.uIcc (-ε) ε) := by
    intro s hs x _
    refine ContinuousAt.continuousWithinAt ((ContinuousAt.inv₀ (by fun_prop) ?_))
    intro h0; have := congrArg Complex.im h0; simp at this; exact hs this
  have hcont_v : ∀ (s : ℝ), s ≠ 0 → ContinuousOn (fun y : ℝ => (((s : ℂ) + (y : ℂ) * I)⁻¹)) (Set.uIcc (-ε) ε) := by
    intro s hs y _
    refine ContinuousAt.continuousWithinAt ((ContinuousAt.inv₀ (by fun_prop) ?_))
    intro h0; have := congrArg Complex.re h0; simp at this; exact hs this
  have hhoriz : (∫ x in (-ε)..ε, (((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹)) -
      (∫ x in (-ε)..ε, (((x : ℂ) + (ε : ℂ) * I)⁻¹)) =
      2 * I * ∫ x in (-ε)..ε, ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (hcont_h (-ε) (by linarith)).intervalIntegrable
      (hcont_h ε hε.ne').intervalIntegrable, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
    have h1 : (x : ℂ) - (ε : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h2 : (x : ℂ) + (ε : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have h3 : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      have : ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast at this; exact this
    have hrew : (x : ℂ) + ((-ε : ℝ) : ℂ) * I = (x : ℂ) - (ε : ℂ) * I := by push_cast; ring
    have hprod : ((x : ℂ) - (ε : ℂ) * I) * ((x : ℂ) + (ε : ℂ) * I) = (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 := by
      linear_combination -(ε : ℂ) ^ 2 * I_sq
    rw [hrew, inv_sub_inv h1 h2, hprod]
    push_cast; field_simp [h3]; ring
  have hvert : I * (∫ y in (-ε)..ε, (((ε : ℂ) + (y : ℂ) * I)⁻¹)) -
      I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) =
      2 * I * ∫ y in (-ε)..ε, ((ε / (y ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont_v ε hε.ne').intervalIntegrable
      (hcont_v (-ε) (by linarith)).intervalIntegrable, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hpos : 0 < y ^ 2 + ε ^ 2 := by positivity
    have h1 : (ε : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : -(ε : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h3 : (y : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      have : ((y ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast at this; exact this
    have hrew : ((-ε : ℝ) : ℂ) + (y : ℂ) * I = -(ε : ℂ) + (y : ℂ) * I := by push_cast; ring
    have hprod : ((ε : ℂ) + (y : ℂ) * I) * (-(ε : ℂ) + (y : ℂ) * I) = -((y : ℂ) ^ 2 + (ε : ℂ) ^ 2) := by
      linear_combination (y : ℂ) ^ 2 * I_sq
    rw [hrew, inv_sub_inv h1 h2, hprod]
    push_cast; field_simp [h3]; ring
  have harctan : ∫ x in (-ε)..ε, (ε / (x ^ 2 + ε ^ 2)) = Real.pi / 2 := by
    have hd : ∀ x ∈ Set.uIcc (-ε) ε,
        HasDerivAt (fun u : ℝ => Real.arctan (u / ε)) (ε / (x ^ 2 + ε ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => u / ε) (1 / ε) x := by
        simpa using (hasDerivAt_id x).div_const ε
      have h2 := (Real.hasDerivAt_arctan (x / ε)).comp x h1
      have hpos : 0 < x ^ 2 + ε ^ 2 := by positivity
      have heq : 1 / (1 + (x / ε) ^ 2) * (1 / ε) = ε / (x ^ 2 + ε ^ 2) := by
        field_simp [hε.ne', hpos.ne']; ring
      rwa [heq] at h2
    have hc : ContinuousOn (fun x : ℝ => ε / (x ^ 2 + ε ^ 2)) (Set.uIcc (-ε) ε) := by
      intro x _
      exact (ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    rw [div_self hε.ne', neg_div, div_self hε.ne', Real.arctan_neg, Real.arctan_one]
    ring
  have hofReal : ∫ x in (-ε)..ε, ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, harctan]
  calc (((∫ x in (-ε)..ε, ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹) -
          (∫ x in (-ε)..ε, ((x : ℂ) + (ε : ℂ) * I)⁻¹)) +
          I * (∫ y in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹)) -
          I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹)
      = ((∫ x in (-ε)..ε, ((x : ℂ) + ((-ε : ℝ) : ℂ) * I)⁻¹) -
          (∫ x in (-ε)..ε, ((x : ℂ) + (ε : ℂ) * I)⁻¹)) +
          (I * (∫ y in (-ε)..ε, ((ε : ℂ) + (y : ℂ) * I)⁻¹) -
          I * (∫ y in (-ε)..ε, (((-ε : ℝ) : ℂ) + (y : ℂ) * I)⁻¹)) := by ring
    _ = 2 * I * ((Real.pi / 2 : ℝ) : ℂ) + 2 * I * ((Real.pi / 2 : ℝ) : ℂ) := by
        rw [hhoriz, hvert, hofReal]
    _ = 2 * (Real.pi : ℂ) * I := by push_cast; ring

lemma rectIntegral_inv_sub {a b c d : ℝ} {z0 : ℂ}
    (hx1 : a < z0.re) (hx2 : z0.re < b) (hy1 : c < z0.im) (hy2 : z0.im < d) :
    rectIntegral (fun z : ℂ => (z - z0)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  obtain ⟨ε, hε, hxL, hxR, hyB, hyT⟩ :
      ∃ ε : ℝ, 0 < ε ∧ a < z0.re - ε ∧ z0.re + ε < b ∧ c < z0.im - ε ∧ z0.im + ε < d := by
    refine ⟨min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : 0 < min (z0.re - a) (b - z0.re) := lt_min (by linarith) (by linarith)
      have h2 : 0 < min (z0.im - c) (d - z0.im) := lt_min (by linarith) (by linarith)
      have h3 := lt_min h1 h2; linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ z0.re - a :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ b - z0.re :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ z0.im - c :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · have : min (min (z0.re - a) (b - z0.re)) (min (z0.im - c) (d - z0.im)) ≤ d - z0.im :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  have hdiff_avoid : ∀ x1 x2 y1 y2 : ℝ, z0 ∉ Set.uIcc x1 x2 ×ℂ Set.uIcc y1 y2 →
      rectIntegral (fun z : ℂ => (z - z0)⁻¹) x1 x2 y1 y2 = 0 := by
    intro x1 x2 y1 y2 hnot
    refine rectIntegral_eq_zero_of_differentiableOn fun z hz => ?_
    have hne : z - z0 ≠ 0 := sub_ne_zero.mpr (fun h => hnot (h ▸ hz))
    exact ((differentiableAt_id.sub (differentiableAt_const z0)).inv hne).differentiableWithinAt
  have hint_h : ∀ y : ℝ, y ≠ z0.im → ∀ x1 x2 : ℝ,
      IntervalIntegrable (fun x : ℝ => (((x : ℂ) + (y : ℂ) * I) - z0)⁻¹) volume x1 x2 := by
    intro y hy x1 x2
    refine ContinuousOn.intervalIntegrable fun x _ => ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_
    have := congrArg Complex.im h0; simp at this; exact hy (by linarith)
  have hint_v : ∀ x : ℝ, x ≠ z0.re → ∀ y1 y2 : ℝ,
      IntervalIntegrable (fun y : ℝ => (((x : ℂ) + (y : ℂ) * I) - z0)⁻¹) volume y1 y2 := by
    intro x hx y1 y2
    refine ContinuousOn.intervalIntegrable fun y _ => ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_
    have := congrArg Complex.re h0; simp at this; exact hx (by linarith)
  have hleft : rectIntegral (fun z : ℂ => (z - z0)⁻¹) a (z0.re - ε) c d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have hre := hm.1; rw [Set.uIcc_of_le hxL.le] at hre; linarith [hre.2])
  have hright : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re + ε) b c d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have hre := hm.1; rw [Set.uIcc_of_le hxR.le] at hre; linarith [hre.1])
  have hbot : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) c (z0.im - ε) = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have him := hm.2; rw [Set.uIcc_of_le hyB.le] at him; linarith [him.2])
  have htop : rectIntegral (fun z : ℂ => (z - z0)⁻¹) (z0.re - ε) (z0.re + ε) (z0.im + ε) d = 0 :=
    hdiff_avoid _ _ _ _ (fun hm => by
      have him := hm.2; rw [Set.uIcc_of_le hyT.le] at him; linarith [him.1])
  have hs1 := rectIntegral_split_x (f := fun z : ℂ => (z - z0)⁻¹) (a := a) (m := z0.re - ε) (b := b)
    (c := c) (d := d) (hint_h c (by linarith) _ _) (hint_h c (by linarith) _ _)
    (hint_h d (by linarith) _ _) (hint_h d (by linarith) _ _)
  have hs2 := rectIntegral_split_x (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (m := z0.re + ε) (b := b)
    (c := c) (d := d) (hint_h c (by linarith) _ _) (hint_h c (by linarith) _ _)
    (hint_h d (by linarith) _ _) (hint_h d (by linarith) _ _)
  have hs3 := rectIntegral_split_y (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (b := z0.re + ε)
    (c := c) (m := z0.im - ε) (d := d) (hint_v (z0.re + ε) (by linarith) _ _)
    (hint_v (z0.re + ε) (by linarith) _ _) (hint_v (z0.re - ε) (by linarith) _ _)
    (hint_v (z0.re - ε) (by linarith) _ _)
  have hs4 := rectIntegral_split_y (f := fun z : ℂ => (z - z0)⁻¹) (a := z0.re - ε) (b := z0.re + ε)
    (c := z0.im - ε) (m := z0.im + ε) (d := d) (hint_v (z0.re + ε) (by linarith) _ _)
    (hint_v (z0.re + ε) (by linarith) _ _) (hint_v (z0.re - ε) (by linarith) _ _)
    (hint_v (z0.re - ε) (by linarith) _ _)
  rw [hs1, hleft, zero_add, hs2, hright, add_zero, hs3, hbot, zero_add, hs4, htop, add_zero,
      rectIntegral_shift_inv z0 ε, rectIntegral_inv_square hε]

-- ## 2. Zero-factoring and Argument Principle for rectangles

lemma factor_zero_dslope {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {z0 : ℂ} (hz0 : z0 ∈ U) (hnot : ¬ ∀ᶠ z in nhds z0, f z = 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g U ∧ g z0 ≠ 0 ∧
      ∀ z ∈ U, f z = (z - z0) ^ m * g z := by
  have hind : ∀ (k : ℕ) (F : ℂ → ℂ), DifferentiableOn ℂ F U →
      (∀ j < k, iteratedDeriv j F z0 = 0) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
        (∀ z ∈ U, F z = (z - z0) ^ k * G z) ∧
        iteratedDeriv k F z0 = (k.factorial : ℂ) * G z0 := by
    intro k
    induction k with
    | zero =>
      intro F hF _
      exact ⟨F, hF, fun z _ => by simp, by simp⟩
    | succ k ih =>
      intro F hF hzero
      have hFz0 : F z0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ k)
      set F1 := dslope F z0
      have hF1_diff : DifferentiableOn ℂ F1 U := (differentiableOn_dslope (hU.mem_nhds hz0)).mpr hF
      have hF_eq : ∀ z, F z = (z - z0) * F1 z := fun z => by
        have := sub_smul_dslope F z0 z
        simp only [smul_eq_mul, hFz0, sub_zero] at this
        exact this.symm
      have hleib : ∀ j : ℕ, iteratedDeriv (j + 1) F z0 = ((j + 1 : ℕ) : ℂ) * iteratedDeriv j F1 z0 := by
        intro j
        have hF_fun : F = (fun z : ℂ => z - z0) * F1 := funext hF_eq
        rw [hF_fun]
        have han1 : AnalyticAt ℂ (fun z : ℂ => z - z0) z0 :=
          (differentiable_id.sub (differentiable_const z0)).analyticAt z0
        have han2 : AnalyticAt ℂ F1 z0 := (hF1_diff.analyticOnNhd hU) z0 hz0
        rw [iteratedDeriv_mul (han1.contDiffAt.of_le le_top) (han2.contDiffAt.of_le le_top)]
        have hlin_d : ∀ i : ℕ, iteratedDeriv i (fun z : ℂ => z - z0) z0 = if i = 1 then 1 else 0 := by
          intro i
          cases i with
          | zero => simp
          | succ i =>
            cases i with
            | zero =>
              simp only [iteratedDeriv_succ, iteratedDeriv_zero, ite_true]
              exact ((hasDerivAt_id z0).sub_const z0).deriv
            | succ i =>
              rw [if_neg (by omega)]
              have hd1 : deriv (fun z : ℂ => z - z0) = fun _ => (1 : ℂ) := by
                ext z; exact ((hasDerivAt_id z).sub_const z0).deriv
              rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', deriv_const']
              exact iteratedDeriv_const_zero
        rw [Finset.sum_eq_single 1]
        · simp [hlin_d 1]
        · intro i _ hi; simp [hlin_d i, hi]
        · intro h1; exfalso; apply h1; simp
      have hF1_zero : ∀ j < k, iteratedDeriv j F1 z0 = 0 := by
        intro j hj
        have h1 := hzero (j + 1) (by omega)
        rw [hleib j] at h1
        exact mul_left_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero j) : ((j + 1 : ℕ) : ℂ) ≠ 0)
          (by simpa using h1)
      obtain ⟨G, hG_diff, hG_eq, hG_id⟩ := ih F1 hF1_diff hF1_zero
      refine ⟨G, hG_diff, fun z hz => ?_, ?_⟩
      · rw [hF_eq z, hG_eq z hz, pow_succ']; ring
      · rw [hleib k, hG_id, Nat.factorial_succ]; push_cast; ring
  have hex_deriv : ∃ n : ℕ, iteratedDeriv n f z0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have han : AnalyticAt ℂ f z0 := (hf.analyticOnNhd hU) z0 hz0
    obtain ⟨p, r, hr⟩ := han
    have hcoeff : ∀ n : ℕ, p n (fun _ => 1) = 0 := by
      by_contra hne
      push Not at hne
      classical
      set m := Nat.find hne
      have hm_ne : p m (fun _ => 1) ≠ 0 := Nat.find_spec hne
      have hm_lt : ∀ j < m, p j (fun _ => 1) = 0 := fun j hj => by
        by_contra h; exact Nat.find_min hne hj h
      obtain ⟨G, hG_diff, hG_eq, _⟩ := hind (m + 1) f hf (fun j _ => hall j)
      -- Pick ρ > 0 with ρ < r and ball z0 ρ ⊆ U
      obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU z0 hz0
      obtain ⟨ρ, hρ_pos, hρ_lt_r, hρ_le_δ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (ENNReal.ofReal ρ) < r ∧ ρ ≤ δ := by
        rcases eq_or_ne r ⊤ with rfl | hrtop
        · exact ⟨δ / 2, by linarith, ENNReal.ofReal_lt_top, by linarith⟩
        · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.r_pos.ne' hrtop
          set ρ0 : ℝ := min (r.toReal / 2) (δ / 2)
          refine ⟨ρ0, lt_min (by linarith) (by linarith), ?_, le_trans (min_le_right _ _) (by linarith)⟩
          have h1 : ρ0 < r.toReal := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          rw [← ENNReal.ofReal_toReal hrtop]
          exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr h1
      -- Pick ρ2 = ρ/2 < ρ; since series converges at z0 + ρ, terms are bounded at ρ, hence summable at ρ/2!
      set ρ2 : ℝ := ρ / 2
      have hρ2_pos : 0 < ρ2 := by dsimp [ρ2]; linarith
      have hρ2_lt_ρ : ρ2 < ρ := by dsimp [ρ2]; linarith
      have hρ2_lt_r : ENNReal.ofReal ρ2 < r :=
        lt_trans ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hρ2_lt_ρ) hρ_lt_r
      have hρ2_le_δ : ρ2 ≤ δ := by linarith
      have hsumm_ρ2 : Summable (fun n : ℕ => ‖p n (fun _ => 1)‖ * ρ2 ^ n) := by
        have hmem_ρ : z0 + (ρ : ℂ) ∈ Metric.eball z0 r := by
          rw [Metric.mem_eball, edist_dist, Complex.dist_eq]
          simpa [abs_of_pos hρ_pos] using hρ_lt_r
        have hsum_ρ := (hr.hasSum_sub hmem_ρ).summable
        have ht0 : Filter.Tendsto (fun n : ℕ => ‖p n (fun _ => 1)‖ * ρ ^ n) Filter.atTop (nhds 0) := by
          have h := hsum_ρ.tendsto_cofinite_zero.norm
          rw [Nat.cofinite_eq_atTop, norm_zero] at h
          refine h.congr fun n => ?_
          have h1 : (fun _ : Fin n => z0 + (ρ : ℂ) - z0) = fun _ : Fin n => (ρ : ℂ) • (1 : ℂ) := by ext _; simp
          rw [h1, (p n).map_smul_univ]; simp [smul_eq_mul, abs_of_pos hρ_pos, mul_comm]
        obtain ⟨B, hB⟩ := (ht0.bddAbove_range)
        have hgeom : Summable (fun n : ℕ => max B 1 * ((1 / 2 : ℝ) ^ n)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        refine hgeom.of_nonneg_of_le (fun n => by positivity) fun n => ?_
        have hBn : ‖p n (fun _ => 1)‖ * ρ ^ n ≤ max B 1 :=
          le_trans (hB ⟨n, rfl⟩) (le_max_left B 1)
        have hpow : ρ2 ^ n = ρ ^ n * (1 / 2 : ℝ) ^ n := by
          dsimp [ρ2]; rw [div_eq_mul_inv, mul_pow]; norm_num
        rw [hpow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hBn (by positivity)
      set C : ℝ := ∑' k : ℕ, ‖p (m + 1 + k) (fun _ => 1)‖ * ρ2 ^ k
      have hG_cont : ContinuousAt G z0 := (hG_diff.continuousOn.continuousAt (hU.mem_nhds hz0))
      have hlim_G : Filter.Tendsto (fun t : ℝ => (t : ℂ) * G (z0 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Filter.Tendsto (fun t : ℝ => G (z0 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G z0)) := by
          have hc : Filter.Tendsto (fun t : ℝ => z0 + (t : ℂ)) (nhds 0) (nhds z0) := by
            have h := (show Continuous (fun t : ℝ => z0 + (t : ℂ)) by fun_prop).continuousAt (x := (0 : ℝ))
            simpa using h.tendsto
          exact (hG_cont.tendsto.comp hc).mono_left nhdsWithin_le_nhds
        simpa using h1.mul h2
      have hlim_P : Filter.Tendsto (fun t : ℝ => (t : ℂ) * G (z0 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (p m (fun _ => 1))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hbound_small : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t ∧ t < ρ2 ∧ t * C < ε := by
          have h1 : Set.Ioo (0 : ℝ) (min ρ2 (ε / (C + 1))) ∈ nhdsWithin 0 (Set.Ioi 0) :=
            Ioo_mem_nhdsGT (lt_min hρ2_pos (by
              have hC0 : 0 ≤ C := tsum_nonneg fun k => by positivity
              positivity))
          filter_upwards [h1] with t ht
          have hC0 : 0 ≤ C := tsum_nonneg fun k => by positivity
          have htρ : t < ρ2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
          have htε : t < ε / (C + 1) := lt_of_lt_of_le ht.2 (min_le_right _ _)
          have htC : t * C < ε := by
            have hlt : t * (C + 1) < ε := (lt_div_iff₀ (by linarith)).mp htε
            nlinarith [ht.1]
          exact ⟨ht.1, htρ, htC⟩
        filter_upwards [hbound_small] with t ⟨ht0, htρ, htC⟩
        have hzU : z0 + (t : ℂ) ∈ U := hδU (by
          rw [Metric.mem_ball, Complex.dist_eq]; simp [abs_of_pos ht0]; linarith)
        have hzeb : z0 + (t : ℂ) ∈ Metric.eball z0 r := by
          rw [Metric.mem_eball, edist_dist, Complex.dist_eq]
          simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hρ2_pos).mpr htρ) hρ2_lt_r
        have hsum_f := hr.hasSum_sub hzeb
        have hterm_eq : ∀ n : ℕ, p n (fun _ => z0 + (t : ℂ) - z0) = p n (fun _ => 1) * (t : ℂ) ^ n := fun n => by
          have h1 : (fun _ : Fin n => z0 + (t : ℂ) - z0) = fun _ : Fin n => (t : ℂ) • (1 : ℂ) := by ext _; simp
          rw [h1, (p n).map_smul_univ]; simp [smul_eq_mul, mul_comm]
        simp_rw [hterm_eq] at hsum_f
        have hf_eq : f (z0 + (t : ℂ)) = (t : ℂ) ^ (m + 1) * G (z0 + (t : ℂ)) := by
          simpa using hG_eq (z0 + (t : ℂ)) hzU
        have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
        have hdiv : (t : ℂ) * G (z0 + (t : ℂ)) =
            p m (fun _ => 1) + (t : ℂ) * ∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k := by
          have hshift := (hasSum_nat_add_iff' (m + 1)).mpr hsum_f
          have hfirst : ∑ i ∈ Finset.range (m + 1), p i (fun _ => 1) * (t : ℂ) ^ i =
              p m (fun _ => 1) * (t : ℂ) ^ m := by
            rw [Finset.sum_eq_single m]
            · intro i hi him
              have hlt : i < m := by simp only [Finset.mem_range] at hi; omega
              simp [hm_lt i hlt]
            · intro hm_not; exfalso; apply hm_not; simp
          rw [hfirst] at hshift
          have htsum_eq : ∑' k : ℕ, p (k + (m + 1)) (fun _ => 1) * (t : ℂ) ^ (k + (m + 1)) =
              f (z0 + (t : ℂ)) - p m (fun _ => 1) * (t : ℂ) ^ m := hshift.tsum_eq
          have hfac : ∑' k : ℕ, p (k + (m + 1)) (fun _ => 1) * (t : ℂ) ^ (k + (m + 1)) =
              (t : ℂ) ^ (m + 1) * ∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k := by
            rw [← tsum_mul_left]
            refine tsum_congr fun k => ?_
            rw [show k + (m + 1) = m + 1 + k by omega, pow_add]; ring
          rw [hfac, hf_eq] at htsum_eq
          have hm_ne_pow : (t : ℂ) ^ m ≠ 0 := pow_ne_zero m ht_ne
          apply mul_right_cancel₀ hm_ne_pow
          rw [pow_succ] at htsum_eq
          linear_combination -htsum_eq
        rw [Complex.dist_eq, hdiv, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        have hsumm_k : Summable (fun k : ℕ => ‖p (m + 1 + k) (fun _ => 1)‖ * ρ2 ^ k) := by
          have h1 := (summable_nat_add_iff (m + 1)).mpr hsumm_ρ2
          have h2 : Summable (fun k : ℕ => ‖p (k + (m + 1)) (fun _ => 1)‖ * ρ2 ^ (k + (m + 1)) / ρ2 ^ (m + 1)) :=
            h1.div_const (ρ2 ^ (m + 1))
          refine h2.congr fun k => ?_
          rw [show k + (m + 1) = m + 1 + k by omega, pow_add]
          field_simp [(pow_pos hρ2_pos (m + 1)).ne']
        have htsum_le : ‖∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k‖ ≤ C := by
          have hle1 : ‖∑' k : ℕ, p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k‖ ≤
              ∑' k : ℕ, ‖p (m + 1 + k) (fun _ => 1) * (t : ℂ) ^ k‖ :=
            norm_tsum_le_tsum_norm (hsumm_k.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htρ.le k) (norm_nonneg _))
          refine le_trans hle1 (Summable.tsum_le_tsum ?_ ?_ hsumm_k)
          · intro k
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htρ.le k) (norm_nonneg _)
          · exact hsumm_k.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htρ.le k) (norm_nonneg _)
        nlinarith [ht0]
      exact hm_ne (tendsto_nhds_unique hlim_P hlim_G)
    apply hnot
    filter_upwards [Metric.eball_mem_nhds z0 hr.r_pos] with z hz
    have hsum := hr.hasSum_sub hz
    have h0 : (fun n => p n (fun _ => z - z0)) = 0 := funext fun n => by
      have h1 : (fun _ : Fin n => (z - z0) • (1 : ℂ)) = (fun _ : Fin n => z - z0) := by ext _; simp
      rw [← h1, (p n).map_smul_univ]; simp [hcoeff n]
    rw [h0] at hsum
    exact hsum.unique hasSum_zero
  classical
  set m := Nat.find hex_deriv
  have hzero_m : ∀ j < m, iteratedDeriv j f z0 = 0 := fun j hj => by
    by_contra hne; exact Nat.find_min hex_deriv hj hne
  obtain ⟨g, hg_diff, hg_eq, hg_id⟩ := hind m f hf hzero_m
  have hgz0_ne : g z0 ≠ 0 := by
    intro hg0
    have hm_ne : iteratedDeriv m f z0 ≠ 0 := Nat.find_spec hex_deriv
    rw [hg_id, hg0, mul_zero] at hm_ne
    exact hm_ne rfl
  exact ⟨m, g, hg_diff, hgz0_ne, hg_eq⟩

theorem argument_principle_zero_free {U : Set ℂ} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hsub : Set.Icc a b ×ℂ Set.Icc c d ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hbdry : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc c d,
      (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) → f z ≠ 0)
    (hwind : (rectIntegral (fun z => deriv f z / f z) a b c d).im = 0) :
    ∀ z ∈ Set.Icc a b ×ℂ Set.Icc c d, f z ≠ 0 := by
  set R : Set ℂ := Set.Icc a b ×ℂ Set.Icc c d
  have hR_compact : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have han : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hnot_zero : ∀ z0 ∈ U, ¬ ∀ᶠ z in nhds z0, f z = 0 := by
    intro z0 hz0 h0
    have heq := han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
      hU_conn hz0 h0
    have hcorner : ((a : ℂ) + (c : ℂ) * I) ∈ R := by
      simp [R, Complex.mem_reProdIm, hab.le, hcd.le]
    exact hbdry _ hcorner (Or.inl (by simp)) (heq (hsub hcorner))
  set Z : Set ℂ := {z ∈ R | f z = 0}
  have hZ_fin : Z.Finite := by
    by_contra hinf
    have hclosed : IsClosed Z :=
      (hf.continuousOn.mono hsub).preimage_isClosed_of_isClosed hR_compact.isClosed isClosed_singleton
    have hcomp : IsCompact Z := hR_compact.of_isClosed_subset hclosed (fun z hz => hz.1)
    obtain ⟨z0, hz0_mem, hz0_acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hcomp Set.Subset.rfl
    rcases (han z0 (hsub hz0_mem.1)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact hnot_zero z0 (hsub hz0_mem.1) h0
    · rw [accPt_iff_frequently] at hz0_acc
      have hfreq : ∃ᶠ z in nhdsWithin z0 {z0}ᶜ, z ∈ Z :=
        frequently_nhdsWithin_iff.mpr (hz0_acc.mono fun y hy => ⟨hy.2, hy.1⟩)
      have hcontra := hfreq.and_eventually hne
      obtain ⟨z, hzZ, hzne⟩ := hcontra.exists
      exact hzne hzZ.2
  classical
  have hfactor : ∀ (S : Finset ℂ) (F : ℂ → ℂ),
      (∀ z ∈ S, z ∈ U) → DifferentiableOn ℂ F U →
      (∀ z0 ∈ U, ¬ ∀ᶠ z in nhds z0, F z = 0) →
      (∀ z ∈ S, F z = 0) →
      ∃ (m : ℂ → ℕ) (H : ℂ → ℂ),
        DifferentiableOn ℂ H U ∧
        (∀ z ∈ S, 1 ≤ m z) ∧
        (∀ z ∈ S, H z ≠ 0) ∧
        (∀ z ∈ U, F z = (∏ w ∈ S, (z - w) ^ m w) * H z) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro F _ hF _ _
      exact ⟨fun _ => 0, F, hF, by simp, by simp, fun z _ => by simp⟩
    | @insert w S hw_not ih =>
      intro F hSU hF hF_nz hF_zero
      have hwU : w ∈ U := hSU w (Finset.mem_insert_self w S)
      obtain ⟨mw, F1, hF1_diff, hF1_w, hF_eq⟩ := factor_zero_dslope hU hF hwU (hF_nz w hwU)
      have hmw_ge1 : 1 ≤ mw := by
        by_contra h0
        have hmw0 : mw = 0 := by omega
        have := hF_eq w hwU
        rw [hmw0, pow_zero, one_mul, hF_zero w (Finset.mem_insert_self w S)] at this
        exact hF1_w this.symm
      have hF1_nz : ∀ z0 ∈ U, ¬ ∀ᶠ z in nhds z0, F1 z = 0 := by
        intro z0 hz0 h0
        apply hF_nz z0 hz0
        filter_upwards [h0, hU.mem_nhds hz0] with z hz hzU
        rw [hF_eq z hzU, hz, mul_zero]
      have hF1_zeroS : ∀ z ∈ S, F1 z = 0 := by
        intro z hz
        have hzw : z ≠ w := fun h => hw_not (h ▸ hz)
        have hzU : z ∈ U := hSU z (Finset.mem_insert_of_mem hz)
        have h1 := hF_eq z hzU
        rw [hF_zero z (Finset.mem_insert_of_mem hz)] at h1
        exact mul_left_cancel₀ (pow_ne_zero mw (sub_ne_zero.mpr hzw)) (by simpa using h1.symm)
      obtain ⟨mS, H, hH_diff, hmS_ge1, hH_neS, hF1_prod⟩ :=
        ih F1 (fun z hz => hSU z (Finset.mem_insert_of_mem hz)) hF1_diff hF1_nz hF1_zeroS
      have hH_w : H w ≠ 0 := by
        intro h0
        have := hF1_prod w hwU
        rw [h0, mul_zero] at this
        exact hF1_w this
      refine ⟨fun x => if x = w then mw else mS x, H, hH_diff, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · simp [hmw_ge1]
        · have hzw : z ≠ w := fun h => hw_not (h ▸ hzS)
          simp [hzw, hmS_ge1 z hzS]
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact hH_w
        · exact hH_neS z hzS
      · intro z hzU
        rw [Finset.prod_insert hw_not]
        simp only [ite_true]
        have hprod : ∏ x ∈ S, (z - x) ^ (if x = w then mw else mS x) = ∏ x ∈ S, (z - x) ^ mS x := by
          refine Finset.prod_congr rfl fun x hx => ?_
          have hxw : x ≠ w := fun h => hw_not (h ▸ hx)
          simp [hxw]
        rw [hprod, hF_eq z hzU, hF1_prod z hzU]; ring
  set ZS : Finset ℂ := hZ_fin.toFinset
  obtain ⟨m, H, hH_diff, hm_ge1, hH_neZ, hf_fac⟩ := hfactor ZS f
    (fun z hz => hsub (hZ_fin.mem_toFinset.mp hz).1) hf hnot_zero
    (fun z hz => (hZ_fin.mem_toFinset.mp hz).2)
  have hH_neR : ∀ z ∈ R, H z ≠ 0 := by
    intro z hzR hH0
    have hfz0 : f z = 0 := by rw [hf_fac z (hsub hzR), hH0, mul_zero]
    exact hH_neZ z (hZ_fin.mem_toFinset.mpr ⟨hzR, hfz0⟩) hH0
  have hlog_deriv : ∀ z ∈ R, (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) →
      deriv f z / f z = (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z := by
    intro z hzR hzb
    have hzU : z ∈ U := hsub hzR
    have hfz_ne : f z ≠ 0 := hbdry z hzR hzb
    have hHz_ne : H z ≠ 0 := hH_neR z hzR
    have hprod_ne : (∏ w ∈ ZS, (z - w) ^ m w) ≠ 0 := by
      intro h0; apply hfz_ne; rw [hf_fac z hzU, h0, zero_mul]
    have hzw_ne : ∀ w ∈ ZS, z - w ≠ 0 := fun w hw h0 => by
      have hzw : z = w := sub_eq_zero.mp h0
      rw [hzw] at hfz_ne
      exact hfz_ne (hZ_fin.mem_toFinset.mp hw).2
    have hderiv_prod : HasDerivAt (fun x : ℂ => ∏ w ∈ ZS, (x - w) ^ m w)
        ((∏ w ∈ ZS, (z - w) ^ m w) * ∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) z := by
      have hd_each : ∀ w ∈ ZS, HasDerivAt (fun x : ℂ => (x - w) ^ m w)
          ((m w : ℂ) * (z - w) ^ (m w - 1)) z := fun w _ => by
        have h : HasDerivAt (fun x : ℂ => (x - w) ^ m w) ((m w : ℂ) * (z - w) ^ (m w - 1) * 1) z :=
          ((hasDerivAt_id z).sub_const w).fun_pow (m w)
        simpa only [mul_one] using h
      have hdp := HasDerivAt.finsetProd hd_each
      have hfun_eq : (∏ w ∈ ZS, fun x : ℂ => (x - w) ^ m w) = fun x : ℂ => ∏ w ∈ ZS, (x - w) ^ m w := by
        ext x; simp [Finset.prod_apply]
      rw [hfun_eq] at hdp
      have hval : ∑ w ∈ ZS, (∏ u ∈ ZS.erase w, (z - u) ^ m u) • ((m w : ℂ) * (z - w) ^ (m w - 1)) =
          (∏ w ∈ ZS, (z - w) ^ m w) * ∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hsplit : ∏ u ∈ ZS, (z - u) ^ m u = (z - w) ^ m w * ∏ u ∈ ZS.erase w, (z - u) ^ m u :=
          (Finset.mul_prod_erase ZS (fun u => (z - u) ^ m u) hw).symm
        rw [hsplit, smul_eq_mul]
        have hmw : 1 ≤ m w := hm_ge1 w hw
        have hne := hzw_ne w hw
        have hpow : (z - w) ^ m w * (z - w)⁻¹ = (z - w) ^ (m w - 1) := by
          conv_lhs => rw [show m w = (m w - 1) + 1 by omega, pow_succ]
          field_simp [hne]
        calc (∏ u ∈ ZS.erase w, (z - u) ^ m u) * ((m w : ℂ) * (z - w) ^ (m w - 1))
            = (∏ u ∈ ZS.erase w, (z - u) ^ m u) * ((m w : ℂ) * ((z - w) ^ m w * (z - w)⁻¹)) := by rw [hpow]
          _ = _ := by ring
      rwa [hval] at hdp
    have hHd : HasDerivAt H (deriv H z) z := (hH_diff.differentiableAt (hU.mem_nhds hzU)).hasDerivAt
    have hfd : HasDerivAt f (((∏ w ∈ ZS, (z - w) ^ m w) * ∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) * H z +
        (∏ w ∈ ZS, (z - w) ^ m w) * deriv H z) z := by
      have hmul := hderiv_prod.mul hHd
      exact hmul.congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds hzU] with x hx; exact hf_fac x hx)
    rw [hfd.deriv, hf_fac z hzU]
    field_simp [hprod_ne, hHz_ne]
  have hrect_eq : rectIntegral (fun z => deriv f z / f z) a b c d =
      rectIntegral (fun z => (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z) a b c d := by
    unfold rectIntegral
    have hcb : ∀ x ∈ Set.uIcc a b,
        deriv f ((x : ℂ) + (c : ℂ) * I) / f ((x : ℂ) + (c : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) +
          deriv H ((x : ℂ) + (c : ℂ) * I) / H ((x : ℂ) + (c : ℂ) * I) := fun x hx => by
      rw [Set.uIcc_of_le hab.le] at hx
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hx, hcd.le]) (Or.inr (Or.inr (Or.inl (by simp))))
    have hct : ∀ x ∈ Set.uIcc a b,
        deriv f ((x : ℂ) + (d : ℂ) * I) / f ((x : ℂ) + (d : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) +
          deriv H ((x : ℂ) + (d : ℂ) * I) / H ((x : ℂ) + (d : ℂ) * I) := fun x hx => by
      rw [Set.uIcc_of_le hab.le] at hx
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hx, hcd.le]) (Or.inr (Or.inr (Or.inr (by simp))))
    have hcr : ∀ y ∈ Set.uIcc c d,
        deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) +
          deriv H ((b : ℂ) + (y : ℂ) * I) / H ((b : ℂ) + (y : ℂ) * I) := fun y hy => by
      rw [Set.uIcc_of_le hcd.le] at hy
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hab.le, hy]) (Or.inr (Or.inl (by simp)))
    have hcl : ∀ y ∈ Set.uIcc c d,
        deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I) =
        (∑ w ∈ ZS, (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) +
          deriv H ((a : ℂ) + (y : ℂ) * I) / H ((a : ℂ) + (y : ℂ) * I) := fun y hy => by
      rw [Set.uIcc_of_le hcd.le] at hy
      exact hlog_deriv _ (by simp [R, Complex.mem_reProdIm, hab.le, hy]) (Or.inl (by simp))
    rw [intervalIntegral.integral_congr hcb, intervalIntegral.integral_congr hct,
        intervalIntegral.integral_congr hcr, intervalIntegral.integral_congr hcl]
  have hH_zero : rectIntegral (fun z => deriv H z / H z) a b c d = 0 := by
    refine rectIntegral_eq_zero_of_differentiableOn fun z hz => ?_
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le] at hz
    have hHd : DifferentiableOn ℂ (deriv H) U := hH_diff.deriv hU
    exact ((hHd.differentiableAt (hU.mem_nhds (hsub hz))).div
      (hH_diff.differentiableAt (hU.mem_nhds (hsub hz))) (hH_neR z hz)).differentiableWithinAt
  have hw_int : ∀ w ∈ ZS, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d := by
    intro w hw
    have hwR := (hZ_fin.mem_toFinset.mp hw).1
    have hfw0 := (hZ_fin.mem_toFinset.mp hw).2
    have h1 := hwR.1; have h2 := hwR.2
    refine ⟨lt_of_le_of_ne h1.1 (fun h => hbdry w hwR (Or.inl h.symm) hfw0),
            lt_of_le_of_ne h1.2 (fun h => hbdry w hwR (Or.inr (Or.inl h)) hfw0),
            lt_of_le_of_ne h2.1 (fun h => hbdry w hwR (Or.inr (Or.inr (Or.inl h.symm))) hfw0),
            lt_of_le_of_ne h2.2 (fun h => hbdry w hwR (Or.inr (Or.inr (Or.inr h))) hfw0)⟩
  have hrect_sum : rectIntegral (fun z => (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z) a b c d =
      2 * (Real.pi : ℂ) * I * ∑ w ∈ ZS, (m w : ℂ) := by
    have hH_cont : ContinuousOn (fun z => deriv H z / H z) (Set.uIcc a b ×ℂ Set.uIcc c d) := by
      refine ContinuousOn.div ?_ (hH_diff.continuousOn.mono ?_) ?_
      · exact ((hH_diff.deriv hU).continuousOn).mono (by rwa [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le])
      · rwa [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le]
      · intro z hz; rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le] at hz; exact hH_neR z hz
    have hhint : ∀ y : ℝ, (y = c ∨ y = d) →
        ∀ w ∈ ZS, IntervalIntegrable (fun x : ℝ => (m w : ℂ) * (((x : ℂ) + (y : ℂ) * I) - w)⁻¹) volume a b := by
      intro y hy w hw
      obtain ⟨_, _, hc, hd⟩ := hw_int w hw
      refine ContinuousOn.intervalIntegrable fun x _ => ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_)
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    have hvint : ∀ x : ℝ, (x = a ∨ x = b) →
        ∀ w ∈ ZS, IntervalIntegrable (fun y : ℝ => (m w : ℂ) * (((x : ℂ) + (y : ℂ) * I) - w)⁻¹) volume c d := by
      intro x hx w hw
      obtain ⟨ha, hb, _, _⟩ := hw_int w hw
      refine ContinuousOn.intervalIntegrable fun y _ => ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) fun h0 => ?_)
      have := congrArg Complex.re h0; simp at this; rcases hx with rfl | rfl <;> linarith
    have hH_hb : IntervalIntegrable (fun x : ℝ => deriv H ((x : ℂ) + (c : ℂ) * I) / H ((x : ℂ) + (c : ℂ) * I)) volume a b :=
      (hH_cont.comp (by fun_prop) (fun x hx => by simp [Complex.mem_reProdIm, hx, Set.left_mem_uIcc])).intervalIntegrable
    have hH_ht : IntervalIntegrable (fun x : ℝ => deriv H ((x : ℂ) + (d : ℂ) * I) / H ((x : ℂ) + (d : ℂ) * I)) volume a b :=
      (hH_cont.comp (by fun_prop) (fun x hx => by simp [Complex.mem_reProdIm, hx, Set.right_mem_uIcc])).intervalIntegrable
    have hH_vr : IntervalIntegrable (fun y : ℝ => deriv H ((b : ℂ) + (y : ℂ) * I) / H ((b : ℂ) + (y : ℂ) * I)) volume c d :=
      (hH_cont.comp (by fun_prop) (fun y hy => by simp [Complex.mem_reProdIm, Set.right_mem_uIcc, hy])).intervalIntegrable
    have hH_vl : IntervalIntegrable (fun y : ℝ => deriv H ((a : ℂ) + (y : ℂ) * I) / H ((a : ℂ) + (y : ℂ) * I)) volume c d :=
      (hH_cont.comp (by fun_prop) (fun y hy => by simp [Complex.mem_reProdIm, Set.left_mem_uIcc, hy])).intervalIntegrable
    have hsplit_all : rectIntegral (fun z => (∑ w ∈ ZS, (m w : ℂ) * (z - w)⁻¹) + deriv H z / H z) a b c d =
        (∑ w ∈ ZS, (m w : ℂ) * rectIntegral (fun z => (z - w)⁻¹) a b c d) +
          rectIntegral (fun z => deriv H z / H z) a b c d := by
      have hs_hb : IntervalIntegrable (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) volume a b := by
        have hfun : (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun x : ℝ => (m w : ℂ) * (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) := by ext x; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hhint c (Or.inl rfl) w hw)
      have hs_ht : IntervalIntegrable (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) volume a b := by
        have hfun : (fun x : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun x : ℝ => (m w : ℂ) * (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) := by ext x; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hhint d (Or.inr rfl) w hw)
      have hs_vr : IntervalIntegrable (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) volume c d := by
        have hfun : (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun y : ℝ => (m w : ℂ) * (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) := by ext y; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hvint b (Or.inr rfl) w hw)
      have hs_vl : IntervalIntegrable (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) volume c d := by
        have hfun : (fun y : ℝ => ∑ w ∈ ZS, (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) =
            ∑ w ∈ ZS, (fun y : ℝ => (m w : ℂ) * (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) := by ext y; simp
        rw [hfun]; exact IntervalIntegrable.sum ZS (fun w hw => hvint a (Or.inl rfl) w hw)
      unfold rectIntegral
      rw [intervalIntegral.integral_add hs_hb hH_hb,
          intervalIntegral.integral_add hs_ht hH_ht,
          intervalIntegral.integral_add hs_vr hH_vr,
          intervalIntegral.integral_add hs_vl hH_vl,
          intervalIntegral.integral_finsetSum (fun w hw => hhint c (Or.inl rfl) w hw),
          intervalIntegral.integral_finsetSum (fun w hw => hhint d (Or.inr rfl) w hw),
          intervalIntegral.integral_finsetSum (fun w hw => hvint b (Or.inr rfl) w hw),
          intervalIntegral.integral_finsetSum (fun w hw => hvint a (Or.inl rfl) w hw)]
      simp only [intervalIntegral.integral_const_mul]
      have hcomm : ∀ w ∈ ZS,
          ((m w : ℂ) * ∫ x in a..b, (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) -
          ((m w : ℂ) * ∫ x in a..b, (((x : ℂ) + (d : ℂ) * I) - w)⁻¹) +
          I * ((m w : ℂ) * ∫ y in c..d, (((b : ℂ) + (y : ℂ) * I) - w)⁻¹) -
          I * ((m w : ℂ) * ∫ y in c..d, (((a : ℂ) + (y : ℂ) * I) - w)⁻¹) =
          (m w : ℂ) * ((((∫ x in a..b, (((x : ℂ) + (c : ℂ) * I) - w)⁻¹) -
            (∫ x in a..b, (((x : ℂ) + (d : ℂ) * I) - w)⁻¹)) +
            I * (∫ y in c..d, (((b : ℂ) + (y : ℂ) * I) - w)⁻¹)) -
            I * (∫ y in c..d, (((a : ℂ) + (y : ℂ) * I) - w)⁻¹)) := fun w _ => by ring
      rw [← Finset.sum_congr rfl hcomm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hsplit_all, hH_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hw_int w hw
    rw [rectIntegral_inv_sub h1 h2 h3 h4]; ring
  rw [hrect_eq, hrect_sum] at hwind
  have him : (2 * (Real.pi : ℂ) * I * ∑ w ∈ ZS, (m w : ℂ)).im =
      2 * Real.pi * ((∑ w ∈ ZS, m w : ℕ) : ℝ) := by
    have hcast : (∑ w ∈ ZS, (m w : ℂ)) = (((∑ w ∈ ZS, m w : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    simp [Complex.mul_im, Complex.mul_re]
  rw [him] at hwind
  have hsum_zero : ∑ w ∈ ZS, m w = 0 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have hR0 : ((∑ w ∈ ZS, m w : ℕ) : ℝ) = 0 := by nlinarith
    exact_mod_cast hR0
  intro z hzR hfz0
  have hzZ : z ∈ ZS := hZ_fin.mem_toFinset.mpr ⟨hzR, hfz0⟩
  have hle : m z ≤ ∑ w ∈ ZS, m w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hzZ
  have hge := hm_ge1 z hzZ
  omega

-- ## 3. Eight-direction sector winding certification with conjugate symmetry

def dirVec (d : Fin 8) : ℂ :=
  match d with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1 + I
  | ⟨2, _⟩ => I
  | ⟨3, _⟩ => -1 + I
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => -1 - I
  | ⟨6, _⟩ => -I
  | ⟨7, _⟩ => 1 - I

def sectorPos (d : Fin 8) (w : ℂ) : Prop :=
  0 < (starRingEnd ℂ (dirVec d) * w).re

def dirStep (d1 d2 : Fin 8) : ℤ :=
  if d2 = d1 then 0
  else if d2 = d1 + 1 then 1
  else if d2 = d1 - 1 then -1
  else 0

def adjDir (d1 d2 : Fin 8) : Prop :=
  d2 = d1 ∨ d2 = d1 + 1 ∨ d2 = d1 - 1

lemma dirVec_ne_zero (d : Fin 8) : dirVec d ≠ 0 := by
  fin_cases d <;> intro h <;>
    (dsimp [dirVec] at h; have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h;
     simp at h1 h2)

lemma sectorPos_ne_zero {d : Fin 8} {w : ℂ} (h : sectorPos d w) : w ≠ 0 := by
  intro hw; unfold sectorPos at h; rw [hw, mul_zero] at h; simp at h

lemma sectorPos_mem_slitPlane {d : Fin 8} {w : ℂ} (h : sectorPos d w) :
    starRingEnd ℂ (dirVec d) * w ∈ Complex.slitPlane :=
  Or.inl h

lemma segment_logderiv_integral {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {p v : ℂ} {t0 t1 : ℝ} (ht : t0 ≤ t1) {d : Fin 8}
    (hmem : ∀ t ∈ Set.Icc t0 t1, p + (t : ℂ) * v ∈ U)
    (hsec : ∀ t ∈ Set.Icc t0 t1, sectorPos d (f (p + (t : ℂ) * v))) :
    v * ∫ t in t0..t1, deriv f (p + (t : ℂ) * v) / f (p + (t : ℂ) * v) =
      Complex.log (starRingEnd ℂ (dirVec d) * f (p + (t1 : ℂ) * v)) -
      Complex.log (starRingEnd ℂ (dirVec d) * f (p + (t0 : ℂ) * v)) := by
  have hd : ∀ t ∈ Set.uIcc t0 t1,
      HasDerivAt (fun x : ℝ => Complex.log (starRingEnd ℂ (dirVec d) * f (p + (x : ℂ) * v)))
        (v * (deriv f (p + (t : ℂ) * v) / f (p + (t : ℂ) * v))) t := by
    intro t ht'
    rw [Set.uIcc_of_le ht] at ht'
    have hγ : HasDerivAt (fun x : ℝ => p + (x : ℂ) * v) v t := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add p
      simpa using h1
    have hfγ : HasDerivAt (fun x : ℝ => f (p + (x : ℂ) * v))
        (deriv f (p + (t : ℂ) * v) * v) t :=
      ((hf.differentiableAt (hU.mem_nhds (hmem t ht'))).hasDerivAt).comp t hγ
    have hmul : HasDerivAt (fun x : ℝ => starRingEnd ℂ (dirVec d) * f (p + (x : ℂ) * v))
        (starRingEnd ℂ (dirVec d) * (deriv f (p + (t : ℂ) * v) * v)) t :=
      hfγ.const_mul _
    have hlog := (Complex.hasDerivAt_log (sectorPos_mem_slitPlane (hsec t ht'))).comp t hmul
    have hne1 : starRingEnd ℂ (dirVec d) ≠ 0 := by
      intro h0; apply dirVec_ne_zero d; have := congrArg (starRingEnd ℂ) h0; simpa using this
    have hne2 : f (p + (t : ℂ) * v) ≠ 0 := sectorPos_ne_zero (hsec t ht')
    have heq : (starRingEnd ℂ (dirVec d) * f (p + (t : ℂ) * v))⁻¹ *
          (starRingEnd ℂ (dirVec d) * (deriv f (p + (t : ℂ) * v) * v)) =
        v * (deriv f (p + (t : ℂ) * v) / f (p + (t : ℂ) * v)) := by
      field_simp [hne1, hne2]
    rwa [heq] at hlog
  have hcont : ContinuousOn (fun t : ℝ => v * (deriv f (p + (t : ℂ) * v) / f (p + (t : ℂ) * v)))
      (Set.uIcc t0 t1) := by
    intro t ht'
    rw [Set.uIcc_of_le ht] at ht'
    have h1 : ContinuousAt (fun x : ℝ => p + (x : ℂ) * v) t := by fun_prop
    have h2 : ContinuousAt (deriv f) (p + (t : ℂ) * v) :=
      ((hf.deriv hU).continuousOn).continuousAt (hU.mem_nhds (hmem t ht'))
    have h3 : ContinuousAt f (p + (t : ℂ) * v) :=
      hf.continuousOn.continuousAt (hU.mem_nhds (hmem t ht'))
    have hne : f (p + (t : ℂ) * v) ≠ 0 := sectorPos_ne_zero (hsec t ht')
    exact (continuousAt_const.mul
      ((h2.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1).div
       (h3.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1) hne)).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]

lemma arg_of_re_pos {z : ℂ} (hz : 0 < z.re) : -(Real.pi / 2) < z.arg ∧ z.arg < Real.pi / 2 := by
  have h1 : Complex.arg z = Real.arcsin (z.im / ‖z‖) := by
    rw [Complex.arg]; simp [hz.le]
  have hnorm_gt : |z.im| < ‖z‖ := by
    have hsq : z.im ^ 2 < ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [sq_abs z.im, abs_nonneg z.im]
  have hnorm_pos : 0 < ‖z‖ := lt_of_le_of_lt (abs_nonneg _) hnorm_gt
  have hlt1 : z.im / ‖z‖ < 1 := (div_lt_one hnorm_pos).mpr (lt_of_le_of_lt (le_abs_self _) hnorm_gt)
  have hgt1 : -1 < z.im / ‖z‖ := (lt_div_iff₀ hnorm_pos).mpr (by linarith [neg_abs_le z.im])
  rw [h1]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arcsin.mpr hgt1], Real.arcsin_lt_pi_div_two.mpr hlt1⟩

lemma log_conj_dirVec_sub_im {d1 d2 : Fin 8} {w : ℂ}
    (h1 : sectorPos d1 w) (h2 : sectorPos d2 w) (hadj : adjDir d1 d2) :
    (Complex.log (starRingEnd ℂ (dirVec d1) * w) -
     Complex.log (starRingEnd ℂ (dirVec d2) * w)).im =
      (dirStep d1 d2 : ℝ) * (Real.pi / 4) := by
  set z1 := starRingEnd ℂ (dirVec d1) * w
  set z2 := starRingEnd ℂ (dirVec d2) * w
  rw [Complex.sub_im, Complex.log_im, Complex.log_im]
  have ⟨ha1, hb1⟩ := arg_of_re_pos h1
  have ⟨ha2, hb2⟩ := arg_of_re_pos h2
  have hz1_ne : z1 ≠ 0 := by intro h0; dsimp [z1] at h0; unfold sectorPos at h1; rw [h0] at h1; simp at h1
  have hz2_ne : z2 ≠ 0 := by intro h0; dsimp [z2] at h0; unfold sectorPos at h2; rw [h0] at h2; simp at h2
  have hw_ne : w ≠ 0 := sectorPos_ne_zero h1
  have hratio : ∃ r : ℝ, 0 < r ∧ z1 / z2 = (r : ℂ) * Complex.exp (((dirStep d1 d2 : ℝ) * (Real.pi / 4) : ℝ) * I) := by
    have hdiv : z1 / z2 = starRingEnd ℂ (dirVec d1) / starRingEnd ℂ (dirVec d2) := by
      dsimp [z1, z2]; exact mul_div_mul_right _ _ hw_ne
    rw [hdiv]
    have hexp_pos : Complex.exp (((Real.pi : ℂ) / 4) * I) = ((Real.sqrt 2 : ℂ) / 2) * (1 + I) := by
      rw [show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast; ring
    have hexp_neg : Complex.exp ((-((Real.pi : ℂ) / 4)) * I) = ((Real.sqrt 2 : ℂ) / 2) * (1 - I) := by
      rw [show (-((Real.pi : ℂ) / 4)) = ((-(Real.pi / 4) : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast; ring
    have hrot_succ : ∀ d : Fin 8, ∃ c : ℝ, 0 < c ∧
        starRingEnd ℂ (dirVec d) = (c : ℂ) * (1 + I) * starRingEnd ℂ (dirVec (d + 1)) := by
      intro d
      fin_cases d
      · exact ⟨1 / 2, by norm_num, by apply Complex.ext; exact (by simp [dirVec]; norm_num); exact (by simp [dirVec])⟩
      · exact ⟨1, by norm_num, by apply Complex.ext <;> simp [dirVec]⟩
      · exact ⟨1 / 2, by norm_num, by apply Complex.ext; exact (by simp [dirVec]); exact (by simp [dirVec]; norm_num)⟩
      · exact ⟨1, by norm_num, by apply Complex.ext <;> simp [dirVec]⟩
      · exact ⟨1 / 2, by norm_num, by apply Complex.ext; exact (by simp [dirVec]; norm_num); exact (by simp [dirVec])⟩
      · exact ⟨1, by norm_num, by apply Complex.ext <;> simp [dirVec]⟩
      · exact ⟨1 / 2, by norm_num, by apply Complex.ext; exact (by simp [dirVec]); exact (by simp [dirVec]; norm_num)⟩
      · exact ⟨1, by norm_num, by apply Complex.ext <;> simp [dirVec]⟩
    have hconj_ne : ∀ d : Fin 8, starRingEnd ℂ (dirVec d) ≠ 0 := fun d h0 => by
      apply dirVec_ne_zero d; have := congrArg (starRingEnd ℂ) h0; simpa using this
    rcases hadj with rfl | rfl | rfl
    · exact ⟨1, zero_lt_one, by simp [dirStep, div_self (hconj_ne _)]⟩
    · have hne1 : d1 + 1 ≠ d1 := by fin_cases d1 <;> decide
      obtain ⟨c, hc_pos, hc_eq⟩ := hrot_succ d1
      refine ⟨c * Real.sqrt 2, by positivity, ?_⟩
      have hds : dirStep d1 (d1 + 1) = 1 := by simp [dirStep, hne1]
      rw [hds]; push_cast; rw [one_mul, hexp_pos, hc_eq, mul_div_cancel_right₀ _ (hconj_ne (d1 + 1))]
      have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      linear_combination (c : ℂ) * (1 + I) / 2 * hsq2.symm
    · have hne1 : d1 - 1 ≠ d1 := by fin_cases d1 <;> decide
      have hne2 : d1 - 1 ≠ d1 + 1 := by fin_cases d1 <;> decide
      obtain ⟨c, hc_pos, hc_eq⟩ := hrot_succ (d1 - 1)
      have hsub1 : (d1 - 1) + 1 = d1 := sub_add_cancel d1 1
      rw [hsub1] at hc_eq
      refine ⟨(1 / (2 * c)) * Real.sqrt 2, by positivity, ?_⟩
      have hds : dirStep d1 (d1 - 1) = -1 := by simp [dirStep, hne1, hne2]
      rw [hds]; push_cast; rw [neg_one_mul, hexp_neg]
      have h1i : (1 + I : ℂ) * (1 - I) = 2 := by linear_combination -I_sq
      have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
      have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      rw [div_eq_iff (hconj_ne (d1 - 1)), hc_eq]
      have h2eq : (1 / (2 * (c : ℂ))) * (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2 * (1 - I)) *
          ((c : ℂ) * (1 + I)) = 1 := by
        calc (1 / (2 * (c : ℂ))) * (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2 * (1 - I)) * ((c : ℂ) * (1 + I))
            = (1 / (4 * (c : ℂ))) * (c : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * ((1 + I) * (1 - I)) := by ring
          _ = (1 / (4 * (c : ℂ))) * (c : ℂ) * 2 * 2 := by rw [hsq2, h1i]
          _ = 1 := by field_simp [hcC]; norm_num
      calc starRingEnd ℂ (dirVec d1)
          = 1 * starRingEnd ℂ (dirVec d1) := (one_mul _).symm
        _ = (1 / (2 * (c : ℂ)) * (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2 * (1 - I)) *
            ((c : ℂ) * (1 + I))) * starRingEnd ℂ (dirVec d1) := by rw [h2eq]
        _ = _ := by ring
  obtain ⟨r, hr_pos, hr_eq⟩ := hratio
  set θ : ℝ := (dirStep d1 d2 : ℝ) * (Real.pi / 4)
  have hθ_range : -(Real.pi / 4) ≤ θ ∧ θ ≤ Real.pi / 4 := by
    have hs : dirStep d1 d2 = 0 ∨ dirStep d1 d2 = 1 ∨ dirStep d1 d2 = -1 := by
      unfold dirStep; split_ifs <;> simp
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases hs with h | h | h <;> dsimp [θ] <;> rw [h] <;> push_cast <;> constructor <;> linarith
  have hexp_eq : Complex.exp (((z1.arg - z2.arg : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
    have hp1 : z1 = (‖z1‖ : ℂ) * Complex.exp ((z1.arg : ℂ) * I) := (Complex.norm_mul_exp_arg_mul_I z1).symm
    have hp2 : z2 = (‖z2‖ : ℂ) * Complex.exp ((z2.arg : ℂ) * I) := (Complex.norm_mul_exp_arg_mul_I z2).symm
    have hr_norm : r = ‖z1‖ / ‖z2‖ := by
      have h := congrArg norm hr_eq
      rw [norm_div] at h
      have hrhs : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hrhs] at h
      exact h.symm
    have h1 : ((‖z1‖ / ‖z2‖ : ℝ) : ℂ) * Complex.exp (((z1.arg - z2.arg : ℝ) : ℂ) * I) =
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
      rw [← hr_eq]
      conv_rhs => rw [hp1, hp2]
      push_cast
      rw [sub_mul, Complex.exp_sub]
      have hn2 : (‖z2‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hz2_ne).ne'
      field_simp [hn2]
    rw [hr_norm] at h1
    have hne : ((‖z1‖ / ‖z2‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos (norm_pos_iff.mpr hz1_ne) (norm_pos_iff.mpr hz2_ne)).ne'
    exact mul_left_cancel₀ hne h1
  have hdiff_range : -Real.pi < z1.arg - z2.arg ∧ z1.arg - z2.arg < Real.pi := ⟨by linarith, by linarith⟩
  have h2pi := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  obtain ⟨k, hk⟩ := h2pi
  have hreal : z1.arg - z2.arg = θ + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hk0 : k = 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk_gt : -1 < (k : ℝ) := by nlinarith
    have hk1 : k < 1 := by exact_mod_cast hk_lt
    have hk2 : -1 < k := by exact_mod_cast hk_gt
    omega
  rw [hk0] at hreal; simp at hreal; exact hreal

lemma rectIntegral_logderiv_conj_symm {U : Set ℂ} (hU : IsOpen U)
    {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (hsub : Set.Icc a b ×ℂ Set.Icc (-T) T ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hconj : ∀ z ∈ U, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hbdry : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc (-T) T,
      (z.re = a ∨ z.re = b ∨ z.im = -T ∨ z.im = T) → f z ≠ 0) :
    (rectIntegral (fun z => deriv f z / f z) a b (-T) T).im =
      2 * (I * (∫ y in (0 : ℝ)..T, deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I)) -
           (∫ x in a..b, deriv f ((x : ℂ) + (T : ℂ) * I) / f ((x : ℂ) + (T : ℂ) * I)) -
           I * (∫ y in (0 : ℝ)..T, deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I))).im := by
  have hd_conj : ∀ z ∈ U, deriv f (starRingEnd ℂ z) = starRingEnd ℂ (deriv f z) := by
    intro z hz
    have hd := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hlim : Filter.Tendsto (fun h : ℂ => (f (starRingEnd ℂ z + h) - f (starRingEnd ℂ z)) / h)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (starRingEnd ℂ (deriv f z))) := by
      have h0 := hasDerivAt_iff_tendsto_slope_zero.mp hd
      have hct : Filter.Tendsto (fun h : ℂ => starRingEnd ℂ h) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (Complex.continuous_conj.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh ⊢
          intro hc; apply hh; have := congrArg (starRingEnd ℂ) hc; simpa using this
      have hcomp := (Complex.continuous_conj.continuousAt.tendsto.comp (h0.comp hct))
      refine hcomp.congr' ?_
      have hnhds : {h : ℂ | z + starRingEnd ℂ h ∈ U} ∈ nhds (0 : ℂ) :=
        (hU.preimage (continuous_const.add Complex.continuous_conj)).mem_nhds (by simpa using hz)
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with h hh _
      dsimp [Function.comp_def]
      rw [show starRingEnd ℂ z + h = starRingEnd ℂ (z + starRingEnd ℂ h) by simp,
        hconj _ hh, hconj z hz]
      simp [div_eq_inv_mul]
    exact (hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa [div_eq_inv_mul] using hlim)).deriv
  have hg_conj : ∀ z ∈ U, deriv f (starRingEnd ℂ z) / f (starRingEnd ℂ z) =
      starRingEnd ℂ (deriv f z / f z) := fun z hz => by
    rw [hd_conj z hz, hconj z hz, map_div₀]
  have hbot_eq : (∫ x in a..b, deriv f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) / f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) =
      starRingEnd ℂ (∫ x in a..b, deriv f ((x : ℂ) + (T : ℂ) * I) / f ((x : ℂ) + (T : ℂ) * I)) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
    change _ = Complex.conjCLE (∫ x in Set.Ioc a b, deriv f ((x : ℂ) + (T : ℂ) * I) / f ((x : ℂ) + (T : ℂ) * I))
    rw [← Complex.conjCLE.integral_comp_comm]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hz : ((x : ℂ) + (T : ℂ) * I) ∈ U := hsub (by
      simp [Complex.mem_reProdIm, hx.1.le, hx.2, le_trans (by linarith : -T ≤ T) le_rfl])
    have hst : ((x : ℂ) + ((-T : ℝ) : ℂ) * I) = starRingEnd ℂ ((x : ℂ) + (T : ℂ) * I) := by simp
    rw [hst, hg_conj _ hz]; rfl
  have hvert_eq : ∀ x0 ∈ Set.Icc a b,
      (∫ y in (-T)..(0 : ℝ), deriv f ((x0 : ℂ) + (y : ℂ) * I) / f ((x0 : ℂ) + (y : ℂ) * I)) =
      starRingEnd ℂ (∫ y in (0 : ℝ)..T, deriv f ((x0 : ℂ) + (y : ℂ) * I) / f ((x0 : ℂ) + (y : ℂ) * I)) := by
    intro x0 hx0
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ => deriv f ((x0 : ℂ) + (y : ℂ) * I) / f ((x0 : ℂ) + (y : ℂ) * I)) (a := (0 : ℝ)) (b := T)
    rw [neg_zero] at hneg
    rw [← hneg, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    change _ = Complex.conjCLE (∫ y in Set.Ioc (0 : ℝ) T, deriv f ((x0 : ℂ) + (y : ℂ) * I) / f ((x0 : ℂ) + (y : ℂ) * I))
    rw [← Complex.conjCLE.integral_comp_comm]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hz : ((x0 : ℂ) + (y : ℂ) * I) ∈ U := hsub (by
      simp [Complex.mem_reProdIm, hx0, hy.2, le_trans (by linarith : -T ≤ 0) hy.1.le])
    have hst : ((x0 : ℂ) + ((-y : ℝ) : ℂ) * I) = starRingEnd ℂ ((x0 : ℂ) + (y : ℂ) * I) := by simp
    rw [hst, hg_conj _ hz]; rfl
  have hv_int : ∀ x0 : ℝ, (x0 = a ∨ x0 = b) → ∀ y1 y2 : ℝ, -T ≤ y1 → y1 ≤ y2 → y2 ≤ T →
      IntervalIntegrable (fun y : ℝ => deriv f ((x0 : ℂ) + (y : ℂ) * I) / f ((x0 : ℂ) + (y : ℂ) * I)) volume y1 y2 := by
    intro x0 hx0 y1 y2 hy1 hy12 hy2
    refine ContinuousOn.intervalIntegrable fun y hy => ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hy12] at hy
    have hx_in : x0 ∈ Set.Icc a b := by
      rcases hx0 with rfl | rfl
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
    have hzR : ((x0 : ℂ) + (y : ℂ) * I) ∈ Set.Icc a b ×ℂ Set.Icc (-T) T := by
      simp [Complex.mem_reProdIm, hx_in, le_trans hy1 hy.1, le_trans hy.2 hy2]
    have hne : f ((x0 : ℂ) + (y : ℂ) * I) ≠ 0 := by
      refine hbdry _ hzR ?_
      rcases hx0 with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
    have h1 : ContinuousAt (fun t : ℝ => (x0 : ℂ) + (t : ℂ) * I) y := by fun_prop
    have h2 : ContinuousAt (deriv f) ((x0 : ℂ) + (y : ℂ) * I) :=
      ((hf.deriv hU).continuousOn).continuousAt (hU.mem_nhds (hsub hzR))
    have h3 : ContinuousAt f ((x0 : ℂ) + (y : ℂ) * I) :=
      hf.continuousOn.continuousAt (hU.mem_nhds (hsub hzR))
    exact (h2.comp (f := fun t : ℝ => (x0 : ℂ) + (t : ℂ) * I) h1).div
      (h3.comp (f := fun t : ℝ => (x0 : ℂ) + (t : ℂ) * I) h1) hne
  have hsplit_b : (∫ y in (-T)..T, deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I)) =
      starRingEnd ℂ (∫ y in (0 : ℝ)..T, deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I)) +
      (∫ y in (0 : ℝ)..T, deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hv_int b (Or.inr rfl) (-T) 0 le_rfl (by linarith) (by linarith))
      (hv_int b (Or.inr rfl) 0 T (by linarith) hT.le le_rfl),
      hvert_eq b ⟨hab.le, le_rfl⟩]
  have hsplit_a : (∫ y in (-T)..T, deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I)) =
      starRingEnd ℂ (∫ y in (0 : ℝ)..T, deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I)) +
      (∫ y in (0 : ℝ)..T, deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hv_int a (Or.inl rfl) (-T) 0 le_rfl (by linarith) (by linarith))
      (hv_int a (Or.inl rfl) 0 T (by linarith) hT.le le_rfl),
      hvert_eq a ⟨le_rfl, hab.le⟩]
  unfold rectIntegral
  rw [hbot_eq, hsplit_b, hsplit_a]
  set IT := ∫ x in a..b, deriv f ((x : ℂ) + (T : ℂ) * I) / f ((x : ℂ) + (T : ℂ) * I)
  set IR := ∫ y in (0 : ℝ)..T, deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I)
  set IL := ∫ y in (0 : ℝ)..T, deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I)
  simp [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

-- Chain-sum along a subdivided segment [t_0, t_n]
lemma chain_segment_im {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {p v : ℂ} {n : ℕ} (hn : 0 < n) (ts : Fin (n + 1) → ℝ) (ds : Fin n → Fin 8)
    (hmono : ∀ i : Fin n, ts i.castSucc ≤ ts i.succ)
    (hmem : ∀ i : Fin n, ∀ t ∈ Set.Icc (ts i.castSucc) (ts i.succ), p + (t : ℂ) * v ∈ U)
    (hsec : ∀ i : Fin n, ∀ t ∈ Set.Icc (ts i.castSucc) (ts i.succ), sectorPos (ds i) (f (p + (t : ℂ) * v)))
    (hadj : ∀ i : ℕ, (hi : i + 1 < n) → adjDir (ds ⟨i, by omega⟩) (ds ⟨i + 1, hi⟩)) :
    (v * ∫ t in ts 0..ts (Fin.last n), deriv f (p + (t : ℂ) * v) / f (p + (t : ℂ) * v)).im =
      (Complex.log (starRingEnd ℂ (dirVec (ds ⟨n - 1, by omega⟩)) * f (p + (ts (Fin.last n) : ℂ) * v))).im -
      (Complex.log (starRingEnd ℂ (dirVec (ds ⟨0, hn⟩)) * f (p + (ts 0 : ℂ) * v))).im +
      ((∑ i ∈ Finset.range (n - 1),
        (if hi : i + 1 < n then dirStep (ds ⟨i, by omega⟩) (ds ⟨i + 1, hi⟩) else 0) : ℤ) : ℝ) * (Real.pi / 4) := by
  -- Induction on n ≥ 1!
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, Int.cast_zero, zero_mul, add_zero]
      have hseg := segment_logderiv_integral hU hf (hmono 0) (hmem 0) (hsec 0)
      have h0_eq : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      have h1_eq : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [h0_eq, h1_eq] at hseg
      rw [hseg, Complex.sub_im]; rfl
    · let ts' : Fin (k + 1) → ℝ := fun i => ts i.castSucc
      let ds' : Fin k → Fin 8 := fun i => ds i.castSucc
      have hmono' : ∀ i : Fin k, ts' i.castSucc ≤ ts' i.succ := fun i => hmono i.castSucc
      have hmem' : ∀ i : Fin k, ∀ t ∈ Set.Icc (ts' i.castSucc) (ts' i.succ), p + (t : ℂ) * v ∈ U :=
        fun i t ht => hmem i.castSucc t ht
      have hsec' : ∀ i : Fin k, ∀ t ∈ Set.Icc (ts' i.castSucc) (ts' i.succ), sectorPos (ds' i) (f (p + (t : ℂ) * v)) :=
        fun i t ht => hsec i.castSucc t ht
      have hadj' : ∀ i : ℕ, (hi : i + 1 < k) → adjDir (ds' ⟨i, by omega⟩) (ds' ⟨i + 1, hi⟩) := fun i hi =>
        hadj i (by omega)
      have hih := ih hk_pos ts' ds' hmono' hmem' hsec' hadj'
      have hlast_seg := segment_logderiv_integral hU hf (hmono (Fin.last k)) (hmem (Fin.last k)) (hsec (Fin.last k))
      have hint_piece : ∀ i : Fin (k + 1),
          IntervalIntegrable (fun t : ℝ => deriv f (p + (t : ℂ) * v) / f (p + (t : ℂ) * v))
            volume (ts i.castSucc) (ts i.succ) := by
        intro i
        refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
        rw [Set.uIcc_of_le (hmono i)] at ht
        have h1 : ContinuousAt (fun x : ℝ => p + (x : ℂ) * v) t := by fun_prop
        have h2 : ContinuousAt (deriv f) (p + (t : ℂ) * v) :=
          ((hf.deriv hU).continuousOn).continuousAt (hU.mem_nhds (hmem i t ht))
        have h3 : ContinuousAt f (p + (t : ℂ) * v) :=
          hf.continuousOn.continuousAt (hU.mem_nhds (hmem i t ht))
        exact (h2.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1).div
          (h3.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1) (sectorPos_ne_zero (hsec i t ht))
      have hint_prefix : ∀ j : ℕ, (hj : j ≤ k + 1) →
          IntervalIntegrable (fun t : ℝ => deriv f (p + (t : ℂ) * v) / f (p + (t : ℂ) * v))
            volume (ts 0) (ts ⟨j, by omega⟩) := by
        intro j
        induction j with
        | zero => intro _; exact IntervalIntegrable.refl
        | succ r ihr =>
          intro hr
          exact (ihr (by omega)).trans (hint_piece ⟨r, by omega⟩)
      have hsplit_int : ∫ t in ts 0..ts (Fin.last (k + 1)), deriv f (p + (t : ℂ) * v) / f (p + (t : ℂ) * v) =
          (∫ t in ts 0..ts (Fin.last k).castSucc, deriv f (p + (t : ℂ) * v) / f (p + (t : ℂ) * v)) +
          (∫ t in ts (Fin.last k).castSucc..ts (Fin.last (k + 1)), deriv f (p + (t : ℂ) * v) / f (p + (t : ℂ) * v)) :=
        (intervalIntegral.integral_add_adjacent_intervals (hint_prefix k (by omega))
          (hint_piece (Fin.last k))).symm
      rw [hsplit_int, mul_add, Complex.add_im]
      have hts'_0 : ts' 0 = ts 0 := rfl
      have hts'_last : ts' (Fin.last k) = ts (Fin.last k).castSucc := rfl
      have hts_end : ts (Fin.last k).succ = ts (Fin.last (k + 1)) := rfl
      rw [hts_end] at hlast_seg
      rw [← hts'_0, ← hts'_last, hih]
      rw [hts'_last, hlast_seg]
      -- Combine junction at ts (Fin.last k).castSucc!
      have hjunc : (Complex.log (starRingEnd ℂ (dirVec (ds' ⟨k - 1, by omega⟩)) *
            f (p + (ts (Fin.last k).castSucc : ℂ) * v))).im -
          (Complex.log (starRingEnd ℂ (dirVec (ds (Fin.last k))) *
            f (p + (ts (Fin.last k).castSucc : ℂ) * v))).im =
          (dirStep (ds ⟨k - 1, by omega⟩) (ds ⟨k, by omega⟩) : ℝ) * (Real.pi / 4) := by
        have hsec1 : sectorPos (ds ⟨k - 1, by omega⟩) (f (p + (ts (Fin.last k).castSucc : ℂ) * v)) := by
          have := hsec ⟨k - 1, by omega⟩ (ts (Fin.last k).castSucc)
            ⟨by simpa [show (⟨k - 1, by omega⟩ : Fin (k + 1)).succ = (Fin.last k).castSucc by ext; simp; omega]
              using hmono ⟨k - 1, by omega⟩,
             by simp [show (⟨k - 1, by omega⟩ : Fin (k + 1)).succ = (Fin.last k).castSucc by ext; simp; omega]⟩
          exact this
        have hsec2 : sectorPos (ds (Fin.last k)) (f (p + (ts (Fin.last k).castSucc : ℂ) * v)) :=
          hsec (Fin.last k) (ts (Fin.last k).castSucc) ⟨le_rfl, hmono (Fin.last k)⟩
        have hadj_last : adjDir (ds ⟨k - 1, by omega⟩) (ds (Fin.last k)) := by
          have := hadj (k - 1) (by omega)
          convert this using 2; ext; simp; omega
        have hsub := log_conj_dirVec_sub_im hsec1 hsec2 hadj_last
        rw [Complex.sub_im] at hsub
        simpa [ds', Fin.last] using hsub
      have hsum_succ : (∑ i ∈ Finset.range (k + 1 - 1),
            (if hi : i + 1 < k + 1 then dirStep (ds ⟨i, by omega⟩) (ds ⟨i + 1, hi⟩) else 0)) =
          (∑ i ∈ Finset.range (k - 1),
            (if hi : i + 1 < k then dirStep (ds' ⟨i, by omega⟩) (ds' ⟨i + 1, hi⟩) else 0)) +
          dirStep (ds ⟨k - 1, by omega⟩) (ds ⟨k, by omega⟩) := by
        have hrange : Finset.range (k + 1 - 1) = Finset.range ((k - 1) + 1) := by congr 1; omega
        rw [hrange, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_range] at hi
          rw [dif_pos (by omega), dif_pos (by omega)]
          rfl
        · rw [dif_pos (by omega)]
          congr 2; ext; simp; omega
      rw [hsum_succ, Int.cast_add, Complex.sub_im]
      have hds_end : ds (Fin.last k) = ds ⟨k + 1 - 1, by omega⟩ := rfl
      have hds_0 : ds' ⟨0, hk_pos⟩ = ds ⟨0, Nat.succ_pos k⟩ := rfl
      have hts_end : ts (Fin.last k).succ = ts (Fin.last (k + 1)) := rfl
      rw [hts_end, hds_0, hts'_0, hts'_last] at *
      rw [← hds_end]
      linarith [hjunc]

theorem upper_chain_zero_free {U : Set ℂ} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (hsub : Set.Icc a b ×ℂ Set.Icc (-T) T ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hconj : ∀ z ∈ U, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hright : ∀ y ∈ Set.Icc (0 : ℝ) T, sectorPos 0 (f ((b : ℂ) + (y : ℂ) * I)))
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (xs : Fin (M + 1) → ℝ) (dTop : Fin M → Fin 8)
    (hxs0 : xs 0 = a) (hxsM : xs (Fin.last M) = b)
    (hxs_mono : ∀ i : Fin M, xs i.castSucc ≤ xs i.succ)
    (htop_sec : ∀ i : Fin M, ∀ x ∈ Set.Icc (xs i.castSucc) (xs i.succ),
      sectorPos (dTop i) (f ((x : ℂ) + (T : ℂ) * I)))
    (htop_adj : ∀ i : ℕ, (hi : i + 1 < M) → adjDir (dTop ⟨i, by omega⟩) (dTop ⟨i + 1, hi⟩))
    (ys : Fin (N + 1) → ℝ) (dLeft : Fin N → Fin 8)
    (hys0 : ys 0 = 0) (hysN : ys (Fin.last N) = T)
    (hys_mono : ∀ j : Fin N, ys j.castSucc ≤ ys j.succ)
    (hleft_sec : ∀ j : Fin N, ∀ y ∈ Set.Icc (ys j.castSucc) (ys j.succ),
      sectorPos (dLeft j) (f ((a : ℂ) + (y : ℂ) * I)))
    (hleft_adj : ∀ j : ℕ, (hj : j + 1 < N) → adjDir (dLeft ⟨j, by omega⟩) (dLeft ⟨j + 1, hj⟩))
    (hc_tr : adjDir 0 (dTop ⟨M - 1, by omega⟩))
    (hc_tl : adjDir (dTop ⟨0, hM⟩) (dLeft ⟨N - 1, by omega⟩))
    (hc_bl : dLeft ⟨0, hN⟩ = 0)
    (hwind_zero :
      dirStep 0 (dTop ⟨M - 1, by omega⟩) -
      (∑ i ∈ Finset.range (M - 1),
        (if hi : i + 1 < M then dirStep (dTop ⟨i, by omega⟩) (dTop ⟨i + 1, hi⟩) else 0)) +
      dirStep (dTop ⟨0, hM⟩) (dLeft ⟨N - 1, by omega⟩) -
      (∑ j ∈ Finset.range (N - 1),
        (if hj : j + 1 < N then dirStep (dLeft ⟨j, by omega⟩) (dLeft ⟨j + 1, hj⟩) else 0)) = 0) :
    ∀ z ∈ Set.Icc a b ×ℂ Set.Icc (-T) T, f z ≠ 0 := by
  -- Helper: x ∈ [a, b] lies in some subinterval [xs i, xs (i+1)]
  have hcover_x : ∀ x ∈ Set.Icc a b, ∃ i : Fin M, x ∈ Set.Icc (xs i.castSucc) (xs i.succ) := by
    intro x hx
    by_contra hnone; push Not at hnone
    have hgt : ∀ k : ℕ, (hk : k ≤ M) → xs ⟨k, by omega⟩ < x := by
      intro k
      induction k with
      | zero =>
        intro _
        have h1 := hnone ⟨0, hM⟩
        have h0eq : (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)) = 0 := rfl
        have hc0 : (⟨0, hM⟩ : Fin M).castSucc = 0 := rfl
        rw [h0eq, hxs0]
        by_contra hle0
        push Not at hle0
        rcases lt_or_eq_of_le hx.1 with hlt | heq
        · linarith
        · exact h1 ⟨by rw [hc0, hxs0]; exact hx.1,
            by rw [← heq, ← hxs0, ← hc0]; exact hxs_mono ⟨0, hM⟩⟩
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        by_contra hle_r; push Not at hle_r
        exact hnone ⟨r, by omega⟩ ⟨hprev.le, hle_r⟩
    have hM_lt := hgt M le_rfl
    have hlast : xs ⟨M, Nat.lt_succ_self M⟩ = b := hxsM
    linarith [hx.2]
  have hcover_y : ∀ y ∈ Set.Icc (0 : ℝ) T, ∃ j : Fin N, y ∈ Set.Icc (ys j.castSucc) (ys j.succ) := by
    intro y hy
    by_contra hnone; push Not at hnone
    have hgt : ∀ k : ℕ, (hk : k ≤ N) → ys ⟨k, by omega⟩ < y := by
      intro k
      induction k with
      | zero =>
        intro _
        have h1 := hnone ⟨0, hN⟩
        have h0eq : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
        have hc0 : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
        rw [h0eq, hys0]
        by_contra hle0
        push Not at hle0
        rcases lt_or_eq_of_le hy.1 with hlt | heq
        · linarith
        · exact h1 ⟨by rw [hc0, hys0]; exact hy.1,
            by rw [← heq, ← hys0, ← hc0]; exact hys_mono ⟨0, hN⟩⟩
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        by_contra hle_r; push Not at hle_r
        exact hnone ⟨r, by omega⟩ ⟨hprev.le, hle_r⟩
    have hN_lt := hgt N le_rfl
    have hlast : ys ⟨N, Nat.lt_succ_self N⟩ = T := hysN
    linarith [hy.2]
  have hxs_in : ∀ i : Fin M, ∀ x ∈ Set.Icc (xs i.castSucc) (xs i.succ), x ∈ Set.Icc a b := by
    have hmono_all : ∀ k1 k2 : ℕ, (h1 : k1 ≤ k2) → (h2 : k2 ≤ M) → xs ⟨k1, by omega⟩ ≤ xs ⟨k2, by omega⟩ := by
      intro k1 k2 h1 h2
      induction k2, h1 using Nat.le_induction with
      | base => exact le_rfl
      | succ r hr ih => exact le_trans (ih (by omega)) (hxs_mono ⟨r, by omega⟩)
    intro i x hx
    exact ⟨le_trans (by rw [← hxs0]; exact hmono_all 0 i.val (Nat.zero_le _) (by omega)) hx.1,
           le_trans hx.2 (by rw [← hxsM]; exact hmono_all (i.val + 1) M (by omega) le_rfl)⟩
  have hys_in : ∀ j : Fin N, ∀ y ∈ Set.Icc (ys j.castSucc) (ys j.succ), y ∈ Set.Icc (0 : ℝ) T := by
    have hmono_all : ∀ k1 k2 : ℕ, (h1 : k1 ≤ k2) → (h2 : k2 ≤ N) → ys ⟨k1, by omega⟩ ≤ ys ⟨k2, by omega⟩ := by
      intro k1 k2 h1 h2
      induction k2, h1 using Nat.le_induction with
      | base => exact le_rfl
      | succ r hr ih => exact le_trans (ih (by omega)) (hys_mono ⟨r, by omega⟩)
    intro j y hy
    exact ⟨le_trans (by rw [← hys0]; exact hmono_all 0 j.val (Nat.zero_le _) (by omega)) hy.1,
           le_trans hy.2 (by rw [← hysN]; exact hmono_all (j.val + 1) N (by omega) le_rfl)⟩
  -- Nonvanishing on ∂R (using conjugate symmetry for y < 0!)
  have hbdry : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc (-T) T,
      (z.re = a ∨ z.re = b ∨ z.im = -T ∨ z.im = T) → f z ≠ 0 := by
    have hupper_nz : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc (0 : ℝ) T,
        (z.re = a ∨ z.re = b ∨ z.im = T) → f z ≠ 0 := by
      intro z hz hzb
      have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
      rw [hz_eq]
      rcases hzb with ha | hb | ht
      · rw [ha]; obtain ⟨j, hj⟩ := hcover_y z.im hz.2; exact sectorPos_ne_zero (hleft_sec j z.im hj)
      · rw [hb]; exact sectorPos_ne_zero (hright z.im hz.2)
      · rw [ht]; obtain ⟨i, hi⟩ := hcover_x z.re hz.1; exact sectorPos_ne_zero (htop_sec i z.re hi)
    intro z hz hzb
    rcases le_total 0 z.im with him_nn | him_np
    · refine hupper_nz z ⟨hz.1, him_nn, hz.2.2⟩ ?_
      rcases hzb with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · linarith
      · exact Or.inr (Or.inr h)
    · have hz_conj_mem : starRingEnd ℂ z ∈ Set.Icc a b ×ℂ Set.Icc (0 : ℝ) T := by
        rw [Complex.mem_reProdIm]
        simp only [Complex.conj_re, Complex.conj_im, Set.mem_Icc]
        exact ⟨hz.1, by linarith, by linarith [hz.2.1]⟩
      have hne_c : f (starRingEnd ℂ z) ≠ 0 := hupper_nz (starRingEnd ℂ z) hz_conj_mem (by
        rcases hzb with h | h | h | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (Or.inl (by simpa using h))
        · exact Or.inr (Or.inr (by simp [h]))
        · linarith)
      rw [hconj z (hsub hz)] at hne_c
      intro h0; apply hne_c; rw [h0, map_zero]
  refine argument_principle_zero_free hU hU_conn hab (by linarith : -T < T) hsub hf hbdry ?_
  rw [rectIntegral_logderiv_conj_symm hU hab hT hsub hf hconj hbdry]
  -- Evaluate the 3 upper-half segments via segment_logderiv_integral and chain_segment_im!
  have hR_seg := segment_logderiv_integral hU hf hT.le (p := (b : ℂ)) (v := I) (d := 0)
    (fun y hy => hsub (by simp [Complex.mem_reProdIm, hab.le, hy.2, le_trans (by linarith : -T ≤ 0) hy.1]))
    hright
  have hT_chain := chain_segment_im hU hf hM xs dTop hxs_mono (p := (T : ℂ) * I) (v := 1)
    (fun i x hx => by
      have hx' := hxs_in i x hx
      have hcomm : (T : ℂ) * I + (x : ℂ) * 1 = (x : ℂ) + (T : ℂ) * I := by ring
      rw [hcomm]; exact hsub (by
        rw [Complex.mem_reProdIm]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
          Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        exact ⟨hx', by linarith, le_rfl⟩))
    (fun i x hx => by
      have hcomm : (T : ℂ) * I + (x : ℂ) * 1 = (x : ℂ) + (T : ℂ) * I := by ring
      rw [hcomm]; exact htop_sec i x hx)
    htop_adj
  have hL_chain := chain_segment_im hU hf hN ys dLeft hys_mono (p := (a : ℂ)) (v := I)
    (fun j y hy => by
      have hy' := hys_in j y hy
      exact hsub (by simp [Complex.mem_reProdIm, hab.le, hy'.2, le_trans (by linarith : -T ≤ 0) hy'.1]))
    hleft_sec hleft_adj
  rw [hxs0, hxsM, one_mul] at hT_chain
  have hT_rew : (∫ t in a..b, deriv f ((T : ℂ) * I + (t : ℂ) * 1) / f ((T : ℂ) * I + (t : ℂ) * 1)) =
      ∫ x in a..b, deriv f ((x : ℂ) + (T : ℂ) * I) / f ((x : ℂ) + (T : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => by rw [show (T : ℂ) * I + (x : ℂ) * 1 = (x : ℂ) + (T : ℂ) * I by ring]
  rw [hT_rew] at hT_chain
  rw [hys0, hysN] at hL_chain
  -- Corner junctions: (b, T) and (a, T)
  have hj_tr : (Complex.log (starRingEnd ℂ (dirVec 0) * f ((b : ℂ) + (T : ℂ) * I))).im -
      (Complex.log (starRingEnd ℂ (dirVec (dTop ⟨M - 1, by omega⟩)) * f ((b : ℂ) + (T : ℂ) * I))).im =
      (dirStep 0 (dTop ⟨M - 1, by omega⟩) : ℝ) * (Real.pi / 4) := by
    have hs1 := hright T ⟨hT.le, le_rfl⟩
    have hs2 : sectorPos (dTop ⟨M - 1, by omega⟩) (f ((b : ℂ) + (T : ℂ) * I)) := by
      have h := htop_sec ⟨M - 1, by omega⟩ b ⟨by
        have hlast : xs (⟨M - 1, by omega⟩ : Fin M).succ = b := by
          convert hxsM; ext; simp; omega
        rw [← hlast]; exact hxs_mono ⟨M - 1, by omega⟩, by
        have hlast : xs (⟨M - 1, by omega⟩ : Fin M).succ = b := by
          convert hxsM; ext; simp; omega
        rw [hlast]⟩
      exact h
    have hsub := log_conj_dirVec_sub_im hs1 hs2 hc_tr
    rwa [Complex.sub_im] at hsub
  have hj_tl : (Complex.log (starRingEnd ℂ (dirVec (dTop ⟨0, hM⟩)) * f ((a : ℂ) + (T : ℂ) * I))).im -
      (Complex.log (starRingEnd ℂ (dirVec (dLeft ⟨N - 1, by omega⟩)) * f ((a : ℂ) + (T : ℂ) * I))).im =
      (dirStep (dTop ⟨0, hM⟩) (dLeft ⟨N - 1, by omega⟩) : ℝ) * (Real.pi / 4) := by
    have hs1 : sectorPos (dTop ⟨0, hM⟩) (f ((a : ℂ) + (T : ℂ) * I)) := by
      have h := htop_sec ⟨0, hM⟩ a ⟨by rw [← hxs0]; rfl, by rw [← hxs0]; exact hxs_mono ⟨0, hM⟩⟩
      exact h
    have hs2 : sectorPos (dLeft ⟨N - 1, by omega⟩) (f ((a : ℂ) + (T : ℂ) * I)) := by
      have hlast : ys (⟨N - 1, by omega⟩ : Fin N).succ = T := by
        convert hysN; ext; simp; omega
      exact hleft_sec ⟨N - 1, by omega⟩ T ⟨by rw [← hlast]; exact hys_mono ⟨N - 1, by omega⟩, by rw [hlast]⟩
    have hsub := log_conj_dirVec_sub_im hs1 hs2 hc_tl
    rwa [Complex.sub_im] at hsub
  -- Real positive values at (b, 0) and (a, 0) have Im(log) = 0!
  have him_real_pos : ∀ x0 : ℝ, (x0 : ℂ) ∈ U → sectorPos 0 (f (x0 : ℂ)) →
      (Complex.log (starRingEnd ℂ (dirVec 0) * f (x0 : ℂ))).im = 0 := by
    intro x0 hx0 hsec0
    have hconj0 : f (x0 : ℂ) = starRingEnd ℂ (f (x0 : ℂ)) := by
      have := hconj (x0 : ℂ) hx0; simpa using this
    have him0 : (f (x0 : ℂ)).im = 0 := by
      have := congrArg Complex.im hconj0; simp at this; linarith
    have hre0 : 0 < (f (x0 : ℂ)).re := by simpa [sectorPos, dirVec] using hsec0
    rw [Complex.log_im]
    have heq : starRingEnd ℂ (dirVec 0) * f (x0 : ℂ) = (((f (x0 : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [dirVec, him0]
    rw [heq, Complex.arg_ofReal_of_nonneg hre0.le]
  have him_b0 : (Complex.log (starRingEnd ℂ (dirVec 0) * f ((b : ℂ) + ((0 : ℝ) : ℂ) * I))).im = 0 := by
    simpa using him_real_pos b
      (hsub (by simp [Complex.mem_reProdIm, hab.le, hT.le, show -T ≤ 0 by linarith]))
      (by simpa using hright 0 ⟨le_rfl, hT.le⟩)
  have him_a0 : (Complex.log (starRingEnd ℂ (dirVec (dLeft ⟨0, hN⟩)) * f ((a : ℂ) + ((0 : ℝ) : ℂ) * I))).im = 0 := by
    rw [hc_bl]
    have hs0 : sectorPos 0 (f (a : ℂ)) := by
      have h := hleft_sec ⟨0, hN⟩ 0 ⟨by rw [← hys0]; rfl, by rw [← hys0]; exact hys_mono ⟨0, hN⟩⟩
      simpa [hc_bl] using h
    simpa using him_real_pos a
      (hsub (by simp [Complex.mem_reProdIm, hab.le, hT.le, show -T ≤ 0 by linarith])) hs0
  have hwindR : ((dirStep 0 (dTop ⟨M - 1, by omega⟩) : ℝ) -
      ((∑ i ∈ Finset.range (M - 1),
        (if hi : i + 1 < M then dirStep (dTop ⟨i, by omega⟩) (dTop ⟨i + 1, hi⟩) else 0) : ℤ) : ℝ) +
      (dirStep (dTop ⟨0, hM⟩) (dLeft ⟨N - 1, by omega⟩) : ℝ) -
      ((∑ j ∈ Finset.range (N - 1),
        (if hj : j + 1 < N then dirStep (dLeft ⟨j, by omega⟩) (dLeft ⟨j + 1, hj⟩) else 0) : ℤ) : ℝ)) = 0 := by
    have : (((dirStep 0 (dTop ⟨M - 1, by omega⟩) -
      (∑ i ∈ Finset.range (M - 1),
        (if hi : i + 1 < M then dirStep (dTop ⟨i, by omega⟩) (dTop ⟨i + 1, hi⟩) else 0)) +
      dirStep (dTop ⟨0, hM⟩) (dLeft ⟨N - 1, by omega⟩) -
      (∑ j ∈ Finset.range (N - 1),
        (if hj : j + 1 < N then dirStep (dLeft ⟨j, by omega⟩) (dLeft ⟨j + 1, hj⟩) else 0)) : ℤ) : ℝ)) = 0 := by
      exact_mod_cast hwind_zero
    simp only [Int.cast_add, Int.cast_sub] at this; exact this
  rw [Complex.sub_im, Complex.sub_im, hR_seg, Complex.sub_im, hT_chain, hL_chain]
  have heq1 : (T : ℂ) * I + (b : ℂ) * 1 = (b : ℂ) + (T : ℂ) * I := by ring
  have heq2 : (T : ℂ) * I + (a : ℂ) * 1 = (a : ℂ) + (T : ℂ) * I := by ring
  rw [heq1, heq2, him_b0, him_a0] at *
  have hpi_mul : (dirStep 0 (dTop ⟨M - 1, by omega⟩) : ℝ) * (Real.pi / 4) -
      ((∑ i ∈ Finset.range (M - 1),
        (if hi : i + 1 < M then dirStep (dTop ⟨i, by omega⟩) (dTop ⟨i + 1, hi⟩) else 0) : ℤ) : ℝ) * (Real.pi / 4) +
      (dirStep (dTop ⟨0, hM⟩) (dLeft ⟨N - 1, by omega⟩) : ℝ) * (Real.pi / 4) -
      ((∑ j ∈ Finset.range (N - 1),
        (if hj : j + 1 < N then dirStep (dLeft ⟨j, by omega⟩) (dLeft ⟨j + 1, hj⟩) else 0) : ℤ) : ℝ) * (Real.pi / 4) = 0 := by
    linear_combination (Real.pi / 4) * hwindR
  linarith [hj_tr, hj_tl, hpi_mul]

end B5Step4C


namespace B5Step4D2

open Complex

def S : ℤ := 1000000000000
noncomputable def SR : ℝ := (S : ℝ)

lemma S_pos : (0 : ℤ) < S := by decide
lemma SR_pos : (0 : ℝ) < SR := by unfold SR S; norm_num
lemma SR_val : SR = (1000000000000 : ℝ) := by unfold SR S; norm_num

noncomputable def toR (a : ℤ) : ℝ := (a : ℝ) / SR
noncomputable def toC (r i : ℤ) : ℂ := (toR r : ℂ) + (toR i : ℂ) * I

lemma toC_re (r i : ℤ) : (toC r i).re = toR r := by
  simp [toC]

lemma toC_im (r i : ℤ) : (toC r i).im = toR i := by
  simp [toC]

lemma toC_zero : toC 0 0 = 0 := by
  simp [toC, toR]

lemma toC_one : toC S 0 = 1 := by
  apply Complex.ext <;> simp [toC, toR, SR, S]

lemma toC_add (r1 i1 r2 i2 : ℤ) : toC (r1 + r2) (i1 + i2) = toC r1 i1 + toC r2 i2 := by
  apply Complex.ext <;> simp [toC, toR, add_div]

lemma toC_sub (r1 i1 r2 i2 : ℤ) : toC (r1 - r2) (i1 - i2) = toC r1 i1 - toC r2 i2 := by
  apply Complex.ext <;> simp [toC, toR, sub_div]

lemma toC_neg (r i : ℤ) : toC (-r) (-i) = -toC r i := by
  apply Complex.ext <;> simp [toC, toR, neg_div]

lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have h1 : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : z.re * z.re = |z.re| ^ 2 := by rw [sq_abs]; ring
    have him : z.im * z.im = |z.im| ^ 2 := by rw [sq_abs]; ring
    nlinarith [abs_nonneg z.re, abs_nonneg z.im]
  nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

-- ### 1. Exact `Int.ediv` rounding & fixed-point complex arithmetic

lemma ediv_bounds (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) < ((a / b : ℤ) : ℝ) + 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmod_nn : (0 : ℤ) ≤ a % b := Int.emod_nonneg a (by omega)
  have hmod_lt : a % b < b := Int.emod_lt_of_pos a hb
  have hdiv_eq : (a : ℝ) = ((b : ℝ) * ((a / b : ℤ) : ℝ)) + ((a % b : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a b).symm
  have hmod_nnR : (0 : ℝ) ≤ ((a % b : ℤ) : ℝ) := by exact_mod_cast hmod_nn
  have hmod_ltR : ((a % b : ℤ) : ℝ) < (b : ℝ) := by exact_mod_cast hmod_lt
  constructor
  · rw [le_div_iff₀ hbR]; linarith
  · rw [div_lt_iff₀ hbR]; linarith

lemma abs_ediv_sub_le (a b : ℤ) (hb : 0 < b) :
    |((a / b : ℤ) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  have ⟨h1, h2⟩ := ediv_bounds a b hb
  rw [abs_le]; constructor <;> linarith

lemma abs_toR_ediv_sub_le (a b : ℤ) (hb : 0 < b) :
    |toR (a / b) - ((a : ℝ) / (b : ℝ)) / SR| ≤ 1 / SR := by
  unfold toR
  have h := abs_ediv_sub_le a b hb
  rw [← sub_div, abs_div, abs_of_pos SR_pos]
  exact div_le_div_of_nonneg_right h SR_pos.le

def cmulR (ar ai br bi : ℤ) : ℤ := (ar * br - ai * bi) / S
def cmulI (ar ai br bi : ℤ) : ℤ := (ar * bi + ai * br) / S

def cdivR (ar ai br bi : ℤ) : ℤ := ((ar * br + ai * bi) * S) / (br * br + bi * bi)
def cdivI (ar ai br bi : ℤ) : ℤ := ((ai * br - ar * bi) * S) / (br * br + bi * bi)

lemma norm_toC_cmul_sub_le (ar ai br bi : ℤ) :
    ‖toC (cmulR ar ai br bi) (cmulI ar ai br bi) - toC ar ai * toC br bi‖ ≤ 2 / SR := by
  refine le_trans (norm_le_abs_re_add_abs_im _) ?_
  have hre : (toC (cmulR ar ai br bi) (cmulI ar ai br bi) - toC ar ai * toC br bi).re =
      toR (cmulR ar ai br bi) - (((ar * br - ai * bi : ℤ) : ℝ) / SR) / SR := by
    simp only [Complex.sub_re, toC_re, Complex.mul_re, toC_im, toR, SR]
    push_cast; ring
  have him : (toC (cmulR ar ai br bi) (cmulI ar ai br bi) - toC ar ai * toC br bi).im =
      toR (cmulI ar ai br bi) - (((ar * bi + ai * br : ℤ) : ℝ) / SR) / SR := by
    simp only [Complex.sub_im, toC_im, Complex.mul_im, toC_re, toR, SR]
    push_cast; ring
  rw [hre, him]
  have h1 := abs_toR_ediv_sub_le (ar * br - ai * bi) S S_pos
  have h2 := abs_toR_ediv_sub_le (ar * bi + ai * br) S S_pos
  have hS : (S : ℝ) = SR := rfl
  rw [hS] at h1 h2
  dsimp [cmulR, cmulI] at *
  have hadd : (1 : ℝ) / SR + 1 / SR = 2 / SR := by ring
  linarith [h1, h2, hadd]

lemma norm_cmul_approx {ar ai br bi : ℤ} {z w : ℂ} {ez ew : ℝ}
    (hz : ‖toC ar ai - z‖ ≤ ez) (hw : ‖toC br bi - w‖ ≤ ew) :
    ‖toC (cmulR ar ai br bi) (cmulI ar ai br bi) - z * w‖ ≤
      ‖w‖ * ez + (‖z‖ + ez) * ew + 2 / SR := by
  have h1 := norm_toC_cmul_sub_le ar ai br bi
  have hza : ‖toC ar ai‖ ≤ ‖z‖ + ez := by
    have := norm_sub_norm_le (toC ar ai) z; linarith
  have hdecomp : toC ar ai * toC br bi - z * w = (toC ar ai - z) * w + toC ar ai * (toC br bi - w) := by ring
  have h2 : ‖toC ar ai * toC br bi - z * w‖ ≤ ‖w‖ * ez + (‖z‖ + ez) * ew := by
    rw [hdecomp]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul, mul_comm ‖toC ar ai - z‖ ‖w‖]
    exact add_le_add (mul_le_mul_of_nonneg_left hz (norm_nonneg w))
      (mul_le_mul hza hw (norm_nonneg _) (by linarith [norm_nonneg (toC ar ai)]))
  have h3 : toC (cmulR ar ai br bi) (cmulI ar ai br bi) - z * w =
      (toC (cmulR ar ai br bi) (cmulI ar ai br bi) - toC ar ai * toC br bi) + (toC ar ai * toC br bi - z * w) := by ring
  rw [h3]
  exact le_trans (norm_add_le _ _) (by linarith)

lemma norm_toC_cdiv_sub_le (ar ai br bi : ℤ) (hd : 0 < br * br + bi * bi) :
    ‖toC (cdivR ar ai br bi) (cdivI ar ai br bi) - toC ar ai / toC br bi‖ ≤ 2 / SR := by
  have hdR : (0 : ℝ) < ((br * br + bi * bi : ℤ) : ℝ) := by exact_mod_cast hd
  have hSRne : SR ≠ 0 := SR_pos.ne'
  have hnsq : Complex.normSq (toC br bi) = ((br * br + bi * bi : ℤ) : ℝ) / (SR * SR) := by
    rw [Complex.normSq_apply, toC_re, toC_im, toR, toR]
    push_cast; ring
  have hre : (toC (cdivR ar ai br bi) (cdivI ar ai br bi) - toC ar ai / toC br bi).re =
      toR (cdivR ar ai br bi) - ((((ar * br + ai * bi) * S : ℤ) : ℝ) / ((br * br + bi * bi : ℤ) : ℝ)) / SR := by
    simp only [Complex.sub_re, Complex.div_re, hnsq, toC_re, toC_im, toR]
    have hS : (S : ℝ) = SR := rfl
    push_cast; rw [hS]
    field_simp [hdR.ne', hSRne]
  have him : (toC (cdivR ar ai br bi) (cdivI ar ai br bi) - toC ar ai / toC br bi).im =
      toR (cdivI ar ai br bi) - ((((ai * br - ar * bi) * S : ℤ) : ℝ) / ((br * br + bi * bi : ℤ) : ℝ)) / SR := by
    simp only [Complex.sub_im, Complex.div_im, hnsq, toC_re, toC_im, toR]
    have hS : (S : ℝ) = SR := rfl
    push_cast; rw [hS]
    field_simp [hdR.ne', hSRne]
  refine le_trans (norm_le_abs_re_add_abs_im _) ?_
  rw [hre, him]
  have h1 := abs_toR_ediv_sub_le ((ar * br + ai * bi) * S) (br * br + bi * bi) hd
  have h2 := abs_toR_ediv_sub_le ((ai * br - ar * bi) * S) (br * br + bi * bi) hd
  dsimp [cdivR, cdivI] at *
  have hadd : (1 : ℝ) / SR + 1 / SR = 2 / SR := by ring
  linarith [h1, h2, hadd]

-- ### 2. Binary Exponentiation `cpowFuel` & Its Rigorous Error Bound

def cpowFuel : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ × ℤ
  | 0, _, _, _, accR, accI => (accR, accI)
  | fuel + 1, e, br, bi, accR, accI =>
    if e == 0 then (accR, accI)
    else
      let (accR', accI') :=
        if e % 2 == 1 then (cmulR accR accI br bi, cmulI accR accI br bi)
        else (accR, accI)
      cpowFuel fuel (e / 2) (cmulR br bi br bi) (cmulI br bi br bi) accR' accI'

lemma cpowFuel_approx : ∀ (fuel e : ℕ) (br bi accR accI : ℤ) (w w0 : ℂ) (eb ea : ℝ),
    e < 2 ^ fuel → ‖w‖ = 1 → ‖w0‖ = 1 →
    0 ≤ eb → 0 ≤ ea →
    ‖toC br bi - w‖ ≤ eb → ‖toC accR accI - w0‖ ≤ ea →
    ea + ((201 / 100 : ℝ) ^ fuel - 1) * (eb + 4 / SR) ≤ 1 / 100 →
    ‖toC (cpowFuel fuel e br bi accR accI).1 (cpowFuel fuel e br bi accR accI).2 - w0 * w ^ e‖ ≤
      ea + ((201 / 100 : ℝ) ^ fuel - 1) * (eb + 4 / SR) := by
  have hSR : 0 < SR := SR_pos
  intro fuel
  induction fuel with
  | zero =>
    intro e br bi accR accI w w0 eb ea he hw hw0 heb hea hbr ha hsmall
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp only [cpowFuel, pow_zero, mul_one, sub_self, zero_mul, add_zero]
    exact ha
  | succ f ih =>
    intro e br bi accR accI w w0 eb ea he hw hw0 heb hea hbr ha hsmall
    unfold cpowFuel
    by_cases he0 : e = 0
    · subst he0
      simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
      have h1 : (1 : ℝ) ≤ (201 / 100 : ℝ) ^ (f + 1) := one_le_pow₀ (by norm_num)
      have hnn : 0 ≤ ((201 / 100 : ℝ) ^ (f + 1) - 1) * (eb + 4 / SR) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hpow_ge : (201 / 100 : ℝ) ≤ (201 / 100 : ℝ) ^ (f + 1) := by
        calc (201 / 100 : ℝ) = (201 / 100 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (201 / 100 : ℝ) ^ (f + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have heb_le : eb ≤ 1 / 100 := by
        have h2 : 0 ≤ 4 / SR := by positivity
        nlinarith
      have hea_le : ea ≤ 1 / 100 := by
        have hnn : 0 ≤ ((201 / 100 : ℝ) ^ (f + 1) - 1) * (eb + 4 / SR) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      -- Squaring step for base b -> b^2
      set b2r := cmulR br bi br bi
      set b2i := cmulI br bi br bi
      set eb' := (201 / 100 : ℝ) * eb + 2 / SR
      have heb'_nn : 0 ≤ eb' := by dsimp [eb']; positivity
      have hb2_err : ‖toC b2r b2i - w ^ 2‖ ≤ eb' := by
        rw [sq]
        have h := norm_cmul_approx hbr hbr
        rw [hw, one_mul] at h
        dsimp [eb']; nlinarith
      have hδ_le : eb' + 4 / SR ≤ (201 / 100 : ℝ) * (eb + 4 / SR) := by
        dsimp [eb']
        have hinv : 0 < SR⁻¹ := inv_pos.mpr hSR
        simp only [div_eq_mul_inv]; linarith
      -- Accumulator step depending on e % 2
      have hdiv_lt : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hw2 : ‖w ^ 2‖ = 1 := by rw [norm_pow, hw, one_pow]
      have hpowf_ge : (1 : ℝ) ≤ (201 / 100 : ℝ) ^ f := one_le_pow₀ (by norm_num)
      by_cases hodd : e % 2 = 1
      · have hmod_t : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod_t, ↓reduceIte]
        set a'r := cmulR accR accI br bi
        set a'i := cmulI accR accI br bi
        set ea' := ea + (101 / 100 : ℝ) * eb + 2 / SR
        have hea'_nn : 0 ≤ ea' := by dsimp [ea']; positivity
        have ha'_err : ‖toC a'r a'i - w0 * w‖ ≤ ea' := by
          have h := norm_cmul_approx ha hbr
          rw [hw, hw0, one_mul] at h
          dsimp [ea']; nlinarith
        have hpow_eq : w0 * w ^ e = (w0 * w) * (w ^ 2) ^ (e / 2) := by
          rw [← pow_mul, mul_assoc, ← pow_succ']
          congr 2; omega
        have hbud : ea' + ((201 / 100 : ℝ) ^ f - 1) * (eb' + 4 / SR) ≤
            ea + ((201 / 100 : ℝ) ^ (f + 1) - 1) * (eb + 4 / SR) := by
          have h2 : ea' ≤ ea + (101 / 100 : ℝ) * (eb + 4 / SR) := by
            dsimp [ea']
            have hinv : 0 < SR⁻¹ := inv_pos.mpr hSR
            simp only [div_eq_mul_inv]; linarith
          have h3 : ((201 / 100 : ℝ) ^ f - 1) * (eb' + 4 / SR) ≤
              ((201 / 100 : ℝ) ^ f - 1) * ((201 / 100 : ℝ) * (eb + 4 / SR)) :=
            mul_le_mul_of_nonneg_left hδ_le (by linarith)
          have h4 : (201 / 100 : ℝ) ^ (f + 1) = (201 / 100 : ℝ) * (201 / 100 : ℝ) ^ f := by ring
          rw [h4]; linarith
        rw [hpow_eq]
        exact le_trans (ih (e / 2) b2r b2i a'r a'i (w ^ 2) (w0 * w) eb' ea' hdiv_lt hw2
          (by rw [norm_mul, hw0, hw, mul_one]) heb'_nn hea'_nn hb2_err ha'_err (le_trans hbud hsmall)) hbud
      · have hmod_f : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod_f, Bool.false_eq_true, ↓reduceIte]
        have hpow_eq : w0 * w ^ e = w0 * (w ^ 2) ^ (e / 2) := by
          rw [← pow_mul]; congr 2; omega
        have hbud : ea + ((201 / 100 : ℝ) ^ f - 1) * (eb' + 4 / SR) ≤
            ea + ((201 / 100 : ℝ) ^ (f + 1) - 1) * (eb + 4 / SR) := by
          have h3 : ((201 / 100 : ℝ) ^ f - 1) * (eb' + 4 / SR) ≤
              ((201 / 100 : ℝ) ^ f - 1) * ((201 / 100 : ℝ) * (eb + 4 / SR)) :=
            mul_le_mul_of_nonneg_left hδ_le (by linarith)
          have h4 : (201 / 100 : ℝ) ^ (f + 1) = (201 / 100 : ℝ) * (201 / 100 : ℝ) ^ f := by ring
          rw [h4]
          nlinarith [show (0 : ℝ) ≤ eb + 4 / SR by positivity]
        rw [hpow_eq]
        exact le_trans (ih (e / 2) b2r b2i accR accI (w ^ 2) w0 eb' ea hdiv_lt hw2 hw0
          heb'_nn hea hb2_err ha (le_trans hbud hsmall)) hbud

-- ### 3. Mercator Series for `log`, Integer Root Powers, and Degree-6 Taylor for `cos`/`sin`

lemma abs_log_div_sub_mercator_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    0 ≤ Real.log ((1 + x) / (1 - x)) - 2 * ∑ j ∈ Finset.range K, x ^ (2 * j + 1) / (2 * j + 1 : ℝ) ∧
    Real.log ((1 + x) / (1 - x)) - 2 * ∑ j ∈ Finset.range K, x ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤
      2 * x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - x ^ 2)) := by
  have hd_log : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hq : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u)) (2 / (1 - t) ^ 2) t := by
      have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hb : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact (ha.div hb h1m.ne').congr_deriv (by field_simp [h1m.ne']; ring)
    have hlog := hq.log (div_pos h1p h1m).ne'
    have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    exact hlog.congr_deriv (by field_simp [h1p.ne', h1m.ne', h1m2]; ring)
  have hcont_log : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (Set.uIcc 0 x) := by
    intro t ht; rw [Set.uIcc_of_le hx0] at ht
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (2 : ℝ)) t).div
      (continuousAt_const.sub (continuousAt_id.pow 2)) hne).continuousWithinAt
  have hint_log : Real.log ((1 + x) / (1 - x)) = ∫ t in (0 : ℝ)..x, 2 / (1 - t ^ 2) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hcont_log.intervalIntegrable
    simp only [add_zero, sub_zero, div_one, Real.log_one, sub_zero] at h
    exact h.symm
  have hint_poly : 2 * ∑ j ∈ Finset.range K, x ^ (2 * j + 1) / (2 * j + 1 : ℝ) =
      ∫ t in (0 : ℝ)..x, 2 * ∑ j ∈ Finset.range K, t ^ (2 * j) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun u : ℝ => u ^ (2 * j + 1) / (2 * j + 1 : ℝ)) (t ^ (2 * j)) t := fun t _ =>
        (((hasDerivAt_id t).pow (2 * j + 1)).div_const (2 * j + 1 : ℝ)).congr_deriv (by
          have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
          simp only [id_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_tsub_cancel_right]
          field_simp [hne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) 0 x)]
      simp [zero_pow (Nat.succ_ne_zero (2 * j))]
    · intro j _; exact Continuous.intervalIntegrable (by fun_prop) 0 x
  have hdiff_eq : Real.log ((1 + x) / (1 - x)) - 2 * ∑ j ∈ Finset.range K, x ^ (2 * j + 1) / (2 * j + 1 : ℝ) =
      ∫ t in (0 : ℝ)..x, 2 * t ^ (2 * K) / (1 - t ^ 2) := by
    rw [hint_log, hint_poly, ← intervalIntegral.integral_sub hcont_log.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) 0 x)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx0] at ht
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hgeom : (∑ j ∈ Finset.range K, (t ^ 2) ^ j) * (1 - t ^ 2) = 1 - (t ^ 2) ^ K := by
      have h := geom_sum_mul (t ^ 2) K
      linarith
    have hpow : ∀ j : ℕ, (t ^ 2) ^ j = t ^ (2 * j) := fun j => (pow_mul t 2 j).symm
    simp_rw [hpow] at hgeom
    field_simp [hne]; linarith
  rw [hdiff_eq]
  have hcont_rem : ContinuousOn (fun t : ℝ => 2 * t ^ (2 * K) / (1 - t ^ 2)) (Set.uIcc 0 x) := by
    intro t ht; rw [Set.uIcc_of_le hx0] at ht
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    exact ((by fun_prop : ContinuousAt (fun u : ℝ => 2 * u ^ (2 * K)) t).div (by fun_prop) hne).continuousWithinAt
  constructor
  · refine intervalIntegral.integral_nonneg hx0 fun t ht => ?_
    have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.1 _)) hden.le
  · have hden_x : 0 < 1 - x ^ 2 := by nlinarith
    have hmono : ∫ t in (0 : ℝ)..x, 2 * t ^ (2 * K) / (1 - t ^ 2) ≤
        ∫ t in (0 : ℝ)..x, (2 / (1 - x ^ 2)) * t ^ (2 * K) := by
      refine intervalIntegral.integral_mono_on hx0 hcont_rem.intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) 0 x) fun t ht => ?_
      have hden_t : 1 - x ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg ht.1 _)) hden_x hden_t
    have heval : ∫ t in (0 : ℝ)..x, (2 / (1 - x ^ 2)) * t ^ (2 * K) =
        2 * x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - x ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun u : ℝ => u ^ (2 * K + 1) / (2 * K + 1 : ℝ)) (t ^ (2 * K)) t := fun t _ =>
        (((hasDerivAt_id t).pow (2 * K + 1)).div_const (2 * K + 1 : ℝ)).congr_deriv (by
          have hne : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
          simp only [id_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_tsub_cancel_right]
          field_simp [hne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) 0 x)]
      simp only [zero_pow (Nat.succ_ne_zero (2 * K)), zero_div, sub_zero]
      rw [div_mul_div_comm, mul_comm (1 - x ^ 2)]
    linarith

def mercatorLogRatioGo (q q2 : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, _, acc => acc
  | k + 1, qpow, acc =>
    let idx : ℤ := 2 * (14 - (k + 1) : ℕ) + 1
    mercatorLogRatioGo q q2 k (qpow * q2) (acc + (2 * S) / (idx * qpow))

def mercatorLogRatio (m : ℕ) : ℤ :=
  let q : ℤ := 2 * (m : ℤ) + 1
  mercatorLogRatioGo q (q * q) 14 q 0

lemma mercatorLogRatio_approx {m : ℕ} (hm : 1 ≤ m) :
    |Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) - toR (mercatorLogRatio m)| ≤ 15 / SR := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set q : ℤ := 2 * (m : ℤ) + 1
  have hq3 : (3 : ℤ) ≤ q := by dsimp [q]; omega
  set x : ℝ := 1 / (q : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx3 : x ≤ 1 / 3 := by
    dsimp [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  have hx1 : x < 1 := by linarith
  have hrat : ((1 + x) / (1 - x) : ℝ) = ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
    dsimp [x, q]; push_cast
    have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by linarith
    have h2 : (m : ℝ) ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hmerc := abs_log_div_sub_mercator_le hx0 hx1 14
  rw [hrat] at hmerc
  have hrem_le : 2 * x ^ (2 * 14 + 1) / ((2 * (14 : ℕ) + 1 : ℝ) * (1 - x ^ 2)) ≤ 1 / SR := by
    have hxpow : x ^ 29 ≤ (1 / 3 : ℝ) ^ 29 := pow_le_pow_left₀ hx0 hx3 29
    have hden : (8 / 9 : ℝ) ≤ 1 - x ^ 2 := by nlinarith
    have h1 : 2 * x ^ 29 / (29 * (1 - x ^ 2)) ≤ 2 * (1 / 3 : ℝ) ^ 29 / (29 * (8 / 9)) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
    have h2 : 2 * (1 / 3 : ℝ) ^ 29 / (29 * (8 / 9)) ≤ 1 / SR := by rw [SR_val]; norm_num
    have h3 : (2 * (14 : ℕ) + 1 : ℝ) = 29 := by norm_num
    rw [show 2 * 14 + 1 = 29 by omega, h3]
    exact le_trans h1 h2
  -- Show go loop computes ∑_{j=0}^{13} (2*S) / ((2j+1) * q^{2j+1})
  have hgo : ∀ (rem : ℕ) (hrem : rem ≤ 14) (acc : ℤ),
      mercatorLogRatioGo q (q * q) rem (q ^ (2 * (14 - rem) + 1)) acc =
        acc + ∑ j ∈ Finset.Ico (14 - rem) 14, (2 * S) / ((2 * (j : ℤ) + 1) * q ^ (2 * j + 1)) := by
    intro rem
    induction rem with
    | zero => intro _ acc; simp [mercatorLogRatioGo]
    | succ k ih =>
      intro hk acc
      unfold mercatorLogRatioGo
      have hpow : q ^ (2 * (14 - (k + 1)) + 1) * (q * q) = q ^ (2 * (14 - k) + 1) := by
        rw [show q * q = q ^ 2 by ring, ← pow_add]
        congr 1; omega
      rw [hpow, ih (by omega)]
      have hico : Finset.Ico (14 - (k + 1)) 14 = insert (14 - (k + 1)) (Finset.Ico (14 - k) 14) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      ring
  have hval : mercatorLogRatio m =
      ∑ j ∈ Finset.range 14, (2 * S) / ((2 * (j : ℤ) + 1) * q ^ (2 * j + 1)) := by
    unfold mercatorLogRatio
    have h := hgo 14 le_rfl 0
    simpa [q] using h
  have hdiff_sum : |2 * (∑ j ∈ Finset.range 14, x ^ (2 * j + 1) / (2 * j + 1 : ℝ)) - toR (mercatorLogRatio m)| ≤
      14 / SR := by
    rw [hval, toR, Int.cast_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ j ∈ Finset.range 14,
          |2 * (x ^ (2 * j + 1) / (2 * j + 1 : ℝ)) - (((2 * S) / ((2 * (j : ℤ) + 1) * q ^ (2 * j + 1)) : ℤ) : ℝ) / SR|
        ≤ ∑ _j ∈ Finset.range 14, (1 / SR) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hden_pos : (0 : ℤ) < (2 * (j : ℤ) + 1) * q ^ (2 * j + 1) := by
            have hqpos : (0 : ℤ) < q := by omega
            exact mul_pos (by omega) (pow_pos hqpos _)
          have h1 := abs_toR_ediv_sub_le (2 * S) ((2 * (j : ℤ) + 1) * q ^ (2 * j + 1)) hden_pos
          unfold toR at h1
          have heq : 2 * (x ^ (2 * j + 1) / (2 * j + 1 : ℝ)) =
              (((2 * S : ℤ) : ℝ) / (((2 * (j : ℤ) + 1) * q ^ (2 * j + 1) : ℤ) : ℝ)) / SR := by
            dsimp [x]; push_cast
            have hS : (S : ℝ) = SR := rfl
            rw [hS, one_div_pow]
            have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
            have hjne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hqne, hjne, SR_pos.ne']
          rw [heq, abs_sub_comm]
          exact h1
      _ = 14 / SR := by simp [div_eq_mul_inv]
  rw [abs_le] at hdiff_sum ⊢
  have hadd : (1 : ℝ) / SR + 14 / SR = 15 / SR := by ring
  constructor <;> linarith [hmerc.1, hmerc.2, hrem_le, hdiff_sum.1, hdiff_sum.2, hadd]

-- Integer-root power approximation: a^q * n^p <= S^q <= (a+1)^q * n^p -> |n^{-p/q} - a/S| <= 1/S
lemma pow_root_approx {n p q : ℕ} {a : ℤ} (hn : 0 < n) (hq : 0 < q) (ha : 0 ≤ a)
    (hlo : a ^ q * (n : ℤ) ^ p ≤ S ^ q) (hhi : S ^ q ≤ (a + 1) ^ q * (n : ℤ) ^ p) :
    |((n : ℝ) ^ (-(p : ℝ) / (q : ℝ))) - toR a| ≤ 1 / SR := by
  have hSR : 0 < SR := SR_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hloR : (a : ℝ) ^ q * (n : ℝ) ^ p ≤ SR ^ q := by
    have : ((a ^ q * (n : ℤ) ^ p : ℤ) : ℝ) ≤ ((S ^ q : ℤ) : ℝ) := by exact_mod_cast hlo
    simpa [SR] using this
  have hhiR : SR ^ q ≤ ((a : ℝ) + 1) ^ q * (n : ℝ) ^ p := by
    have : ((S ^ q : ℤ) : ℝ) ≤ (((a + 1) ^ q * (n : ℤ) ^ p : ℤ) : ℝ) := by exact_mod_cast hhi
    simpa [SR] using this
  have hpow_q : ((n : ℝ) ^ (-(p : ℝ) / (q : ℝ))) ^ q = ((n : ℝ) ^ p)⁻¹ := by
    rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hnR.le,
      show -(p : ℝ) / (q : ℝ) * (q : ℝ) = -(p : ℝ) by field_simp [hqR],
      Real.rpow_neg hnR.le, Real.rpow_natCast]
  have h1 : toR a ≤ (n : ℝ) ^ (-(p : ℝ) / (q : ℝ)) := by
    refine le_of_pow_le_pow_left₀ hq.ne' (Real.rpow_nonneg hnR.le _) ?_
    rw [hpow_q, toR, div_pow, div_le_iff₀ (pow_pos SR_pos q),
      ← div_eq_inv_mul, le_div_iff₀ (pow_pos hnR p)]
    exact hloR
  have h2 : (n : ℝ) ^ (-(p : ℝ) / (q : ℝ)) ≤ toR a + 1 / SR := by
    refine le_of_pow_le_pow_left₀ hq.ne' (by unfold toR; positivity) ?_
    rw [hpow_q, toR, ← add_div, div_pow, le_div_iff₀ (pow_pos SR_pos q),
      inv_mul_le_iff₀ (pow_pos hnR p), mul_comm ((n : ℝ) ^ p)]
    exact hhiR
  rw [abs_le]; constructor <;> linarith

-- ### 4. Degree-6 Taylor Bounds for `cos` and `sin`, and `mkStep128` Soundness

lemma cos_sin_taylor6_bounds {θ : ℝ} (h0 : 0 ≤ θ) :
    |Real.cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720)| ≤ θ ^ 8 / 40320 ∧
    |Real.sin θ - (θ - θ ^ 3 / 6 + θ ^ 5 / 120)| ≤ θ ^ 7 / 5040 := by
  -- Iterated FTC chain on [0, θ]:
  -- 1. |cos t| <= 1 => |sin t| <= t => |1 - cos t| <= t^2/2 => |t - sin t| <= t^3/6 => ...
  have h_step : ∀ (f g : ℝ → ℝ) (k : ℕ) (c : ℝ), 0 ≤ c →
      (∀ t ∈ Set.uIcc (0 : ℝ) θ, HasDerivAt f (g t) t) →
      ContinuousOn g (Set.uIcc 0 θ) → f 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) θ, |g t| ≤ c * t ^ k) →
      ∀ t ∈ Set.Icc (0 : ℝ) θ, |f t| ≤ (c / (k + 1 : ℝ)) * t ^ (k + 1) := by
    intro f g k c hc hder hcont hf0 hg t ht
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 θ := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le h0]
      exact Set.Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hder u (hsub hu)) (hcont.mono hsub).intervalIntegrable
    rw [hf0, sub_zero] at hftc
    rw [← hftc]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (f := g) ht.1
    simp only [Real.norm_eq_abs] at h1
    have h2 : ∫ u in (0 : ℝ)..t, |g u| ≤ ∫ u in (0 : ℝ)..t, c * u ^ k := by
      refine intervalIntegral.integral_mono_on ht.1 (hcont.mono hsub).norm.intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) 0 t) fun u hu => hg u ⟨hu.1, le_trans hu.2 ht.2⟩
    have h3 : ∫ u in (0 : ℝ)..t, c * u ^ k = (c / (k + 1 : ℝ)) * t ^ (k + 1) := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ => (c / (k + 1 : ℝ)) * x ^ (k + 1)) (c * u ^ k) u := fun u _ =>
        (((hasDerivAt_id u).pow (k + 1)).const_mul (c / (k + 1 : ℝ))).congr_deriv (by
          have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
          dsimp; push_cast; field_simp [hne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      simp [zero_pow (Nat.succ_ne_zero k)]
    linarith
  have h0_bd : ∀ t ∈ Set.Icc (0 : ℝ) θ, |Real.cos t| ≤ 1 * t ^ 0 := fun t _ => by
    simpa using Real.abs_cos_le_one t
  have h1_bd : ∀ t ∈ Set.Icc (0 : ℝ) θ, |Real.sin t| ≤ (1 : ℝ) * t ^ 1 := by
    have h := h_step Real.sin Real.cos 0 1 (by norm_num) (fun t _ => Real.hasDerivAt_sin t)
      Real.continuous_cos.continuousOn Real.sin_zero h0_bd
    intro t ht; simpa using h t ht
  have h2_bd : ∀ t ∈ Set.Icc (0 : ℝ) θ, |1 - Real.cos t| ≤ (1 / 2) * t ^ 2 := by
    have h := h_step (fun t => 1 - Real.cos t) Real.sin 1 1 (by norm_num)
      (fun t _ => ((Real.hasDerivAt_cos t).const_sub 1).congr_deriv (by ring))
      Real.continuous_sin.continuousOn (by simp) h1_bd
    intro t ht; refine le_trans (h t ht) (le_of_eq ?_); norm_num
  have h3_bd : ∀ t ∈ Set.Icc (0 : ℝ) θ, |t - Real.sin t| ≤ (1 / 6) * t ^ 3 := by
    have h := h_step (fun t => t - Real.sin t) (fun t => 1 - Real.cos t) 2 (1 / 2) (by norm_num)
      (fun t _ => ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)))
      (by fun_prop) (by simp) h2_bd
    intro t ht; refine le_trans (h t ht) (le_of_eq ?_); norm_num
  have h4_bd : ∀ t ∈ Set.Icc (0 : ℝ) θ, |Real.cos t - (1 - t ^ 2 / 2)| ≤ (1 / 24) * t ^ 4 := by
    have h := h_step (fun t => Real.cos t - (1 - t ^ 2 / 2)) (fun t => t - Real.sin t) 3 (1 / 6) (by norm_num)
      (fun t _ => ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_id t).pow 2).div_const 2).const_sub 1)).congr_deriv (by dsimp; ring))
      (by fun_prop) (by simp) h3_bd
    intro t ht; refine le_trans (h t ht) (le_of_eq ?_); norm_num
  have h5_bd : ∀ t ∈ Set.Icc (0 : ℝ) θ, |Real.sin t - (t - t ^ 3 / 6)| ≤ (1 / 120) * t ^ 5 := by
    have h := h_step (fun t => Real.sin t - (t - t ^ 3 / 6)) (fun t => Real.cos t - (1 - t ^ 2 / 2)) 4 (1 / 24) (by norm_num)
      (fun t _ => ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6))).congr_deriv (by dsimp; ring))
      (by fun_prop) (by simp) h4_bd
    intro t ht; refine le_trans (h t ht) (le_of_eq ?_); norm_num
  have h6_bd : ∀ t ∈ Set.Icc (0 : ℝ) θ, |(1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t| ≤ (1 / 720) * t ^ 6 := by
    have h := h_step (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (fun t => Real.sin t - (t - t ^ 3 / 6)) 5 (1 / 120) (by norm_num)
      (fun t _ => ((((((hasDerivAt_id t).pow 2).div_const 2).const_sub 1).add
        (((hasDerivAt_id t).pow 4).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by dsimp; ring))
      (by fun_prop) (by simp) h5_bd
    intro t ht; refine le_trans (h t ht) (le_of_eq ?_); norm_num
  have h7_bd : ∀ t ∈ Set.Icc (0 : ℝ) θ, |(t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t| ≤ (1 / 5040) * t ^ 7 := by
    have h := h_step (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) 6 (1 / 720) (by norm_num)
      (fun t _ => ((((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6)).add
        (((hasDerivAt_id t).pow 5).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by dsimp; ring))
      (by fun_prop) (by simp) h6_bd
    intro t ht; refine le_trans (h t ht) (le_of_eq ?_); norm_num
  have h8_bd : ∀ t ∈ Set.Icc (0 : ℝ) θ, |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)| ≤ (1 / 40320) * t ^ 8 := by
    have h := h_step (fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) 7 (1 / 5040) (by norm_num)
      (fun t _ => ((Real.hasDerivAt_cos t).sub ((((((hasDerivAt_id t).pow 2).div_const 2).const_sub 1).add
        (((hasDerivAt_id t).pow 4).div_const 24)).sub (((hasDerivAt_id t).pow 6).div_const 720))).congr_deriv (by dsimp; ring))
      (by fun_prop) (by simp) h7_bd
    intro t ht; refine le_trans (h t ht) (le_of_eq ?_); norm_num
  refine ⟨by have := h8_bd θ ⟨h0, le_rfl⟩; linarith, ?_⟩
  rw [abs_sub_comm]; have := h7_bd θ ⟨h0, le_rfl⟩; linarith

def mkStep128 (logn : ℤ) : ℤ × ℤ :=
  let th := logn / 128
  let t2 := (th * th) / S
  let t3 := (t2 * th) / S
  let t4 := (t2 * t2) / S
  let t5 := (t4 * th) / S
  let t6 := (t4 * t2) / S
  let c := S - t2 / 2 + t4 / 24 - t6 / 720
  let s := th - t3 / 6 + t5 / 120
  (c, -s)

lemma mkStep128_approx {logn : ℤ} {x : ℝ} (hlog0 : 0 ≤ logn) (hlog_hi : logn ≤ 6 * S)
    (hx : |x - toR logn| ≤ 200 / SR) :
    ‖toC (mkStep128 logn).1 (mkStep128 logn).2 - Complex.exp ((-(x / 128 : ℝ) : ℂ) * I)‖ ≤ 25 / SR := by
  have hinv : 0 < SR⁻¹ := inv_pos.mpr SR_pos
  set th := logn / 128
  set thR := toR th
  have hth0 : 0 ≤ th := Int.ediv_nonneg hlog0 (by decide)
  have hthR0 : 0 ≤ thR := div_nonneg (by exact_mod_cast hth0) SR_pos.le
  have hth_hi : thR ≤ 5 / 100 := by
    have h1 : (th : ℝ) ≤ (logn : ℝ) / 128 := (ediv_bounds logn 128 (by decide)).1
    have h2 : (logn : ℝ) ≤ 6 * SR := by
      have h : (logn : ℝ) ≤ ((6 * S : ℤ) : ℝ) := by exact_mod_cast hlog_hi
      push_cast at h; exact h
    dsimp [thR, toR]
    rw [div_le_iff₀ SR_pos]
    linarith [SR_pos]
  have hth_x : |x / 128 - thR| ≤ 3 / SR := by
    have h1 := abs_toR_ediv_sub_le logn 128 (by decide)
    have h2 : |x / 128 - toR logn / 128| ≤ (200 / SR) / 128 := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
      exact div_le_div_of_nonneg_right hx (by norm_num)
    have h3 : |x / 128 - thR| ≤ |x / 128 - toR logn / 128| + |toR logn / 128 - thR| := by
      have : x / 128 - thR = (x / 128 - toR logn / 128) + (toR logn / 128 - thR) := by ring
      rw [this]; exact abs_add_le _ _
    have h4 : |toR logn / 128 - thR| ≤ 1 / SR := by
      rw [abs_sub_comm]; simpa [thR, toR, div_div, mul_comm (128 : ℝ) SR] using h1
    have h5 : (200 / SR) / 128 + 1 / SR ≤ 3 / SR := by simp only [div_eq_mul_inv]; linarith
    linarith
  -- Track rounding errors of t2..t6:
  set t2 := (th * th) / S
  set t3 := (t2 * th) / S
  set t4 := (t2 * t2) / S
  set t5 := (t4 * th) / S
  set t6 := (t4 * t2) / S
  have ht2_nn : 0 ≤ t2 := Int.ediv_nonneg (mul_nonneg hth0 hth0) S_pos.le
  have ht4_nn : 0 ≤ t4 := Int.ediv_nonneg (mul_nonneg ht2_nn ht2_nn) S_pos.le
  have hmul_div : ∀ a b : ℤ, |toR ((a * b) / S) - toR a * toR b| ≤ 1 / SR := fun a b => by
    have h := abs_toR_ediv_sub_le (a * b) S S_pos
    have heq : (((a * b : ℤ) : ℝ) / (S : ℝ)) / SR = toR a * toR b := by
      unfold toR; push_cast; rw [show (S : ℝ) = SR by rfl]; ring
    rwa [heq] at h
  have h1SR_nn : (0 : ℝ) ≤ 1 / SR := div_nonneg (by norm_num) SR_pos.le
  have h2SR_nn : (0 : ℝ) ≤ 2 / SR := div_nonneg (by norm_num) SR_pos.le
  have ht2_e : |toR t2 - thR ^ 2| ≤ 1 / SR := by
    rw [sq]; exact hmul_div th th
  have ht3_e : |toR t3 - thR ^ 3| ≤ 2 / SR := by
    have h1 : |toR t3 - toR t2 * thR| ≤ 1 / SR := hmul_div t2 th
    have h2 : |toR t2 * thR - thR ^ 3| ≤ (1 / SR) * (5 / 100) := by
      rw [show toR t2 * thR - thR ^ 3 = (toR t2 - thR ^ 2) * thR by ring, abs_mul, abs_of_nonneg hthR0]
      exact mul_le_mul ht2_e hth_hi hthR0 h1SR_nn
    have h3 : toR t3 - thR ^ 3 = (toR t3 - toR t2 * thR) + (toR t2 * thR - thR ^ 3) := by ring
    have h4 : 1 / SR + (1 / SR) * (5 / 100) ≤ 2 / SR := by simp only [div_eq_mul_inv]; linarith
    rw [h3]; linarith [abs_add_le (toR t3 - toR t2 * thR) (toR t2 * thR - thR ^ 3)]
  have ht4_e : |toR t4 - thR ^ 4| ≤ 2 / SR := by
    have h1 : |toR t4 - toR t2 * toR t2| ≤ 1 / SR := hmul_div t2 t2
    have ht2_hi : |toR t2 + thR ^ 2| ≤ 1 / 10 := by
      have : toR t2 ≤ thR ^ 2 + 1 / SR := by linarith [(abs_le.mp ht2_e).2]
      have ht2R_nn : 0 ≤ toR t2 := div_nonneg (by exact_mod_cast ht2_nn) SR_pos.le
      rw [abs_of_nonneg (by positivity)]
      have hSR : 1 / SR ≤ 1 / 1000 := by rw [SR_val]; norm_num
      nlinarith
    have h2 : |toR t2 * toR t2 - thR ^ 4| ≤ (1 / 10) * (1 / SR) := by
      rw [show toR t2 * toR t2 - thR ^ 4 = (toR t2 + thR ^ 2) * (toR t2 - thR ^ 2) by ring, abs_mul]
      exact mul_le_mul ht2_hi ht2_e (abs_nonneg _) (by norm_num)
    have h3 : toR t4 - thR ^ 4 = (toR t4 - toR t2 * toR t2) + (toR t2 * toR t2 - thR ^ 4) := by ring
    have h4 : 1 / SR + (1 / 10) * (1 / SR) ≤ 2 / SR := by simp only [div_eq_mul_inv]; linarith
    rw [h3]; linarith [abs_add_le (toR t4 - toR t2 * toR t2) (toR t2 * toR t2 - thR ^ 4)]
  have ht5_e : |toR t5 - thR ^ 5| ≤ 2 / SR := by
    have h1 : |toR t5 - toR t4 * thR| ≤ 1 / SR := hmul_div t4 th
    have h2 : |toR t4 * thR - thR ^ 5| ≤ (2 / SR) * (5 / 100) := by
      rw [show toR t4 * thR - thR ^ 5 = (toR t4 - thR ^ 4) * thR by ring, abs_mul, abs_of_nonneg hthR0]
      exact mul_le_mul ht4_e hth_hi hthR0 h2SR_nn
    have h3 : toR t5 - thR ^ 5 = (toR t5 - toR t4 * thR) + (toR t4 * thR - thR ^ 5) := by ring
    have h4 : 1 / SR + (2 / SR) * (5 / 100) ≤ 2 / SR := by simp only [div_eq_mul_inv]; linarith
    rw [h3]; linarith [abs_add_le (toR t5 - toR t4 * thR) (toR t4 * thR - thR ^ 5)]
  have ht6_e : |toR t6 - thR ^ 6| ≤ 2 / SR := by
    have h1 : |toR t6 - toR t4 * toR t2| ≤ 1 / SR := hmul_div t4 t2
    have ht4_hi : |toR t4| ≤ 1 / 10 := by
      have : toR t4 ≤ thR ^ 4 + 2 / SR := by linarith [(abs_le.mp ht4_e).2]
      have ht4R_nn : 0 ≤ toR t4 := div_nonneg (by exact_mod_cast ht4_nn) SR_pos.le
      rw [abs_of_nonneg ht4R_nn]
      have hSR : 2 / SR ≤ 1 / 1000 := by rw [SR_val]; norm_num
      have hth4 : thR ^ 4 ≤ (5 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hthR0 hth_hi 4
      linarith [show (5 / 100 : ℝ) ^ 4 ≤ 1 / 1000 by norm_num]
    have h2 : |toR t4 * toR t2 - thR ^ 6| ≤ (1 / 10) * (1 / SR) + (2 / SR) * (1 / 100) := by
      have hd : toR t4 * toR t2 - thR ^ 6 = toR t4 * (toR t2 - thR ^ 2) + (toR t4 - thR ^ 4) * thR ^ 2 := by ring
      rw [hd]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg thR)]
      exact add_le_add (mul_le_mul ht4_hi ht2_e (abs_nonneg _) (by norm_num))
        (mul_le_mul ht4_e (by nlinarith) (sq_nonneg _) h2SR_nn)
    have h3 : toR t6 - thR ^ 6 = (toR t6 - toR t4 * toR t2) + (toR t4 * toR t2 - thR ^ 6) := by ring
    have h4 : 1 / SR + ((1 / 10) * (1 / SR) + (2 / SR) * (1 / 100)) ≤ 2 / SR := by simp only [div_eq_mul_inv]; linarith
    rw [h3]; linarith [abs_add_le (toR t6 - toR t4 * toR t2) (toR t4 * toR t2 - thR ^ 6)]
  -- Combine into cos and sin bounds:
  have ⟨htay_c, htay_s⟩ := cos_sin_taylor6_bounds hthR0
  have hrem_c : thR ^ 8 / 40320 ≤ 1 / SR := by
    have h1 : thR ^ 8 ≤ (5 / 100 : ℝ) ^ 8 := pow_le_pow_left₀ hthR0 hth_hi 8
    rw [SR_val]; linarith [show (5 / 100 : ℝ) ^ 8 / 40320 ≤ 1 / 1000000000000 by norm_num]
  have hrem_s : thR ^ 7 / 5040 ≤ 1 / SR := by
    have h1 : thR ^ 7 ≤ (5 / 100 : ℝ) ^ 7 := pow_le_pow_left₀ hthR0 hth_hi 7
    rw [SR_val]; linarith [show (5 / 100 : ℝ) ^ 7 / 5040 ≤ 1 / 1000000000000 by norm_num]
  have hcos_lip : |Real.cos (x / 128) - Real.cos thR| ≤ 3 / SR :=
    le_trans (Real.abs_cos_sub_cos_le _ _) hth_x
  have hsin_lip : |Real.sin (x / 128) - Real.sin thR| ≤ 3 / SR :=
    le_trans (Real.abs_sin_sub_sin_le _ _) hth_x
  have hd2 := abs_toR_ediv_sub_le t2 2 (by decide)
  have hd4 := abs_toR_ediv_sub_le t4 24 (by decide)
  have hd6 := abs_toR_ediv_sub_le t6 720 (by decide)
  have hd3 := abs_toR_ediv_sub_le t3 6 (by decide)
  have hd5 := abs_toR_ediv_sub_le t5 120 (by decide)
  have hre_err : |toR (mkStep128 logn).1 - Real.cos (x / 128)| ≤ 12 / SR := by
    have hrew : toR (mkStep128 logn).1 = 1 - toR (t2 / 2) + toR (t4 / 24) - toR (t6 / 720) := by
      have hS : (S : ℝ) = SR := rfl
      unfold mkStep128 toR; dsimp only [th, t2, t3, t4, t5, t6]
      simp only [Int.cast_sub, Int.cast_add, hS]
      field_simp [SR_pos.ne']
    rw [hrew]
    have hpoly : |(1 - toR (t2 / 2) + toR (t4 / 24) - toR (t6 / 720)) - (1 - thR ^ 2 / 2 + thR ^ 4 / 24 - thR ^ 6 / 720)| ≤ 8 / SR := by
      have ha : |toR (t2 / 2) - thR ^ 2 / 2| ≤ 2 / SR := by
        have : toR (t2 / 2) - thR ^ 2 / 2 = (toR (t2 / 2) - toR t2 / 2) + (toR t2 - thR ^ 2) / 2 := by ring
        rw [this]
        have h1 : |toR (t2 / 2) - toR t2 / 2| ≤ 1 / SR := by
          simpa [toR, div_div, mul_comm (2 : ℝ) SR] using hd2
        have h2 : |(toR t2 - thR ^ 2) / 2| ≤ (1 / SR) / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        have h3 : 1 / SR + (1 / SR) / 2 ≤ 2 / SR := by simp only [div_eq_mul_inv]; linarith
        linarith [abs_add_le (toR (t2 / 2) - toR t2 / 2) ((toR t2 - thR ^ 2) / 2)]
      have hb : |toR (t4 / 24) - thR ^ 4 / 24| ≤ 2 / SR := by
        have : toR (t4 / 24) - thR ^ 4 / 24 = (toR (t4 / 24) - toR t4 / 24) + (toR t4 - thR ^ 4) / 24 := by ring
        rw [this]
        have h1 : |toR (t4 / 24) - toR t4 / 24| ≤ 1 / SR := by
          simpa [toR, div_div, mul_comm (24 : ℝ) SR] using hd4
        have h2 : |(toR t4 - thR ^ 4) / 24| ≤ (2 / SR) / 24 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]; linarith
        have h3 : 1 / SR + (2 / SR) / 24 ≤ 2 / SR := by simp only [div_eq_mul_inv]; linarith
        linarith [abs_add_le (toR (t4 / 24) - toR t4 / 24) ((toR t4 - thR ^ 4) / 24)]
      have hc : |toR (t6 / 720) - thR ^ 6 / 720| ≤ 2 / SR := by
        have : toR (t6 / 720) - thR ^ 6 / 720 = (toR (t6 / 720) - toR t6 / 720) + (toR t6 - thR ^ 6) / 720 := by ring
        rw [this]
        have h1 : |toR (t6 / 720) - toR t6 / 720| ≤ 1 / SR := by
          simpa [toR, div_div, mul_comm (720 : ℝ) SR] using hd6
        have h2 : |(toR t6 - thR ^ 6) / 720| ≤ (2 / SR) / 720 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 720)]; linarith
        have h3 : 1 / SR + (2 / SR) / 720 ≤ 2 / SR := by simp only [div_eq_mul_inv]; linarith
        linarith [abs_add_le (toR (t6 / 720) - toR t6 / 720) ((toR t6 - thR ^ 6) / 720)]
      have hsum : 2 / SR + 2 / SR + 2 / SR ≤ 8 / SR := by simp only [div_eq_mul_inv]; linarith
      rw [abs_le] at ha hb hc ⊢; constructor <;> linarith
    have hsum : 8 / SR + 1 / SR + 3 / SR = 12 / SR := by ring
    rw [abs_le] at hpoly htay_c hcos_lip ⊢; constructor <;> linarith [hrem_c, hsum]
  have him_err : |toR (mkStep128 logn).2 - (-Real.sin (x / 128))| ≤ 12 / SR := by
    have hrew : toR (mkStep128 logn).2 = -(thR - toR (t3 / 6) + toR (t5 / 120)) := by
      unfold mkStep128 toR; dsimp only [th, t2, t3, t4, t5, t6, thR, toR]
      simp only [Int.cast_neg, Int.cast_add, Int.cast_sub]; ring
    rw [hrew, neg_sub_neg, abs_sub_comm]
    have hpoly : |(thR - toR (t3 / 6) + toR (t5 / 120)) - (thR - thR ^ 3 / 6 + thR ^ 5 / 120)| ≤ 6 / SR := by
      have ha : |toR (t3 / 6) - thR ^ 3 / 6| ≤ 2 / SR := by
        have : toR (t3 / 6) - thR ^ 3 / 6 = (toR (t3 / 6) - toR t3 / 6) + (toR t3 - thR ^ 3) / 6 := by ring
        rw [this]
        have h1 : |toR (t3 / 6) - toR t3 / 6| ≤ 1 / SR := by
          simpa [toR, div_div, mul_comm (6 : ℝ) SR] using hd3
        have h2 : |(toR t3 - thR ^ 3) / 6| ≤ (2 / SR) / 6 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
        have h3 : 1 / SR + (2 / SR) / 6 ≤ 2 / SR := by simp only [div_eq_mul_inv]; linarith
        linarith [abs_add_le (toR (t3 / 6) - toR t3 / 6) ((toR t3 - thR ^ 3) / 6)]
      have hb : |toR (t5 / 120) - thR ^ 5 / 120| ≤ 2 / SR := by
        have : toR (t5 / 120) - thR ^ 5 / 120 = (toR (t5 / 120) - toR t5 / 120) + (toR t5 - thR ^ 5) / 120 := by ring
        rw [this]
        have h1 : |toR (t5 / 120) - toR t5 / 120| ≤ 1 / SR := by
          simpa [toR, div_div, mul_comm (120 : ℝ) SR] using hd5
        have h2 : |(toR t5 - thR ^ 5) / 120| ≤ (2 / SR) / 120 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]; linarith
        have h3 : 1 / SR + (2 / SR) / 120 ≤ 2 / SR := by simp only [div_eq_mul_inv]; linarith
        linarith [abs_add_le (toR (t5 / 120) - toR t5 / 120) ((toR t5 - thR ^ 5) / 120)]
      have hsum : 2 / SR + 2 / SR ≤ 6 / SR := by simp only [div_eq_mul_inv]; linarith
      rw [abs_le] at ha hb ⊢; constructor <;> linarith
    have hsum : 6 / SR + 1 / SR + 3 / SR ≤ 12 / SR := by simp only [div_eq_mul_inv]; linarith
    rw [abs_le] at hpoly htay_s hsin_lip ⊢; constructor <;> linarith [hrem_s, hsum]
  have hexp_eq : Complex.exp ((-(x / 128 : ℝ) : ℂ) * I) = (Real.cos (x / 128) : ℂ) + (-(Real.sin (x / 128)) : ℂ) * I := by
    have hneg : (-(x / 128 : ℝ) : ℂ) = ((-(x / 128) : ℝ) : ℂ) := by push_cast; rfl
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  rw [hexp_eq]
  refine le_trans (norm_le_abs_re_add_abs_im _) ?_
  simp only [Complex.sub_re, Complex.sub_im, toC_re, toC_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, neg_zero, sub_neg_eq_add]
  rw [sub_neg_eq_add] at him_err
  have hsum : 12 / SR + 12 / SR ≤ 25 / SR := by simp only [div_eq_mul_inv]; linarith
  linarith [hre_err, him_err, hsum]

-- ### 5. Certified `exp` and `1 / hypot` Upper Bounds for Vertical Integral `V_cert`

def expUbSGo (den yn : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, _, tot => tot
  | k + 1, term, tot =>
    let idx : ℤ := 21 - (k + 1 : ℕ)
    let term' := (term * yn) / (den * idx)
    expUbSGo den yn k term' (tot + term')

def expUbS (t_num t_den : ℤ) : ℤ :=
  let num : ℤ := 169 * t_den * t_den - 400 * t_num * t_num
  let den : ℤ := 100000 * t_den * t_den
  if 0 ≤ num then
    (S * den) / (den - num) + 1
  else
    let yn : ℤ := -num
    let tot := expUbSGo den yn 20 S S
    (S * S) / tot + 1

lemma expUbS_sound (t_num t_den : ℤ) (hden : 0 < t_den) :
    Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - ((t_num : ℝ) / (t_den : ℝ)) ^ 2)) ≤
      toR (expUbS t_num t_den) := by
  have hdR : (0 : ℝ) < (t_den : ℝ) := by exact_mod_cast hden
  set num : ℤ := 169 * t_den * t_den - 400 * t_num * t_num
  set den : ℤ := 100000 * t_den * t_den
  have hden_pos : (0 : ℤ) < den := by dsimp [den]; nlinarith
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  have hx_eq : (1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - ((t_num : ℝ) / (t_den : ℝ)) ^ 2) = (num : ℝ) / (den : ℝ) := by
    dsimp [num, den]; push_cast; field_simp [hdR.ne']; ring
  rw [hx_eq]
  unfold expUbS; dsimp only
  split_ifs with hnum
  · have hlt : num < den := by
      dsimp [num, den]
      nlinarith [mul_self_nonneg t_num, mul_self_nonneg t_den]
    have hdiff_pos : (0 : ℤ) < den - num := by omega
    have hdiffR : (0 : ℝ) < (den : ℝ) - (num : ℝ) := by
      have : (0 : ℝ) < ((den - num : ℤ) : ℝ) := by exact_mod_cast hdiff_pos
      simpa using this
    have hexp_le : Real.exp ((num : ℝ) / (den : ℝ)) ≤ (den : ℝ) / ((den : ℝ) - (num : ℝ)) := by
      have h1 := Real.add_one_le_exp (-((num : ℝ) / (den : ℝ)))
      have hpos : 0 < 1 - (num : ℝ) / (den : ℝ) := by
        rw [sub_pos, div_lt_one hdenR]; linarith
      have h2 : 1 - (num : ℝ) / (den : ℝ) ≤ (Real.exp ((num : ℝ) / (den : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; linarith
      have h3 : Real.exp ((num : ℝ) / (den : ℝ)) ≤ 1 / (1 - (num : ℝ) / (den : ℝ)) := by
        rw [le_div_iff₀ hpos, mul_comm]
        have hm := mul_le_mul_of_nonneg_right h2 (Real.exp_pos ((num : ℝ) / (den : ℝ))).le
        rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm
      refine le_trans h3 (le_of_eq ?_)
      field_simp [hdenR.ne', hdiffR.ne']
    have hdiv := (ediv_bounds (S * den) (den - num) hdiff_pos).2
    refine le_trans hexp_le ?_
    unfold toR
    have hS : (S : ℝ) = SR := rfl
    push_cast at hdiv ⊢; rw [hS] at hdiv
    rw [le_div_iff₀ SR_pos]
    have h4 : (den : ℝ) / ((den : ℝ) - (num : ℝ)) * SR = (SR * (den : ℝ)) / ((den : ℝ) - (num : ℝ)) := by ring
    linarith
  · push Not at hnum
    set yn : ℤ := -num
    have hyn_pos : (0 : ℤ) < yn := by dsimp [yn]; omega
    have hynR : (0 : ℝ) < (yn : ℝ) := by exact_mod_cast hyn_pos
    set y : ℝ := (yn : ℝ) / (den : ℝ)
    have hy0 : 0 ≤ y := by positivity
    -- Prove go loop stays positive and <= SR * ∑_{j=0}^{20} y^j / j!
    have hgo : ∀ (rem : ℕ) (hrem : rem ≤ 20) (term tot : ℤ),
        0 ≤ term → 0 < tot →
        (term : ℝ) ≤ SR * (y ^ (20 - rem) / ((20 - rem).factorial : ℝ)) →
        (tot : ℝ) ≤ SR * ∑ j ∈ Finset.range (20 - rem + 1), y ^ j / (j.factorial : ℝ) →
        0 < expUbSGo den yn rem term tot ∧
        ((expUbSGo den yn rem term tot : ℤ) : ℝ) ≤ SR * ∑ j ∈ Finset.range 21, y ^ j / (j.factorial : ℝ) := by
      intro rem
      induction rem with
      | zero =>
        intro _ term tot _ htot _ htot_le
        simpa [expUbSGo] using ⟨htot, htot_le⟩
      | succ k ih =>
        intro hk term tot hterm_nn htot_pos hterm_le htot_le
        unfold expUbSGo
        set idx : ℤ := 21 - (k + 1 : ℕ)
        have hidx_pos : (0 : ℤ) < idx := by dsimp [idx]; omega
        have hidx_eq : idx = ((20 - k : ℕ) : ℤ) := by dsimp [idx]; omega
        set term' := (term * yn) / (den * idx)
        have hterm'_nn : 0 ≤ term' := Int.ediv_nonneg (mul_nonneg hterm_nn hyn_pos.le) (mul_pos hden_pos hidx_pos).le
        have hterm'_le : (term' : ℝ) ≤ SR * (y ^ (20 - k) / ((20 - k).factorial : ℝ)) := by
          have h1 := (ediv_bounds (term * yn) (den * idx) (mul_pos hden_pos hidx_pos)).1
          have h2 : ((term * yn : ℤ) : ℝ) / ((den * idx : ℤ) : ℝ) = (term : ℝ) * y / ((20 - k : ℕ) : ℝ) := by
            push_cast; rw [hidx_eq]; dsimp [y]; push_cast; ring
          rw [h2] at h1
          have hfac : ((20 - k).factorial : ℝ) = ((20 - k : ℕ) : ℝ) * ((20 - (k + 1)).factorial : ℝ) := by
            have hnat : 20 - k = (20 - (k + 1)) + 1 := by omega
            rw [hnat, Nat.factorial_succ]; push_cast; ring
          have hpow : y ^ (20 - k) = y ^ (20 - (k + 1)) * y := by
            rw [show 20 - k = (20 - (k + 1)) + 1 by omega, pow_succ]
          refine le_trans h1 ?_
          rw [hfac, hpow]
          have hstep : (term : ℝ) * y ≤ (SR * (y ^ (20 - (k + 1)) / ((20 - (k + 1)).factorial : ℝ))) * y :=
            mul_le_mul_of_nonneg_right hterm_le hy0
          have hkpos : (0 : ℝ) < ((20 - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < 20 - k by omega)
          calc (term : ℝ) * y / ((20 - k : ℕ) : ℝ)
              ≤ (SR * (y ^ (20 - (k + 1)) / ((20 - (k + 1)).factorial : ℝ))) * y / ((20 - k : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hstep hkpos.le
            _ = SR * (y ^ (20 - (k + 1)) * y / (((20 - k : ℕ) : ℝ) * ((20 - (k + 1)).factorial : ℝ))) := by ring
        have htot'_le : ((tot + term' : ℤ) : ℝ) ≤ SR * ∑ j ∈ Finset.range (20 - k + 1), y ^ j / (j.factorial : ℝ) := by
          have hr : 20 - k + 1 = (20 - (k + 1) + 1) + 1 := by omega
          rw [hr, Finset.sum_range_succ, mul_add]
          have hlast : y ^ (20 - (k + 1) + 1) / ((20 - (k + 1) + 1).factorial : ℝ) =
              y ^ (20 - k) / ((20 - k).factorial : ℝ) := by
            have heq : 20 - (k + 1) + 1 = 20 - k := by omega
            rw [heq]
          rw [hlast, Int.cast_add]
          exact add_le_add htot_le hterm'_le
        exact ih (by omega) term' (tot + term') hterm'_nn (by omega) hterm'_le htot'_le
    have ⟨htot_pos, htot_le⟩ := hgo 20 le_rfl S S S_pos.le S_pos
      (by simp [SR]) (by simp [SR])
    have hsum_le_exp : ∑ j ∈ Finset.range 21, y ^ j / (j.factorial : ℝ) ≤ Real.exp y :=
      Real.sum_le_exp_of_nonneg hy0 21
    have htot_le_exp : ((expUbSGo den yn 20 S S : ℤ) : ℝ) ≤ SR * Real.exp y :=
      le_trans htot_le (mul_le_mul_of_nonneg_left hsum_le_exp SR_pos.le)
    have htotR_pos : (0 : ℝ) < ((expUbSGo den yn 20 S S : ℤ) : ℝ) := by exact_mod_cast htot_pos
    have hneg_eq : (num : ℝ) / (den : ℝ) = -y := by
      dsimp [y, yn]; push_cast; ring
    rw [hneg_eq, Real.exp_neg]
    have hinv : (Real.exp y)⁻¹ ≤ SR / ((expUbSGo den yn 20 S S : ℤ) : ℝ) := by
      rw [le_div_iff₀ htotR_pos, inv_mul_le_iff₀ (Real.exp_pos y)]
      linarith
    have hdiv := (ediv_bounds (S * S) (expUbSGo den yn 20 S S) htot_pos).2
    refine le_trans hinv ?_
    unfold toR
    have hS : (S : ℝ) = SR := rfl
    push_cast at hdiv ⊢; rw [hS] at hdiv
    rw [le_div_iff₀ SR_pos]
    have h1 : SR / ((expUbSGo den yn 20 S S : ℤ) : ℝ) * SR =
        (SR * SR) / ((expUbSGo den yn 20 S S : ℤ) : ℝ) := by ring
    linarith

lemma inv_hypot_le_of_sq_ge {sig_num sig_den t_num t_den : ℤ} {u : ℤ}
    (hsd : 0 < sig_den) (htd : 0 < t_den) (hu : 0 ≤ u)
    (hApos : 0 < sig_num * sig_num * t_den * t_den + t_num * t_num * sig_den * sig_den)
    (hge : S * S * sig_den * sig_den * t_den * t_den ≤
      u * u * (sig_num * sig_num * t_den * t_den + t_num * t_num * sig_den * sig_den)) :
    1 / Real.sqrt (((sig_num : ℝ) / (sig_den : ℝ)) ^ 2 + ((t_num : ℝ) / (t_den : ℝ)) ^ 2) ≤ toR u := by
  have hsdR : (0 : ℝ) < (sig_den : ℝ) := by exact_mod_cast hsd
  have htdR : (0 : ℝ) < (t_den : ℝ) := by exact_mod_cast htd
  have hAR : (0 : ℝ) < ((sig_num * sig_num * t_den * t_den + t_num * t_num * sig_den * sig_den : ℤ) : ℝ) := by
    exact_mod_cast hApos
  have hsum_eq : ((sig_num : ℝ) / (sig_den : ℝ)) ^ 2 + ((t_num : ℝ) / (t_den : ℝ)) ^ 2 =
      ((sig_num * sig_num * t_den * t_den + t_num * t_num * sig_den * sig_den : ℤ) : ℝ) /
        ((sig_den : ℝ) ^ 2 * (t_den : ℝ) ^ 2) := by
    push_cast; field_simp [hsdR.ne', htdR.ne']
  have hsum_pos : 0 < ((sig_num : ℝ) / (sig_den : ℝ)) ^ 2 + ((t_num : ℝ) / (t_den : ℝ)) ^ 2 := by
    rw [hsum_eq]; positivity
  have huR : 0 ≤ toR u := div_nonneg (by exact_mod_cast hu) SR_pos.le
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hsum_pos)]
  have hsq : (1 : ℝ) ^ 2 ≤ (toR u * Real.sqrt (((sig_num : ℝ) / (sig_den : ℝ)) ^ 2 + ((t_num : ℝ) / (t_den : ℝ)) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum_pos.le, hsum_eq, toR, div_pow]
    have hgeR : SR ^ 2 * ((sig_den : ℝ) ^ 2 * (t_den : ℝ) ^ 2) ≤
        (u : ℝ) ^ 2 * ((sig_num * sig_num * t_den * t_den + t_num * t_num * sig_den * sig_den : ℤ) : ℝ) := by
      have h : ((S * S * sig_den * sig_den * t_den * t_den : ℤ) : ℝ) ≤
          ((u * u * (sig_num * sig_num * t_den * t_den + t_num * t_num * sig_den * sig_den) : ℤ) : ℝ) := by
        exact_mod_cast hge
      push_cast at h; rw [show (S : ℝ) = SR by rfl] at h
      have hL : SR ^ 2 * ((sig_den : ℝ) ^ 2 * (t_den : ℝ) ^ 2) =
          SR * SR * (sig_den : ℝ) * (sig_den : ℝ) * (t_den : ℝ) * (t_den : ℝ) := by ring
      have hR : (u : ℝ) ^ 2 * ((sig_num * sig_num * t_den * t_den + t_num * t_num * sig_den * sig_den : ℤ) : ℝ) =
          (u : ℝ) * (u : ℝ) * ((sig_num : ℝ) * (sig_num : ℝ) * (t_den : ℝ) * (t_den : ℝ) +
            (t_num : ℝ) * (t_num : ℝ) * (sig_den : ℝ) * (sig_den : ℝ)) := by push_cast; ring
      rw [hL, hR]; exact h
    have hSR := SR_pos
    have hden_pos : (0 : ℝ) < SR ^ 2 * ((sig_den : ℝ) ^ 2 * (t_den : ℝ) ^ 2) := by positivity
    rw [one_pow, div_mul_div_comm, one_le_div hden_pos]
    exact hgeR
  nlinarith [mul_nonneg huR (Real.sqrt_nonneg (((sig_num : ℝ) / (sig_den : ℝ)) ^ 2 + ((t_num : ℝ) / (t_den : ℝ)) ^ 2))]

lemma alpha_rpow_sig0_le : (39 / 50 : ℝ) ^ (13 / 20 : ℝ) ≤ 852 / 1000 := by
  have h : ((39 / 50 : ℝ) ^ (13 / 20 : ℝ)) ^ (20 : ℕ) ≤ (852 / 1000 : ℝ) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast ((39 / 50 : ℝ) ^ (13 / 20 : ℝ)) 20, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

end B5Step4D2


-- ## Step 4d Part 3a: Certified Tables and Adaptive 4-Zone Kernel Boundary Verifier

namespace B5Step4D3

open B5Step4D2

def logTbl : Array ℤ := #[
  0, 0, 693147180553, 1098612288658, 1386294361106, 1609437912417, 1791759469211, 1945910149036,
  2079441541659, 2197224577316, 2302585092970, 2397895272772, 2484906649764, 2564949357436, 2639057329589, 2708050201075,
  2772588722212, 2833213344026, 2890371757869, 2944438979138, 2995732273523, 3044522437694, 3091042453325, 3135494215893,
  3178053830317, 3218875824834, 3258096537989, 3295836865974, 3332204510142, 3367295829952, 3401197381628, 3433987204449,
  3465735902765, 3496507561430, 3526360524579, 3555348061453, 3583518938422, 3610917912608, 3637586159691, 3663561646094,
  3688879454076, 3713572066664, 3737669618247, 3761200115656, 3784189633878, 3806662489733, 3828641396446, 3850147601666,
  3871201010870, 3891820298072, 3912023005387, 3931825632684, 3951243718542, 3970291913511, 3988984046527, 4007333185189,
  4025351690695, 4043051267796, 4060443010505, 4077537443864, 4094344562181, 4110873864130, 4127134385002, 4143134726352,
  4158883083318, 4174387269853, 4189654741983, 4204692619345, 4219507705132, 4234106504551, 4248495242006, 4262679876997,
  4276666118975, 4290459441106, 4304065093161, 4317488113492, 4330733340244, 4343805421808, 4356708826647, 4369447852424,
  4382026634629, 4394449154632, 4406719247217, 4418840607748, 4430816798800, 4442651256443, 4454347296209, 4465908118610,
  4477336814431, 4488636369684, 4499809670286, 4510859506472, 4521788576999, 4532599493107, 4543294782219, 4553876891555,
  4564348191423, 4574710978457, 4584967478625, 4595119850088, 4605170185940, 4615120516792, 4624972813237, 4634728988181,
  4644390899095, 4653960350111, 4663439094064, 4672828834412, 4682131227080, 4691347882183, 4700480365742, 4709530201266,
  4718498871248, 4727387818663, 4736198448349, 4744932128310, 4753590191058, 4762173934752, 4770684624417, 4779123493062,
  4787491742734, 4795790545544, 4804021044683, 4812184355322, 4820281565555, 4828313737251, 4836281906905, 4844187086410,
  4852030263871, 4859812404314, 4867534450406, 4875197323151, 4882801922536, 4890349128174, 4897839799898, 4905274778391
]

def logErrTbl : Array ℕ := #[
  0, 0, 15, 30, 30, 45, 45, 60, 45, 60, 60, 75, 60, 75, 75, 75,
  60, 75, 75, 90, 75, 90, 90, 105, 75, 90, 90, 90, 90, 105, 90, 105,
  75, 105, 90, 105, 90, 105, 105, 105, 90, 105, 105, 120, 105, 105, 120, 135,
  90, 120, 105, 105, 105, 120, 105, 120, 105, 120, 120, 135, 105, 120, 120, 120,
  90, 120, 120, 135, 105, 135, 120, 135, 105, 120, 120, 120, 120, 135, 120, 135,
  105, 120, 120, 135, 120, 120, 135, 135, 120, 135, 120, 135, 135, 135, 150, 135,
  105, 120, 135, 135, 120, 135, 120, 135, 120, 135, 135, 150, 120, 135, 135, 135,
  120, 135, 135, 150, 135, 135, 150, 135, 120, 150, 135, 135, 135, 135, 135, 150,
  105, 150, 135, 150, 135, 150, 150, 135
]

def logDivTbl : Array ℕ := #[
  0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3,
  2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0,
  2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0,
  2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3,
  2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0,
  2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5,
  2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3,
  2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0,
  2, 3, 2, 0, 2, 7, 2, 3
]

def powSig0Tbl : Array ℤ := #[
  1000000000000, 489633568200, 351293000989, 282284007265, 239741031108, 210423749356, 188771671348, 172004845558,
  158565317361, 147506160723, 138215725722, 130279747025, 123406772544, 117385256505, 112057596042, 107303749817,
  103030531231, 99164396043, 95646455264, 92428947017, 89472689693, 86745210227, 84219346278, 81872187143,
  79684260757, 77638902132, 75721757393, 73920390390, 72223967806, 70623004940, 69109158878, 67675058967,
  66314166929, 65020660704, 63789337400, 62615531784, 61495047445, 60424098380, 59399259192, 58417422444,
  57475761996, 56571701343, 55702886188, 54867160594, 54062546167, 53287223846, 52539517904, 51817881864,
  51120886064, 50447206640, 49795615751, 49164972880, 48554217073, 47962359998, 47388479732, 46831715177,
  46291261038, 45766363300, 45256315133, 44760453198, 44278154293, 43808832311, 43351935469, 42906943791,
  42473366807, 42050741452, 41638630145, 41236619029
]

def powHalfTbl : Array ℤ := #[
  1000000000000, 972908434869, 960562769729, 952516591032, 946550822640, 941814088823, 937888943659, 934539620891,
  931619943319, 929033041112, 926711425768, 924606205963, 922680834590, 920907279379, 919263571034, 917732174249,
  916298871095, 914951974895, 913681763791, 912480064257, 911339939338, 910255451534, 909221479885, 908233577024,
  907287856191, 906380900948, 905509692360, 904671549730, 903864081971, 903085147403, 902332820295, 901605362820,
  900901201420, 900218906773, 899557176714, 898914821613, 898290751796, 897683966665, 897093545272, 896518638092,
  895958459840, 895412283163, 894879433090, 894359282128, 893851245918, 893354779381, 892869373278, 892394551141,
  891929866527, 891474900550, 891029259664, 890592573663, 890164493876, 889744691527, 889332856258, 888928694778,
  888531929638, 888142298109, 887759551166, 887383452548, 887013777906, 886650314015, 886292858050, 885941216927,
  885595206684, 885254651921, 884919385277, 884589246944
]

def powStepTbl : Array ℤ := #[
  1000000000000, 946550822640, 922680834590, 907287856191, 895958459840, 887013777906, 879635670639, 873364303016,
  867915718791, 863102391479, 858794066649, 854896636106, 851339922520, 848070217213, 845045513031, 842232343652,
  839603621170, 837137116364, 834814365484, 832619867667, 830540485032, 828564987048, 826683699484, 824888230435,
  823171253993, 821526337604, 819947802959, 818430612892, 816970278677, 815562783460, 814204518582, 812892230265,
  811622974721, 810394080112, 809203114178, 808047856517, 806926274762, 805836504008, 804776828969, 803745668447,
  802741561760, 801763156840, 800809199768, 799878525528, 798970049830, 798082761844, 797215717738, 796368034907,
  795538886803, 794727498311, 793933141578, 793155132265, 792392826157, 791645616101, 790912929221, 790194224401,
  789488989986, 788796741691, 788117020687, 787449391857, 786793442196, 786148779343, 785515030231, 784891839850,
  784278870101, 783675798748, 783082318439, 782498135810
]

def leftMasks0 : Array ℕ := #[
  11318308930609191084791992904, 11318308930609191084791992905, 11318308930609191084791992905, 11318308930609191084791992905,
  11318308930609191084791992905, 11318308930609191084791992905, 11318308930609191084791992905, 11318308930609191084791992905,
  11318308930609191084791992905, 11318308930609191084791992905, 11318308930609191084791992905, 11318308930609191084791992905,
  11318308930609191084791992905, 11318308930609191084791992905, 79228162514264337593543917641, 79228162514264337593543950335,
  79228162514264337593543950335, 11318308930609191074974924799, 11318308930609191084791992905, 11318308930609191084791992905,
  11318308930609191084791992905, 11318308930609191084791992905, 11318308930609191084791992905, 176848577040768610699874889,
  79228162514264337593543950335, 79228162514264337593543950335, 11318308930609191084791992831, 11318308930609191084791992905,
  79228162505205668628775866953, 79228162514264337593543950335, 11318308930609191084791988223, 79228162514264302487708406345,
  11318308930609155272127545343, 79228162514120544091155763785, 11318308930606899074267348991, 11318308930609191084791992905,
  79228162514264337045015269961, 79076183268369927068721610751, 11318308930609186608208936959, 79228162514264337524977865289,
  11318308846281218176405471231, 79228157876225827632285258313
]

def leftMasks1 : Array ℕ := #[
  11318308930609191084791992904, 11318308930609191084791992905, 11318308930609191084791992905, 11318308930609191084791992905,
  11318308930609191084791992905, 11318308930609191084791992905, 79228162441794985875399283273, 79228162514264337593543950335,
  79228162514264337593543950335, 79228162514264337593543950335, 79228162514264337593543950335, 9903520314283042199192993791,
  11318308930609191084791992904, 11318308930609191084791992905, 11318308930609191084791992905, 11318308930609191084791992905,
  79228162514122795890969449033, 79228162514264337593543950335, 79228162514264337593543950335, 79228162514264337593543950335,
  11318308930608869399104323583, 11318308930609191084791992905, 11318308930609191084791992905, 79228162514264337053605204553,
  11141460353568422474092118015, 11318308930609191084791992905, 79228162505205668628775866953, 79228162514264337593543950335,
  11318308930609191006255448063, 79228162514264337526051607113, 11318308930609191084791955455, 79076183268369927068723745353,
  11318308255985407817699819519, 11318308930588603200780894793, 11317963523232158325162676809, 79228162514264302487708406345,
  11318308329628309135172829183, 79228162513132003972947939913, 79228162505061553439472877567, 79228162441794985875399282751,
  79228162440642064370792436295, 79228162505205668628756692991
]

def leftMasks2 : Array ℕ := #[
  11318308930609191084791992904, 11318308930609191084791992905, 11318308930609191084791992905, 11318308930609191084791992905,
  11318308930609191084791992905, 79228162514122795890969449033, 79228162514264337593543950335, 79228162514264337593543950335,
  79228162514264337593543950335, 11318265754687061990892896255, 11318308930609191084791992905, 11318308930609191084791992905,
  79209165108527536277941424713, 79228162514264337593543950335, 79228162514264337593543950335, 11318308930609191084791988223,
  11318308930609191084791992905, 11318308930609191084791992905, 79228162514264337592489382473, 79228162514264337593543950335,
  79228162514264337593543950335, 11318265754687061990892896255, 11318308930609191084791992905, 79228162514264337593527472713,
  11318308930609191084791988223, 79209165108527536277941424713, 79228162514264337593543950335, 69501490777022064005048434687,
  79228162514264337593543950335, 11318308930609191084791992904, 11318308846281218176405471169, 11318308930609191084791992905,
  69501490776875375331473620984, 11318308930606617599290638335, 79227865679799700072987660873, 79228162506193887061296021503,
  11141460353426880771517616712, 11318303533618890391974875721, 79228162514264337593412129353, 1414788616326148885579821063,
  79228125409956257903474114559, 11317963523232158333599219711
]

def leftMasks3 : Array ℕ := #[
  11318308930609191084791992832, 79228162514264337045015269961, 79228162514264337593543950335, 79228162514264337593543950335,
  79228162514264337593543950335, 79228162514264337593543950335, 79228162514264337593543950335, 11318308930609191084791992895,
  11318308930609191084791992905, 11318308930609191084791992905, 11318308930609191084791992905, 79228162514264337592489382473,
  79228162514264337593543950335, 79228162514264337593543950335, 9903520314283042199192993791, 11318308930609191084791992905,
  11318308930609191084791992905, 79228162514264337593543950273, 11315545671592929075249807359, 11318308930609191084791992905,
  11318308930609191084791992905, 11318308930609191084791992905, 79228162514264337593543950328, 79228162514264337593543950335,
  11318308930609191074974924799, 79228162514264337592489382473, 11318308930609150874081034239, 79228162514262126004441223753,
  11318308930609191084791992903, 79228162514262126004441223753, 79228162514264337593543950335, 11296202858479095008454508543,
  79228157876225827632285258313, 79228162440642064370792169471, 79228162514122795890969149439, 11318308929289319734623638087,
  79228162514264337526051607113, 11318304123914735306758197832, 78012328547109053394982310473, 79228161934506950362885259263,
  79228162514120544091155763711, 11318308930609186136989667911
]

def topMasks : Array ℕ := #[
  4722366482869645213695, 2417851639229258349412351,
  345407377032751192773193, 345407377032751192773193
]


-- ### Table Verifiers

def checkLogEntry (n : ℕ) : Bool :=
  if n == 0 then true
  else if n == 1 then
    logTbl.getD 1 0 == 0 && logErrTbl.getD 1 0 == 0
  else
    let v := logTbl.getD n 0
    let e := logErrTbl.getD n 0
    let d := logDivTbl.getD n 0
    if decide (0 ≤ v) && decide (v ≤ 6 * S) && decide (e ≤ 200) then
      if d == 0 then
        v == logTbl.getD (n - 1) 0 + mercatorLogRatio (n - 1) &&
        e == logErrTbl.getD (n - 1) 0 + 15
      else
        decide (2 ≤ d) && decide (d < n) && (n % d == 0) &&
        v == logTbl.getD d 0 + logTbl.getD (n / d) 0 &&
        e == logErrTbl.getD d 0 + logErrTbl.getD (n / d) 0
    else false

def checkLogTblGo : ℕ → Bool
  | 0 => true
  | n + 1 => checkLogEntry n && checkLogTblGo n

def checkLogTbl : Bool := checkLogTblGo 136

def checkPowEntry (idx : ℕ) : Bool :=
  let n : ℤ := 2 * (idx : ℤ) + 1
  let a := powSig0Tbl.getD idx 0
  let b := powHalfTbl.getD idx 0
  let c := powStepTbl.getD idx 0
  let s20 := S ^ 20
  let s40 := S ^ 40
  let n13 := n ^ 13
  decide (0 ≤ a) && decide (a ^ 20 * n13 ≤ s20) && decide (s20 ≤ (a + 1) ^ 20 * n13) &&
  decide (0 ≤ b) && decide (b ^ 40 * n ≤ s40) && decide (s40 ≤ (b + 1) ^ 40 * n) &&
  decide (0 ≤ c) && decide (c ^ 20 * n ≤ s20) && decide (s20 ≤ (c + 1) ^ 20 * n)

def checkPowTblsGo : ℕ → Bool
  | 0 => true
  | n + 1 => checkPowEntry n && checkPowTblsGo n

def checkPowTbls : Bool := checkPowTblsGo 68

theorem cert_logTbl_ok : checkLogTbl = true := by decide +kernel
theorem cert_powTbls_ok : checkPowTbls = true := by decide +kernel

-- ### Direction Helpers and Winding Number Verifier (42 blocks = 1344 left steps, 27 top steps)

def leftMaskAt (kf b : ℕ) : ℕ :=
  match kf with
  | 0 => leftMasks0.getD b 0
  | 1 => leftMasks1.getD b 0
  | 2 => leftMasks2.getD b 0
  | _ => leftMasks3.getD b 0

def leftDirNat (kf j : ℕ) : ℕ :=
  ((leftMaskAt kf (j / 32)) >>> (3 * (j % 32))) &&& 7

def topDirNat (kf i : ℕ) : ℕ :=
  ((topMasks.getD kf 0) >>> (3 * i)) &&& 7

def adjDirNat (d1 d2 : ℕ) : Bool :=
  d2 == d1 || d2 == (d1 + 1) % 8 || d2 == (d1 + 7) % 8

def dirStepNat (d1 d2 : ℕ) : ℤ :=
  if d2 == d1 then 0
  else if d2 == (d1 + 1) % 8 then 1
  else if d2 == (d1 + 7) % 8 then -1
  else 0

def checkAdjBlkGo : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, m =>
    let d1 := m &&& 7
    let m' := m >>> 3
    let d2 := m' &&& 7
    adjDirNat d1 d2 && checkAdjBlkGo k m'

def checkAdjLeftBlksGo : ℕ → ℕ → Bool
  | _, 0 => true
  | kf, b + 1 =>
    let m := leftMaskAt kf b
    let cross :=
      if b + 1 < 42 then
        adjDirNat (leftDirNat kf (32 * b + 31)) (leftDirNat kf (32 * b + 32))
      else true
    checkAdjBlkGo 31 m && cross && checkAdjLeftBlksGo kf b

def sumStepBlkGo : ℕ → ℕ → ℤ → ℤ
  | 0, _, acc => acc
  | k + 1, m, acc =>
    let d1 := m &&& 7
    let m' := m >>> 3
    let d2 := m' &&& 7
    sumStepBlkGo k m' (acc + dirStepNat d1 d2)

def sumStepLeftBlksGo : ℕ → ℕ → ℤ → ℤ
  | _, 0, acc => acc
  | kf, b + 1, acc =>
    let m := leftMaskAt kf b
    let sBlk := sumStepBlkGo 31 m 0
    let sCross :=
      if b + 1 < 42 then
        dirStepNat (leftDirNat kf (32 * b + 31)) (leftDirNat kf (32 * b + 32))
      else 0
    sumStepLeftBlksGo kf b (acc + sBlk + sCross)

def checkAdjTopGo (kf : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => adjDirNat (topDirNat kf i) (topDirNat kf (i + 1)) && checkAdjTopGo kf i

def sumStepTopGo (kf : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | i + 1, acc => sumStepTopGo kf i (acc + dirStepNat (topDirNat kf i) (topDirNat kf (i + 1)))

def checkWindingOne (kf : ℕ) : Bool :=
  (leftDirNat kf 0 == 0) &&
  checkAdjLeftBlksGo kf 42 &&
  checkAdjTopGo kf 26 &&
  adjDirNat 0 (topDirNat kf 26) &&
  adjDirNat (topDirNat kf 0) (leftDirNat kf 1343) &&
  (dirStepNat 0 (topDirNat kf 26) - sumStepTopGo kf 26 0 +
   dirStepNat (topDirNat kf 0) (leftDirNat kf 1343) - sumStepLeftBlksGo kf 42 0 == 0)

def checkWindingAll : Bool :=
  checkWindingOne 0 && checkWindingOne 1 && checkWindingOne 2 && checkWindingOne 3

theorem cert_winding_ok : checkWindingAll = true := by decide +kernel

-- ### Flat Structures and Adaptive 4-Zone Fixed-Point EM4 Checker

structure H4 where
  r : ℤ
  i : ℤ
  dr : ℤ
  di : ℤ

structure TermSpec where
  logn : ℤ
  sr : ℤ
  si : ℤ
  p0 : ℤ
  bsr1 : ℤ
  bsi1 : ℤ
  bsr2 : ℤ
  bsi2 : ℤ
  bsr3 : ℤ
  bsi3 : ℤ

structure TermCur where
  logn : ℤ
  bsr : ℤ
  bsi : ℤ
  zr : ℤ
  zi : ℤ

structure TopCur where
  logn : ℤ
  ps : ℤ
  zr : ℤ
  zi : ℤ

def dirDot (d : ℕ) (r i : ℤ) : ℤ :=
  match d with
  | 0 => r
  | 1 => r + i
  | 2 => i
  | 3 => -r + i
  | 4 => -r
  | 5 => -r - i
  | 6 => -i
  | _ => r - i

def dirNormUb (d : ℕ) : ℤ :=
  if d % 2 == 0 then 1000 else 1415

def evalEm4Bdry (B lB sig t br bi : ℤ) : H4 :=
  let fr := (B * br) / 8
  let fi := (B * bi) / 8
  let qr := cdivR S 0 (sig - S) t
  let qi := cdivI S 0 (sig - S) t
  let q2r := cmulR qr qi qr qi
  let q2i := cmulI qr qi qr qi
  let t1r := cmulR fr fi qr qi
  let t1i := cmulI fr fi qr qi
  let dqr := -((lB * qr) / S) - q2r
  let dqi := -((lB * qi) / S) - q2i
  let dt1r := cmulR fr fi dqr dqi
  let dt1i := cmulI fr fi dqr dqi
  let t2r := br / 2
  let t2i := bi / 2
  let dt2r := -((lB * t2r) / S)
  let dt2i := -((lB * t2i) / S)
  let b1r := br / B
  let b1i := bi / B
  let t3r := (2 * cmulR sig t b1r b1i) / 3
  let t3i := (2 * cmulI sig t b1r b1i) / 3
  let u3r := S - (sig * lB) / S
  let u3i := -((t * lB) / S)
  let dt3r := (2 * cmulR u3r u3i b1r b1i) / 3
  let dt3i := (2 * cmulI u3r u3i b1r b1i) / 3
  let B3 := B * B * B
  let b3r := br / B3
  let b3i := bi / B3
  let p01r := cmulR sig t (sig + S) t
  let p01i := cmulI sig t (sig + S) t
  let Pr := cmulR p01r p01i (sig + 2 * S) t
  let Pi := cmulI p01r p01i (sig + 2 * S) t
  let s2r := cmulR sig t sig t
  let s2i := cmulI sig t sig t
  let Ppr := 3 * s2r + 6 * sig + 2 * S
  let Ppi := 3 * s2i + 6 * t
  let t4r := -((32 * cmulR Pr Pi b3r b3i) / 45)
  let t4i := -((32 * cmulI Pr Pi b3r b3i) / 45)
  let u4r := Ppr - (lB * Pr) / S
  let u4i := Ppi - (lB * Pi) / S
  let dt4r := -((32 * cmulR u4r u4i b3r b3i) / 45)
  let dt4i := -((32 * cmulI u4r u4i b3r b3i) / 45)
  ⟨t1r + t2r + t3r + t4r, t1i + t2i + t3i + t4i,
   dt1r + dt2r + dt3r + dt4r, dt1i + dt2i + dt3i + dt4i⟩

def toG0 (sig t lr li ldr ldi : ℤ) : H4 :=
  let qr := cdivR (sig - S) t (sig + S) t
  let qi := cdivI (sig - S) t (sig + S) t
  let p1r := cdivR S 0 (sig + S) t
  let p1i := cdivI S 0 (sig + S) t
  let qpr := 2 * cmulR p1r p1i p1r p1i
  let qpi := 2 * cmulI p1r p1i p1r p1i
  ⟨cmulR qr qi lr li, cmulI qr qi lr li,
   cmulR qpr qpi lr li + cmulR qr qi ldr ldi,
   cmulI qpr qpi lr li + cmulI qr qi ldr ldi⟩

def normUb1 (a b : ℤ) : ℤ :=
  let ax : ℤ := Int.natAbs a
  let ay : ℤ := Int.natAbs b
  let mx := if ax ≤ ay then ay else ax
  let mn := if ax ≤ ay then ax else ay
  let h0 := mx + (415 * mn) / 1000 + 1
  (h0 + (a * a + b * b) / h0) / 2 + 1

def normLb1 (a b : ℤ) : ℤ :=
  let h1 := normUb1 a b
  (a * a + b * b) / h1

def invHypotUb (sig_num sig_den t_num t_den : ℤ) : ℤ :=
  let a := (sig_num * S) / sig_den
  let b := (t_num * S) / t_den
  let h := normLb1 a b
  (S * S) / h + 1

def checkInvHypot (sig_num sig_den t_num t_den u : ℤ) : Bool :=
  let A := sig_num * sig_num * t_den * t_den + t_num * t_num * sig_den * sig_den
  let B := S * S * sig_den * sig_den * t_den * t_den
  decide (0 < A) && decide (0 ≤ u) && decide (B ≤ u * u * A)

def checkVertFunc (d : ℕ) (fr fi fdr fdi e0 e1 M2 h_den : ℤ) : Bool × ℤ :=
  let err_unit := e0 + e1 / h_den + (M2 * S) / (2 * h_den * h_den) + 3
  let un := dirNormUb d
  let val := dirDot d fr fi
  let lin := Int.natAbs (dirDot d (-fdi) fdr)
  let m := val - (lin : ℤ) / h_den - (un * err_unit) / 1000 - 2
  let fn := normLb1 fr fi
  let fdn := normUb1 fdr fdi
  let lb_direct := fn - e0 - (fdn + e1) / h_den - (M2 * S) / (2 * h_den * h_den) - 3
  let lb_dir := (m * 1000) / un
  let lb := if lb_direct ≤ lb_dir then lb_dir else lb_direct
  let ub_fd := fdn + e1 + (M2 * S) / (2 * h_den) + 2
  let ok := decide (0 < m) && decide (0 ≤ fn) && decide (fn * fn ≤ fr * fr + fi * fi) &&
            decide (0 ≤ fdn) && decide (fdr * fdr + fdi * fdi ≤ fdn * fdn) && decide (0 < lb)
  (ok, (ub_fd * S) / lb + 1)

def mkTermSpec (idx : ℕ) : TermSpec :=
  let ln := logTbl.getD (2 * idx + 1) 0
  let (sr, si) := mkStep128 ln
  let p0 := powSig0Tbl.getD idx 0
  let bsr1 := cmulR sr si sr si
  let bsi1 := cmulI sr si sr si
  let bsr2 := cmulR bsr1 bsi1 bsr1 bsi1
  let bsi2 := cmulI bsr1 bsi1 bsr1 bsi1
  let bsr3 := cmulR bsr2 bsi2 bsr2 bsi2
  let bsi3 := cmulI bsr2 bsi2 bsr2 bsi2
  ⟨ln, sr, si, p0, bsr1, bsi1, bsr2, bsi2, bsr3, bsi3⟩

def mkSpecList (M c : ℕ) : ℕ → List TermSpec
  | 0 => []
  | k + 1 => mkTermSpec (4 * (M - 1 - k) + c) :: mkSpecList M c k

def initCurFromSpec (stepKind fuel e0 : ℕ) (t : TermSpec) : TermCur :=
  let (pr, pi) := cpowFuel fuel e0 t.sr t.si S 0
  let zr := (t.p0 * pr) / S
  let zi := (t.p0 * pi) / S
  match stepKind with
  | 0 => ⟨t.logn, t.bsr1, t.bsi1, zr, zi⟩
  | 1 => ⟨t.logn, t.bsr2, t.bsi2, zr, zi⟩
  | _ => ⟨t.logn, t.bsr3, t.bsi3, zr, zi⟩

def initListFromSpec (stepKind fuel e0 : ℕ) : List TermSpec → List TermCur
  | [] => []
  | t :: rest => initCurFromSpec stepKind fuel e0 t :: initListFromSpec stepKind fuel e0 rest

def marchVertList : List TermCur → ℤ → ℤ → ℤ → ℤ → List TermCur → H4 × List TermCur
  | [], r0, i0, dr0, di0, out => (⟨r0, i0, dr0, di0⟩, out)
  | t :: rest, r0, i0, dr0, di0, out =>
    marchVertList rest (r0 + t.zr) (i0 + t.zi)
      (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S)
      (⟨t.logn, t.bsr, t.bsi, cmulR t.zr t.zi t.bsr t.bsi, cmulI t.zr t.zi t.bsr t.bsi⟩ :: out)

def stepVertClass (B : ℤ) (xs : List TermCur) (bd : TermCur) (sig t : ℤ) : H4 × List TermCur × TermCur :=
  let (h, xs') := marchVertList xs 0 0 0 0 []
  let e := evalEm4Bdry B bd.logn sig t bd.zr bd.zi
  let bd' : TermCur := ⟨bd.logn, bd.bsr, bd.bsi, cmulR bd.zr bd.zi bd.bsr bd.bsi, cmulI bd.zr bd.zi bd.bsr bd.bsi⟩
  (⟨h.r + e.r, h.i + e.i, h.dr + e.dr, h.di + e.di⟩, xs', bd')

def sig0S : ℤ := (13 * S) / 20
def step128S : ℤ := S / 128

def runVertBlockGo (B0 e_step dt_den E0 E1 M2_g0 M2_L : ℤ) :
    ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℤ →
    List TermCur → TermCur → List TermCur → TermCur →
    List TermCur → TermCur → List TermCur → TermCur → Bool × ℤ
  | 0, _, _, _, _, _, vAcc, _, _, _, _, _, _, _, _ => (true, vAcc)
  | rem + 1, e_cur, m0, m1, m2, m3, vAcc, l0, b0, l1, b1, l2, b2, l3, b3 =>
    let t_m := e_cur * step128S
    let (h0, l0', b0') := stepVertClass B0 l0 b0 sig0S t_m
    let (h1, l1', b1') := stepVertClass (B0 + 2) l1 b1 sig0S t_m
    let (h2, l2', b2') := stepVertClass (B0 + 4) l2 b2 sig0S t_m
    let (h3, l3', b3') := stepVertClass (B0 + 6) l3 b3 sig0S t_m
    let l0r := h0.r + h1.r + h2.r + h3.r
    let l0i := h0.i + h1.i + h2.i + h3.i
    let l0dr := h0.dr + h1.dr + h2.dr + h3.dr
    let l0di := h0.di + h1.di + h2.di + h3.di
    let g0 := toG0 sig0S t_m l0r l0i l0dr l0di
    let l1r := h0.r - h1.r + h2.r - h3.r
    let l1i := h0.i - h1.i + h2.i - h3.i
    let l1dr := h0.dr - h1.dr + h2.dr - h3.dr
    let l1di := h0.di - h1.di + h2.di - h3.di
    let l2r := h0.r - h1.r - h2.r + h3.r
    let l2i := h0.i - h1.i - h2.i + h3.i
    let l2dr := h0.dr - h1.dr - h2.dr + h3.dr
    let l2di := h0.di - h1.di - h2.di + h3.di
    let l3r := h0.r + h1.r - h2.r - h3.r
    let l3i := h0.i + h1.i - h2.i - h3.i
    let l3dr := h0.dr + h1.dr - h2.dr - h3.dr
    let l3di := h0.di + h1.di - h2.di - h3.di
    let h_den := 2 * dt_den
    let (ok0, r0) := checkVertFunc (m0 &&& 7) g0.r g0.i g0.dr g0.di E0 (E1 + E0) M2_g0 h_den
    let (ok1, r1) := checkVertFunc (m1 &&& 7) l1r l1i l1dr l1di E0 E1 M2_L h_den
    let (ok2, r2) := checkVertFunc (m2 &&& 7) l2r l2i l2dr l2di E0 E1 M2_L h_den
    let (ok3, r3) := checkVertFunc (m3 &&& 7) l3r l3i l3dr l3di E0 E1 M2_L h_den
    let t_lo := e_cur - e_step / 2
    let ih_m1 := invHypotUb 7 20 t_lo 128
    let ih_p1 := invHypotUb 33 20 t_lo 128
    let ih_0 := invHypotUb 13 20 t_lo 128
    let okH := checkInvHypot 7 20 t_lo 128 ih_m1 &&
               checkInvHypot 33 20 t_lo 128 ih_p1 &&
               checkInvHypot 13 20 t_lo 128 ih_0
    let sum_ratio := r0 + r1 + r2 + r3 + 2 * ((ih_m1 * ih_p1) / S) + 2
    let exp_u := expUbS t_lo 128
    let kmag_hi := (852 * ((exp_u * ih_0) / S)) / 1000 + 2
    let vStep := (kmag_hi * sum_ratio) / (dt_den * S) + 1
    if ok0 && ok1 && ok2 && ok3 && okH then
      runVertBlockGo B0 e_step dt_den E0 E1 M2_g0 M2_L
        rem (e_cur + e_step) (m0 >>> 3) (m1 >>> 3) (m2 >>> 3) (m3 >>> 3) (vAcc + vStep)
        l0' b0' l1' b1' l2' b2' l3' b3'
    else (false, 0)

def zoneM : ℕ → ℕ | 0 => 4 | 1 => 8 | 2 => 12 | _ => 16
def zoneBlkOff : ℕ → ℕ | 0 => 0 | 1 => 8 | 2 => 24 | _ => 32
def zoneEStart : ℕ → ℕ | 0 => 1 | 1 => 513 | 2 => 1538 | _ => 2564
def zoneEStep : ℕ → ℕ | 0 => 2 | 1 => 2 | 2 => 4 | _ => 8
def zoneStepKind : ℕ → ℕ | 0 => 0 | 1 => 0 | 2 => 1 | _ => 2
def zoneDtDen : ℕ → ℤ | 0 => 64 | 1 => 64 | 2 => 32 | _ => 16
def zoneFuel : ℕ → ℕ | 0 => 9 | 1 => 11 | 2 => 12 | _ => 13
def zoneE0 : ℕ → ℤ | 0 => 2500000000 | 1 => 5800000000 | 2 => 9000000000 | _ => 41500000000
def zoneE1 : ℕ → ℤ | 0 => 11000000000 | 1 => 27000000000 | 2 => 44000000000 | _ => 218000000000
def zoneM2G0 : ℕ → ℤ | 0 => 65 | 1 => 65 | 2 => 66 | _ => 66
def zoneM2L : ℕ → ℤ | 0 => 26 | 1 => 26 | 2 => 60 | _ => 60

def runVertBlockWith (s0 s1 s2 s3 : List TermSpec) (bs0 bs1 bs2 bs3 : TermSpec)
    (zid bLoc : ℕ) : Bool × ℤ :=
  let M := zoneM zid
  let B0 : ℤ := 8 * (M : ℤ) + 1
  let e_stepN := zoneEStep zid
  let e0 := zoneEStart zid + bLoc * 32 * e_stepN
  let fuel := zoneFuel zid
  let sk := zoneStepKind zid
  let bGlob := zoneBlkOff zid + bLoc
  let m0 := leftMasks0.getD bGlob 0
  let m1 := leftMasks1.getD bGlob 0
  let m2 := leftMasks2.getD bGlob 0
  let m3 := leftMasks3.getD bGlob 0
  runVertBlockGo B0 (e_stepN : ℤ) (zoneDtDen zid) (zoneE0 zid) (zoneE1 zid) (zoneM2G0 zid) (zoneM2L zid)
    32 (e0 : ℤ) m0 m1 m2 m3 0
    (initListFromSpec sk fuel e0 s0) (initCurFromSpec sk fuel e0 bs0)
    (initListFromSpec sk fuel e0 s1) (initCurFromSpec sk fuel e0 bs1)
    (initListFromSpec sk fuel e0 s2) (initCurFromSpec sk fuel e0 bs2)
    (initListFromSpec sk fuel e0 s3) (initCurFromSpec sk fuel e0 bs3)

def runVertRangeGo (s0 s1 s2 s3 : List TermSpec) (bs0 bs1 bs2 bs3 : TermSpec)
    (zid bStart : ℕ) : ℕ → ℤ → Bool × ℤ
  | 0, acc => (true, acc)
  | k + 1, acc =>
    let (ok1, v1) := runVertBlockWith s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid (bStart + k)
    if ok1 then runVertRangeGo s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart k (acc + v1) else (false, 0)

def checkVertChunk (zid bStart count : ℕ) (vCap : ℤ) : Bool :=
  let M := zoneM zid
  let s0 := mkSpecList M 0 M
  let s1 := mkSpecList M 1 M
  let s2 := mkSpecList M 2 M
  let s3 := mkSpecList M 3 M
  let bs0 := mkTermSpec (4 * M)
  let bs1 := mkTermSpec (4 * M + 1)
  let bs2 := mkTermSpec (4 * M + 2)
  let bs3 := mkTermSpec (4 * M + 3)
  let (ok, v) := runVertRangeGo s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart count 0
  ok && decide (v ≤ vCap)

-- Top edge checker: M = 16 (B = 129, 131, 133, 135), 27 steps along σ ∈ [13/20, 2], t = 40
def initTopItem (idx : ℕ) : TopCur :=
  let ln := logTbl.getD (2 * idx + 1) 0
  let (sr, si) := mkStep128 ln
  let (pr, pi) := cpowFuel 13 5120 sr si S 0
  let mag0 := (powSig0Tbl.getD idx 0 * powHalfTbl.getD idx 0) / S
  ⟨ln, powStepTbl.getD idx 0, (mag0 * pr) / S, (mag0 * pi) / S⟩

def initTopList (c : ℕ) : ℕ → List TopCur
  | 0 => []
  | k + 1 => initTopItem (4 * (15 - k) + c) :: initTopList c k

def marchTopList : List TopCur → ℤ → ℤ → ℤ → ℤ → List TopCur → H4 × List TopCur
  | [], r0, i0, dr0, di0, out => (⟨r0, i0, dr0, di0⟩, out)
  | t :: rest, r0, i0, dr0, di0, out =>
    marchTopList rest (r0 + t.zr) (i0 + t.zi)
      (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S)
      (⟨t.logn, t.ps, (t.zr * t.ps) / S, (t.zi * t.ps) / S⟩ :: out)

def stepTopClass (B : ℤ) (xs : List TopCur) (bd : TopCur) (sig : ℤ) : H4 × List TopCur × TopCur :=
  let (h, xs') := marchTopList xs 0 0 0 0 []
  let e := evalEm4Bdry B bd.logn sig (40 * S) bd.zr bd.zi
  let bd' : TopCur := ⟨bd.logn, bd.ps, (bd.zr * bd.ps) / S, (bd.zi * bd.ps) / S⟩
  (⟨h.r + e.r, h.i + e.i, h.dr + e.dr, h.di + e.di⟩, xs', bd')

def checkTopFunc (isG0 : Bool) (d : ℕ) (fr fi fdr fdi : ℤ) : Bool :=
  let E0 : ℤ := 41500000000
  let E1 : ℤ := if isG0 then 259500000000 else 218000000000
  let M2 : ℤ := if isG0 then 66 else 60
  let h_den : ℤ := 40
  let err_unit := E0 + E1 / h_den + (M2 * S) / (2 * h_den * h_den) + 3
  let un := dirNormUb d
  let val := dirDot d fr fi
  let lin := Int.natAbs (dirDot d fdr fdi)
  let m := val - (lin : ℤ) / h_den - (un * err_unit) / 1000 - 2
  let fn := normLb1 fr fi
  let fdn := normUb1 fdr fdi
  let lb := fn - E0 - (fdn + E1) / h_den - (M2 * S) / (2 * h_den * h_den) - 3
  let ub_fd := fdn + E1 + (M2 * S) / h_den + 2
  let bound_ok := if isG0 then decide (1000 * ub_fd ≤ 9998 * lb) else decide (ub_fd ≤ 10 * lb)
  decide (0 < m) && decide (0 ≤ fn) && decide (fn * fn ≤ fr * fr + fi * fi) &&
  decide (0 ≤ fdn) && decide (fdr * fdr + fdi * fdi ≤ fdn * fdn) && decide (0 < lb) && bound_ok

def step40S : ℤ := S / 40

def runTopGo : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ →
    List TopCur → TopCur → List TopCur → TopCur →
    List TopCur → TopCur → List TopCur → TopCur → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | rem + 1, sig_num, m0, m1, m2, m3, l0, b0, l1, b1, l2, b2, l3, b3 =>
    let sig := sig_num * step40S
    let (h0, l0', b0') := stepTopClass 129 l0 b0 sig
    let (h1, l1', b1') := stepTopClass 131 l1 b1 sig
    let (h2, l2', b2') := stepTopClass 133 l2 b2 sig
    let (h3, l3', b3') := stepTopClass 135 l3 b3 sig
    let l0r := h0.r + h1.r + h2.r + h3.r
    let l0i := h0.i + h1.i + h2.i + h3.i
    let l0dr := h0.dr + h1.dr + h2.dr + h3.dr
    let l0di := h0.di + h1.di + h2.di + h3.di
    let g0 := toG0 sig (40 * S) l0r l0i l0dr l0di
    let l1r := h0.r - h1.r + h2.r - h3.r
    let l1i := h0.i - h1.i + h2.i - h3.i
    let l1dr := h0.dr - h1.dr + h2.dr - h3.dr
    let l1di := h0.di - h1.di + h2.di - h3.di
    let l2r := h0.r - h1.r - h2.r + h3.r
    let l2i := h0.i - h1.i - h2.i + h3.i
    let l2dr := h0.dr - h1.dr - h2.dr + h3.dr
    let l2di := h0.di - h1.di - h2.di + h3.di
    let l3r := h0.r + h1.r - h2.r - h3.r
    let l3i := h0.i + h1.i - h2.i - h3.i
    let l3dr := h0.dr + h1.dr - h2.dr - h3.dr
    let l3di := h0.di + h1.di - h2.di - h3.di
    if checkTopFunc true (m0 &&& 7) g0.r g0.i g0.dr g0.di &&
       checkTopFunc false (m1 &&& 7) l1r l1i l1dr l1di &&
       checkTopFunc false (m2 &&& 7) l2r l2i l2dr l2di &&
       checkTopFunc false (m3 &&& 7) l3r l3i l3dr l3di then
      runTopGo rem (sig_num + 2) (m0 >>> 3) (m1 >>> 3) (m2 >>> 3) (m3 >>> 3)
        l0' b0' l1' b1' l2' b2' l3' b3'
    else false

def checkTopAll : Bool :=
  runTopGo 27 27 (topMasks.getD 0 0) (topMasks.getD 1 0) (topMasks.getD 2 0) (topMasks.getD 3 0)
    (initTopList 0 16) (initTopItem 64)
    (initTopList 1 16) (initTopItem 65)
    (initTopList 2 16) (initTopItem 66)
    (initTopList 3 16) (initTopItem 67)

theorem cert_top_ok : checkTopAll = true := by decide +kernel
theorem cert_z0a_ok : checkVertChunk 0 0 4 8610000000000 = true := by decide +kernel
theorem cert_z0b_ok : checkVertChunk 0 4 4 2334000000000 = true := by decide +kernel
theorem cert_z1a_ok : checkVertChunk 1 0 2 1022000000000 = true := by decide +kernel
theorem cert_z1b_ok : checkVertChunk 1 2 2 852000000000 = true := by decide +kernel
theorem cert_z1c_ok : checkVertChunk 1 4 2 677000000000 = true := by decide +kernel
theorem cert_z1d_ok : checkVertChunk 1 6 2 813000000000 = true := by decide +kernel
theorem cert_z1e_ok : checkVertChunk 1 8 2 363000000000 = true := by decide +kernel
theorem cert_z1f_ok : checkVertChunk 1 10 2 496000000000 = true := by decide +kernel
theorem cert_z1g_ok : checkVertChunk 1 12 2 493000000000 = true := by decide +kernel
theorem cert_z1h_ok : checkVertChunk 1 14 2 212000000000 = true := by decide +kernel
theorem cert_z2a_ok : checkVertChunk 2 0 2 782000000000 = true := by decide +kernel
theorem cert_z2b_ok : checkVertChunk 2 2 2 534000000000 = true := by decide +kernel
theorem cert_z2c_ok : checkVertChunk 2 4 2 338000000000 = true := by decide +kernel
theorem cert_z2d_ok : checkVertChunk 2 6 2 238000000000 = true := by decide +kernel
theorem cert_z3_0_ok : checkVertChunk 3 0 1 289000000000 = true := by decide +kernel
theorem cert_z3_1_ok : checkVertChunk 3 1 1 148000000000 = true := by decide +kernel
theorem cert_z3_2_ok : checkVertChunk 3 2 1 118000000000 = true := by decide +kernel
theorem cert_z3_3_ok : checkVertChunk 3 3 1 55000000000 = true := by decide +kernel
theorem cert_z3_4_ok : checkVertChunk 3 4 1 40000000000 = true := by decide +kernel
theorem cert_z3_5_ok : checkVertChunk 3 5 1 23000000000 = true := by decide +kernel
theorem cert_z3_6_ok : checkVertChunk 3 6 1 15000000000 = true := by decide +kernel
theorem cert_z3_7_ok : checkVertChunk 3 7 1 8000000000 = true := by decide +kernel
theorem cert_z3_8_ok : checkVertChunk 3 8 1 5000000000 = true := by decide +kernel
theorem cert_z3_9_ok : checkVertChunk 3 9 1 3000000000 = true := by decide +kernel

end B5Step4D3

namespace B5H3Mini

open scoped Real ComplexConjugate
open Complex MeasureTheory Filter

lemma ofReal_cpow_eq_cexp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x : ℂ) ^ w) = Complex.exp (w * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, mul_comm]

lemma norm_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖((x : ℂ) ^ w)‖ = x ^ w.re := by
  rw [ofReal_cpow_eq_cexp hx, Complex.norm_exp, Real.rpow_def_of_pos hx]
  congr 1; simp [mul_comm]


lemma hasDerivAt_const_cpow_neg (n : ℕ) (hn : 0 < n) (a : ℂ) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((n : ℂ) ^ (-z + a)))
      (-(Real.log (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s + a))) s := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : HasDerivAt (fun z : ℂ => (-z + a) * (Real.log (n : ℝ) : ℂ))
      (-(Real.log (n : ℝ) : ℂ)) s := by
    simpa using (((hasDerivAt_id s).neg).add_const a).mul_const (Real.log (n : ℝ) : ℂ)
  have h2 := h1.cexp
  have heq : (fun z : ℂ => Complex.exp ((-z + a) * (Real.log (n : ℝ) : ℂ))) =
      (fun z : ℂ => ((n : ℂ) ^ (-z + a))) := by
    ext z
    have h := ofReal_cpow_eq_cexp hpos (-z + a)
    simpa only [Complex.ofReal_natCast] using h.symm
  rw [heq] at h2
  have hval : Complex.exp ((-s + a) * (Real.log (n : ℝ) : ℂ)) * -(Real.log (n : ℝ) : ℂ) =
      -(Real.log (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s + a)) := by
    have hc : ((n : ℂ) ^ (-s + a)) = Complex.exp ((-s + a) * (Real.log (n : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_natCast] using ofReal_cpow_eq_cexp hpos (-s + a)
    rw [hc]; ring
  rwa [hval] at h2


noncomputable def H_em4_main (r M : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range M, (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
  (((8 * M + r : ℕ) : ℂ) ^ (1 - s)) / (8 * (s - 1)) +
  (1 / 2 : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s)) +
  ((8 : ℂ) * s / 12) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1)) -
  ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))


noncomputable def H_em4_main_d1 (r M : ℕ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range M, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) +
  ((((8 * M + r : ℕ) : ℂ) ^ (1 - s)) / 8) *
    (-(Real.log (8 * M + r : ℕ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) +
  (1 / 2 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ)) * (((8 * M + r : ℕ) : ℂ) ^ (-s)) +
  ((2 / 3 : ℂ) * (1 - s * (Real.log (8 * M + r : ℕ) : ℂ))) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1)) -
  ((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * M + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
    (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))

lemma hasDerivAt_H_em4_main (r M : ℕ) (hr : 0 < r) {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt (H_em4_main r M) (H_em4_main_d1 r M s) s := by
  unfold H_em4_main H_em4_main_d1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsum : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range M, (((8 * k + r : ℕ) : ℂ) ^ (-z)))
      (∑ k ∈ Finset.range M, (-(Real.log (8 * k + r : ℕ) : ℂ)) * (((8 * k + r : ℕ) : ℂ) ^ (-s))) s := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    simpa only [add_zero] using hasDerivAt_const_cpow_neg (8 * k + r) (by omega) 0 s
  have hB1 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (1 - z)))
      (-(Real.log (8 * M + r : ℕ) : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (1 - s))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) 1 s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + 1))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (1 - z))) := by ext z; congr 1; ring
    rw [heq] at h
    exact h.congr_deriv (by rw [show -s + 1 = 1 - s by ring])
  have ht1 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (1 - z)) / (8 * (z - 1)))
      (((((8 * M + r : ℕ) : ℂ) ^ (1 - s)) / 8) *
        (-(Real.log (8 * M + r : ℕ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2)) s := by
    have hden : HasDerivAt (fun z : ℂ => 8 * (z - 1)) 8 s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul (8 : ℂ)
    exact (hB1.div hden (mul_ne_zero (by norm_num) hs1')).congr_deriv (by field_simp [hs1'])
  have ht2 : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-z)))
      ((1 / 2 : ℂ) * (-(Real.log (8 * M + r : ℕ) : ℂ)) * (((8 * M + r : ℕ) : ℂ) ^ (-s))) s := by
    have h := (hasDerivAt_const_cpow_neg (8 * M + r) (by omega) 0 s).const_mul (1 / 2 : ℂ)
    simp only [add_zero] at h
    exact h.congr_deriv (by ring)
  have hBm1 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 1)))
      (-(Real.log (8 * M + r : ℕ) : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) (-1) s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + -1))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 1))) := by ext z; congr 1
    rw [heq] at h; exact h
  have ht3 : HasDerivAt (fun z : ℂ => ((8 : ℂ) * z / 12) * (((8 * M + r : ℕ) : ℂ) ^ (-z - 1)))
      (((2 / 3 : ℂ) * (1 - s * (Real.log (8 * M + r : ℕ) : ℂ))) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 1))) s := by
    have hp : HasDerivAt (fun z : ℂ => (8 : ℂ) * z / 12) (2 / 3 : ℂ) s :=
      (((hasDerivAt_id s).const_mul (8 : ℂ)).div_const (12 : ℂ)).congr_deriv (by norm_num)
    exact (hp.mul hBm1).congr_deriv (by ring)
  have hBm3 : HasDerivAt (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 3)))
      (-(Real.log (8 * M + r : ℕ) : ℂ) * (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))) s := by
    have h := hasDerivAt_const_cpow_neg (8 * M + r) (by omega) (-3) s
    have heq : (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z + -3))) =
        (fun z : ℂ => (((8 * M + r : ℕ) : ℂ) ^ (-z - 3))) := by ext z; congr 1
    rw [heq] at h; exact h
  have ht4 : HasDerivAt (fun z : ℂ => ((512 : ℂ) * z * (z + 1) * (z + 2) / 720) * (((8 * M + r : ℕ) : ℂ) ^ (-z - 3)))
      (((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (8 * M + r : ℕ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        (((8 * M + r : ℕ) : ℂ) ^ (-s - 3))) s := by
    have hp : HasDerivAt (fun z : ℂ => (512 : ℂ) * z * (z + 1) * (z + 2) / 720)
        ((32 / 45 : ℂ) * (3 * s ^ 2 + 6 * s + 2)) s := by
      have heq : (fun z : ℂ => (512 : ℂ) * z * (z + 1) * (z + 2) / 720) =
          fun z : ℂ => (32 / 45 : ℂ) * (z ^ 3 + 3 * z ^ 2 + 2 * z) := by ext z; ring
      rw [heq]
      exact (((((hasDerivAt_id s).pow 3).add (((hasDerivAt_id s).pow 2).const_mul 3)).add
        ((hasDerivAt_id s).const_mul 2)).const_mul (32 / 45 : ℂ)).congr_deriv (by dsimp; ring)
    exact (hp.mul hBm3).congr_deriv (by ring)
  exact (((hsum.add ht1).add ht2).add ht3).sub ht4

-- Explicit 1st and 2nd derivatives of H_em4_reg!

lemma taylor1_bounds {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {p v : ℂ} {tm h M2 : ℝ} (_hh : 0 ≤ h) (_hM2 : 0 ≤ M2)
    (hmem : ∀ τ ∈ Set.Icc (tm - h) (tm + h), p + (τ : ℂ) * v ∈ U)
    (hbd : ∀ τ ∈ Set.Icc (tm - h) (tm + h), ‖deriv (deriv f) (p + (τ : ℂ) * v)‖ ≤ M2) :
    (∀ τ ∈ Set.Icc (tm - h) (tm + h),
      ‖deriv f (p + (τ : ℂ) * v) - deriv f (p + (tm : ℂ) * v)‖ ≤ ‖v‖ * M2 * |τ - tm|) ∧
    (∀ τ ∈ Set.Icc (tm - h) (tm + h),
      ‖f (p + (τ : ℂ) * v) - f (p + (tm : ℂ) * v) - ((τ - tm : ℝ) : ℂ) * v * deriv f (p + (tm : ℂ) * v)‖ ≤
        ‖v‖ ^ 2 * M2 * (τ - tm) ^ 2 / 2) := by
  have hf1 : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hf2 : ContinuousOn (deriv (deriv f)) U := (hf1.deriv hU).continuousOn
  have hd1 : ∀ τ ∈ Set.Icc (tm - h) (tm + h),
      ‖deriv f (p + (τ : ℂ) * v) - deriv f (p + (tm : ℂ) * v)‖ ≤ ‖v‖ * M2 * |τ - tm| := by
    intro τ hτ
    have hsub : Set.uIcc tm τ ⊆ Set.Icc (tm - h) (tm + h) := by
      intro x hx
      rcases le_total tm τ with hle | hle
      · rw [Set.uIcc_of_le hle] at hx; exact ⟨by linarith [hτ.1, hx.1], by linarith [hτ.2, hx.2]⟩
      · rw [Set.uIcc_of_ge hle] at hx; exact ⟨by linarith [hτ.1, hx.1], by linarith [hτ.2, hx.2]⟩
    have hder : ∀ u ∈ Set.uIcc tm τ,
        HasDerivAt (fun x : ℝ => deriv f (p + (x : ℂ) * v)) (deriv (deriv f) (p + (u : ℂ) * v) * v) u := by
      intro u hu
      have hγ : HasDerivAt (fun x : ℝ => p + (x : ℂ) * v) v u := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const v).const_add p
      exact ((hf1.differentiableAt (hU.mem_nhds (hmem u (hsub hu)))).hasDerivAt).comp u hγ
    have hcont : ContinuousOn (fun u : ℝ => deriv (deriv f) (p + (u : ℂ) * v) * v) (Set.uIcc tm τ) := by
      intro u hu
      have h1 : ContinuousAt (fun x : ℝ => p + (x : ℂ) * v) u := by fun_prop
      have h2 := hf2.continuousAt (hU.mem_nhds (hmem u (hsub hu)))
      exact ((h2.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1).mul continuousAt_const).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    rw [← hftc]
    have hbound : ∀ u ∈ Set.uIoc tm τ, ‖deriv (deriv f) (p + (u : ℂ) * v) * v‖ ≤ ‖v‖ * M2 := by
      intro u hu
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hbd u (hsub (Set.uIoc_subset_uIcc hu))) (norm_nonneg v)
    exact intervalIntegral.norm_integral_le_of_norm_le_const hbound
  refine ⟨hd1, ?_⟩
  intro τ hτ
  have hsub : Set.uIcc tm τ ⊆ Set.Icc (tm - h) (tm + h) := by
    intro x hx
    rcases le_total tm τ with hle | hle
    · rw [Set.uIcc_of_le hle] at hx; exact ⟨by linarith [hτ.1, hx.1], by linarith [hτ.2, hx.2]⟩
    · rw [Set.uIcc_of_ge hle] at hx; exact ⟨by linarith [hτ.1, hx.1], by linarith [hτ.2, hx.2]⟩
  have hder : ∀ u ∈ Set.uIcc tm τ,
      HasDerivAt (fun x : ℝ => f (p + (x : ℂ) * v) - ((x - tm : ℝ) : ℂ) * v * deriv f (p + (tm : ℂ) * v))
        (v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))) u := by
    intro u hu
    have hγ : HasDerivAt (fun x : ℝ => p + (x : ℂ) * v) v u := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const v).const_add p
    have h1 := ((hf.differentiableAt (hU.mem_nhds (hmem u (hsub hu)))).hasDerivAt).comp u hγ
    have h2 : HasDerivAt (fun x : ℝ => ((x - tm : ℝ) : ℂ) * v * deriv f (p + (tm : ℂ) * v))
        (v * deriv f (p + (tm : ℂ) * v)) u := by
      have ha : HasDerivAt (fun x : ℝ => ((x - tm : ℝ) : ℂ)) 1 u := by
        simpa using ((hasDerivAt_id u).sub_const tm).ofReal_comp
      simpa [one_mul, mul_assoc] using (ha.mul_const v).mul_const (deriv f (p + (tm : ℂ) * v))
    exact (h1.sub h2).congr_deriv (by ring)
  have hcont : ContinuousOn (fun u : ℝ => v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v)))
      (Set.uIcc tm τ) := by
    intro u hu
    have h1 : ContinuousAt (fun x : ℝ => p + (x : ℂ) * v) u := by fun_prop
    have h2 := hf1.continuousOn.continuousAt (hU.mem_nhds (hmem u (hsub hu)))
    exact (continuousAt_const.mul ((h2.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1).sub continuousAt_const)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero] at hftc
  have heq_lhs : f (p + (τ : ℂ) * v) - f (p + (tm : ℂ) * v) - ((τ - tm : ℝ) : ℂ) * v * deriv f (p + (tm : ℂ) * v) =
      ∫ u in tm..τ, v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v)) := by
    rw [hftc]; ring
  rw [heq_lhs]
  rcases le_total tm τ with hle | hle
  · have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun u : ℝ => v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))) hle
    have hmono : ∫ u in tm..τ, ‖v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))‖ ≤
        ∫ u in tm..τ, ‖v‖ ^ 2 * M2 * (u - tm) := by
      refine intervalIntegral.integral_mono_on hle hcont.norm.intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
      rw [norm_mul]
      have h1 := hd1 u (hsub (by rwa [Set.uIcc_of_le hle]))
      rw [abs_of_nonneg (by linarith [hu.1])] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg v)
      linarith [show ‖v‖ * (‖v‖ * M2 * (u - tm)) = ‖v‖ ^ 2 * M2 * (u - tm) by ring]
    have heval : ∫ u in tm..τ, ‖v‖ ^ 2 * M2 * (u - tm) = ‖v‖ ^ 2 * M2 * (τ - tm) ^ 2 / 2 := by
      have hd : ∀ u ∈ Set.uIcc tm τ, HasDerivAt (fun x : ℝ => ‖v‖ ^ 2 * M2 * (x - tm) ^ 2 / 2)
          (‖v‖ ^ 2 * M2 * (u - tm)) u := fun u _ =>
        (((((hasDerivAt_id u).sub_const tm).pow 2).const_mul (‖v‖ ^ 2 * M2)).div_const 2).congr_deriv (by dsimp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    linarith
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun u : ℝ => v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))) hle
    have hmono : ∫ u in τ..tm, ‖v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))‖ ≤
        ∫ u in τ..tm, ‖v‖ ^ 2 * M2 * (tm - u) := by
      refine intervalIntegral.integral_mono_on hle (by
        have hc2 : ContinuousOn (fun u : ℝ => v * (deriv f (p + (u : ℂ) * v) - deriv f (p + (tm : ℂ) * v))) (Set.uIcc τ tm) := by
          rwa [Set.uIcc_comm]
        exact hc2.norm.intervalIntegrable) (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
      rw [norm_mul]
      have h1 := hd1 u (hsub (by rwa [Set.uIcc_of_ge hle]))
      rw [abs_of_nonpos (by linarith [hu.2])] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg v)
      linarith [show ‖v‖ * (‖v‖ * M2 * -(u - tm)) = ‖v‖ ^ 2 * M2 * (tm - u) by ring]
    have heval : ∫ u in τ..tm, ‖v‖ ^ 2 * M2 * (tm - u) = ‖v‖ ^ 2 * M2 * (τ - tm) ^ 2 / 2 := by
      have hd : ∀ u ∈ Set.uIcc τ tm, HasDerivAt (fun x : ℝ => -(‖v‖ ^ 2 * M2 * (tm - x) ^ 2 / 2))
          (‖v‖ ^ 2 * M2 * (tm - u)) u := fun u _ =>
        ((((((hasDerivAt_id u).const_sub tm).pow 2).const_mul (‖v‖ ^ 2 * M2)).div_const 2).neg).congr_deriv (by dsimp only [id_eq]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    linarith

lemma taylor1_logderiv_integral_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {p v : ℂ} {tm h M2 lb : ℝ} (hh : 0 ≤ h) (hM2 : 0 ≤ M2) (hlb : 0 < lb)
    (hmem : ∀ τ ∈ Set.Icc (tm - h) (tm + h), p + (τ : ℂ) * v ∈ U)
    (hbd : ∀ τ ∈ Set.Icc (tm - h) (tm + h), ‖deriv (deriv f) (p + (τ : ℂ) * v)‖ ≤ M2)
    (hflb : ∀ τ ∈ Set.Icc (tm - h) (tm + h), lb ≤ ‖f (p + (τ : ℂ) * v)‖) :
    ∫ τ in (tm - h)..(tm + h), ‖deriv f (p + (τ : ℂ) * v) / f (p + (τ : ℂ) * v)‖ ≤
      (2 * h) * (‖deriv f (p + (tm : ℂ) * v)‖ + (h / 2) * ‖v‖ * M2) / lb := by
  have hd1 := (taylor1_bounds hU hf hh hM2 hmem hbd).1
  have hf1 : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hle_end : tm - h ≤ tm + h := by linarith
  have hcont_lhs : ContinuousOn (fun τ : ℝ => ‖deriv f (p + (τ : ℂ) * v) / f (p + (τ : ℂ) * v)‖)
      (Set.uIcc (tm - h) (tm + h)) := by
    intro τ hτ
    rw [Set.uIcc_of_le hle_end] at hτ
    have h1 : ContinuousAt (fun x : ℝ => p + (x : ℂ) * v) τ := by fun_prop
    have h2 := hf1.continuousOn.continuousAt (hU.mem_nhds (hmem τ hτ))
    have h3 := hf.continuousOn.continuousAt (hU.mem_nhds (hmem τ hτ))
    have hne : f (p + (τ : ℂ) * v) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hlb (hflb τ hτ))
    exact (((h2.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1).div
      (h3.comp (f := fun x : ℝ => p + (x : ℂ) * v) h1) hne).norm).continuousWithinAt
  have hmono : ∫ τ in (tm - h)..(tm + h), ‖deriv f (p + (τ : ℂ) * v) / f (p + (τ : ℂ) * v)‖ ≤
      ∫ τ in (tm - h)..(tm + h), (‖deriv f (p + (tm : ℂ) * v)‖ + ‖v‖ * M2 * |τ - tm|) / lb := by
    refine intervalIntegral.integral_mono_on hle_end hcont_lhs.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun τ hτ => ?_
    rw [norm_div]
    have hnum : ‖deriv f (p + (τ : ℂ) * v)‖ ≤ ‖deriv f (p + (tm : ℂ) * v)‖ + ‖v‖ * M2 * |τ - tm| := by
      have h1 := hd1 τ hτ
      have h2 := norm_sub_norm_le (deriv f (p + (τ : ℂ) * v)) (deriv f (p + (tm : ℂ) * v))
      linarith
    exact div_le_div₀ (by positivity) hnum hlb (hflb τ hτ)
  have heval : ∫ τ in (tm - h)..(tm + h), (‖deriv f (p + (tm : ℂ) * v)‖ + ‖v‖ * M2 * |τ - tm|) / lb =
      (2 * h) * (‖deriv f (p + (tm : ℂ) * v)‖ + (h / 2) * ‖v‖ * M2) / lb := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    have habs : ∫ τ in (tm - h)..(tm + h), |τ - tm| = h ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := tm)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hL : ∫ τ in (tm - h)..tm, |τ - tm| = h ^ 2 / 2 := by
        have hc : ∫ τ in (tm - h)..tm, |τ - tm| = ∫ τ in (tm - h)..tm, (tm - τ) := by
          refine intervalIntegral.integral_congr fun τ hτ => ?_
          rw [Set.uIcc_of_le (by linarith)] at hτ
          rw [abs_of_nonpos (by linarith [hτ.2])]; ring
        rw [hc]
        have hd : ∀ u ∈ Set.uIcc (tm - h) tm, HasDerivAt (fun x : ℝ => -((tm - x) ^ 2 / 2)) (tm - u) u := fun u _ =>
          (((((hasDerivAt_id u).const_sub tm).pow 2).div_const 2).neg).congr_deriv (by dsimp only [id_eq]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
      have hR : ∫ τ in tm..(tm + h), |τ - tm| = h ^ 2 / 2 := by
        have hc : ∫ τ in tm..(tm + h), |τ - tm| = ∫ τ in tm..(tm + h), (τ - tm) := by
          refine intervalIntegral.integral_congr fun τ hτ => ?_
          rw [Set.uIcc_of_le (by linarith)] at hτ
          exact abs_of_nonneg (by linarith [hτ.1])
        rw [hc]
        have hd : ∀ u ∈ Set.uIcc tm (tm + h), HasDerivAt (fun x : ℝ => (x - tm) ^ 2 / 2) (u - tm) u := fun u _ =>
          ((((hasDerivAt_id u).sub_const tm).pow 2).div_const 2).congr_deriv (by dsimp only [id_eq]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
      linarith
    rw [habs]; ring
  linarith


end B5H3Mini

namespace B5Step4D4

open scoped Real ComplexConjugate
open Complex MeasureTheory Filter B5Step4C B5Step4D2 B5Step4D3 B5H3Mini

private lemma norm_add4_le' (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  le_trans (norm_add_le (a + b + c) d)
    (add_le_add (le_trans (norm_add_le (a + b) c) (add_le_add (norm_add_le a b) le_rfl)) le_rfl)

private lemma norm_add3_le' (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  le_trans (norm_add_le (a + b) c) (add_le_add (norm_add_le a b) le_rfl)

private lemma norm_sub3_le' (a b c : ℂ) : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  le_trans (norm_sub_le (a - b) c) (add_le_add (norm_sub_le a b) le_rfl)

private lemma norm_sub4_le' (a b c d : ℂ) : ‖a - b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  le_trans (norm_sub_le (a - b - c) d) (add_le_add (norm_sub3_le' a b c) le_rfl)


private lemma log_le_of_mul_pow2 {x y : ℝ} {k : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hle : x ≤ (2 : ℝ) ^ k * y) {b : ℝ}
    (hb : (k : ℝ) * (693148 / 1000000 : ℝ) + (y - 1) ≤ b) :
    Real.log x ≤ b := by
  have h1 := Real.log_le_log hx hle
  rw [Real.log_mul (by positivity) hy.ne', Real.log_pow] at h1
  have hlog2 : Real.log 2 < 693148 / 1000000 := by have := Real.log_two_lt_d9; linarith
  have hlogy := Real.log_le_sub_one_of_pos hy
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith


-- ### 2. Table Soundness (`logTbl_sound`, `powTbls_sound`)

private lemma checkLogTblGo_sound : ∀ N : ℕ, checkLogTblGo N = true → ∀ n < N, checkLogEntry n = true
  | 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | N + 1, h, n, hn => by
    unfold checkLogTblGo at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact checkLogTblGo_sound N h.2 n hlt
    · exact h.1

private lemma checkPowTblsGo_sound : ∀ N : ℕ, checkPowTblsGo N = true → ∀ n < N, checkPowEntry n = true
  | 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | N + 1, h, n, hn => by
    unfold checkPowTblsGo at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact checkPowTblsGo_sound N h.2 n hlt
    · exact h.1

lemma logTbl_sound : ∀ n : ℕ, 1 ≤ n → n < 136 →
    0 ≤ logTbl.getD n 0 ∧ logTbl.getD n 0 ≤ 6 * S ∧
    logErrTbl.getD n 0 ≤ 200 ∧
    |Real.log (n : ℝ) - toR (logTbl.getD n 0)| ≤ (logErrTbl.getD n 0 : ℝ) / SR := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 hn136
    have hent := checkLogTblGo_sound 136 cert_logTbl_ok n hn136
    by_cases h1 : n = 1
    · subst h1
      unfold checkLogEntry at hent
      have h10 : ((1 : ℕ) == 0) = false := rfl
      have h11 : ((1 : ℕ) == 1) = true := rfl
      rw [h10, h11] at hent
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hent
      rw [hent.1, hent.2]
      refine ⟨le_rfl, by unfold S; omega, by omega, ?_⟩
      simp [toR]
    · have hn2 : 2 ≤ n := by omega
      unfold checkLogEntry at hent
      have hne0 : (n == 0) = false := by simp; omega
      have hne1 : (n == 1) = false := by simp; omega
      rw [hne0, hne1] at hent
      simp only [Bool.false_eq_true, ↓reduceIte] at hent
      set v := logTbl.getD n 0
      set e := logErrTbl.getD n 0
      set d := logDivTbl.getD n 0
      have hcond : (decide (0 ≤ v) && decide (v ≤ 6 * S) && decide (e ≤ 200)) = true := by
        rcases Bool.eq_false_or_eq_true (decide (0 ≤ v) && decide (v ≤ 6 * S) && decide (e ≤ 200)) with ht | hf
        · exact ht
        · rw [hf] at hent; simp at hent
      rw [hcond] at hent; simp only [↓reduceIte] at hent
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hv0, hv6⟩, he200⟩
      refine ⟨hv0, hv6, he200, ?_⟩
      by_cases hd0 : d = 0
      · have hdeq : (d == 0) = true := by simp [hd0]
        rw [hdeq, if_pos rfl] at hent
        simp only [Bool.and_eq_true, beq_iff_eq] at hent
        have ⟨_, _, _, hprev⟩ := ih (n - 1) (by omega) (by omega) (by omega)
        have hmerc := mercatorLogRatio_approx (m := n - 1) (by omega)
        have hdiv_log : Real.log (n : ℝ) = Real.log ((n - 1 : ℕ) : ℝ) + Real.log ((((n - 1 : ℕ) : ℝ) + 1) / ((n - 1 : ℕ) : ℝ)) := by
          have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
          have h2 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show (n - 1) + 1 = n by omega)
          rw [h2, Real.log_div (by positivity) h1.ne']; ring
        have htoR : toR v = toR (logTbl.getD (n - 1) 0) + toR (mercatorLogRatio (n - 1)) := by
          rw [hent.1]; unfold toR; push_cast; ring
        rw [hdiv_log, htoR, hent.2]
        have hsplit : Real.log ((n - 1 : ℕ) : ℝ) + Real.log ((((n - 1 : ℕ) : ℝ) + 1) / ((n - 1 : ℕ) : ℝ)) -
            (toR (logTbl.getD (n - 1) 0) + toR (mercatorLogRatio (n - 1))) =
            (Real.log ((n - 1 : ℕ) : ℝ) - toR (logTbl.getD (n - 1) 0)) +
            (Real.log ((((n - 1 : ℕ) : ℝ) + 1) / ((n - 1 : ℕ) : ℝ)) - toR (mercatorLogRatio (n - 1))) := by ring
        rw [hsplit]
        have htri := abs_add_le (Real.log ((n - 1 : ℕ) : ℝ) - toR (logTbl.getD (n - 1) 0))
          (Real.log ((((n - 1 : ℕ) : ℝ) + 1) / ((n - 1 : ℕ) : ℝ)) - toR (mercatorLogRatio (n - 1)))
        have hmerc_eq : (((n - 1 + 1 : ℕ) : ℝ)) = ((n - 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hmerc_eq] at hmerc
        have hrhs : (((logErrTbl.getD (n - 1) 0 + 15 : ℕ) : ℝ)) / SR =
            ((logErrTbl.getD (n - 1) 0 : ℕ) : ℝ) / SR + 15 / SR := by push_cast; ring
        rw [hrhs]
        linarith
      · have hdne : (d == 0) = false := by simp [hd0]
        rw [hdne] at hent; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hent
        rcases hent with ⟨⟨⟨⟨hd2, hdn⟩, hmod⟩, hv_eq⟩, he_eq⟩
        have hq_ge1 : 1 ≤ n / d := Nat.div_pos (by omega) (by omega)
        have hq_lt : n / d < n := Nat.div_lt_self (by omega) (by omega)
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have ⟨_, _, _, hd_err⟩ := ih d hdn (by omega) (by omega)
        have ⟨_, _, _, hq_err⟩ := ih (n / d) hq_lt hq_ge1 (by omega)
        have hlog_eq : Real.log (n : ℝ) = Real.log (d : ℝ) + Real.log ((n / d : ℕ) : ℝ) := by
          have hcast : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
          rw [hcast, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
        have htoR : toR v = toR (logTbl.getD d 0) + toR (logTbl.getD (n / d) 0) := by
          rw [hv_eq]; unfold toR; push_cast; ring
        rw [hlog_eq, htoR, he_eq]
        have hsplit : Real.log (d : ℝ) + Real.log ((n / d : ℕ) : ℝ) -
            (toR (logTbl.getD d 0) + toR (logTbl.getD (n / d) 0)) =
            (Real.log (d : ℝ) - toR (logTbl.getD d 0)) +
            (Real.log ((n / d : ℕ) : ℝ) - toR (logTbl.getD (n / d) 0)) := by ring
        rw [hsplit]
        have htri := abs_add_le (Real.log (d : ℝ) - toR (logTbl.getD d 0))
          (Real.log ((n / d : ℕ) : ℝ) - toR (logTbl.getD (n / d) 0))
        push_cast; rw [add_div]
        linarith

lemma logTbl_approx {n : ℕ} (hn1 : 1 ≤ n) (hn136 : n < 136) :
    0 ≤ logTbl.getD n 0 ∧ logTbl.getD n 0 ≤ 6 * S ∧
    |Real.log (n : ℝ) - toR (logTbl.getD n 0)| ≤ 200 / SR := by
  have ⟨h1, h2, h3, h4⟩ := logTbl_sound n hn1 hn136
  refine ⟨h1, h2, le_trans h4 ?_⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast h3) SR_pos.le

lemma powTbls_sound {idx : ℕ} (hidx : idx < 68) :
    let n : ℕ := 2 * idx + 1
    0 ≤ powSig0Tbl.getD idx 0 ∧
    |toR (powSig0Tbl.getD idx 0) - (n : ℝ) ^ (-(13 : ℝ) / 20)| ≤ 1 / SR ∧
    0 ≤ powHalfTbl.getD idx 0 ∧
    |toR (powHalfTbl.getD idx 0) - (n : ℝ) ^ (-(1 : ℝ) / 40)| ≤ 1 / SR ∧
    0 ≤ powStepTbl.getD idx 0 ∧
    |toR (powStepTbl.getD idx 0) - (n : ℝ) ^ (-(1 : ℝ) / 20)| ≤ 1 / SR := by
  intro n
  have hent := checkPowTblsGo_sound 68 cert_powTbls_ok idx hidx
  unfold checkPowEntry at hent
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
  rcases hent with ⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, hb0⟩, hb1⟩, hb2⟩, hc0⟩, hc1⟩, hc2⟩
  have hn_cast : (2 * (idx : ℤ) + 1 : ℤ) = (n : ℤ) := by dsimp [n]
  rw [hn_cast] at ha1 ha2 hb1 hb2 hc1 hc2
  have hn_pos : 0 < n := by dsimp [n]; omega
  have ha_ok := pow_root_approx (n := n) (p := 13) (q := 20) hn_pos (by decide) ha0 ha1 ha2
  have hb_ok := pow_root_approx (n := n) (p := 1) (q := 40) hn_pos (by decide) hb0 (by simpa using hb1) (by simpa using hb2)
  have hc_ok := pow_root_approx (n := n) (p := 1) (q := 20) hn_pos (by decide) hc0 (by simpa using hc1) (by simpa using hc2)
  rw [abs_sub_comm] at ha_ok hb_ok hc_ok
  exact ⟨ha0, by simpa using ha_ok, hb0, by simpa using hb_ok, hc0, by simpa using hc_ok⟩

-- ### 3. Marching Term Invariants, `evalEm4Bdry`, and `toG0` Approximation

private lemma norm_nat_cpow_neg (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ‖((n : ℂ) ^ (-s))‖ = (n : ℝ) ^ (-s.re) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, norm_ofReal_cpow hnR]; simp

private lemma nat_cpow_neg_split (n : ℕ) (hn : 0 < n) (σ t : ℝ) :
    ((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ofReal_cpow_eq_cexp hnR, Real.rpow_def_of_pos hnR, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma norm_exp_real_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_exp_neg_real_I (θ : ℝ) : ‖Complex.exp (-(θ : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_cmul_approx' {ar ai br bi : ℤ} {z w : ℂ} {ez ew : ℝ}
    (hz : ‖toC ar ai - z‖ ≤ ez) (hw : ‖toC br bi - w‖ ≤ ew) :
    ‖toC (cmulR ar ai br bi) (cmulI ar ai br bi) - z * w‖ ≤
      ez * ‖w‖ + ‖z‖ * ew + ez * ew + 2 / SR := by
  have h := norm_cmul_approx hz hw; linarith

lemma mkTermSpec_sound {idx : ℕ} (hidx : idx < 68) :
    let n : ℕ := 2 * idx + 1
    let t := mkTermSpec idx
    0 ≤ t.logn ∧ t.logn ≤ 6 * S ∧ |Real.log (n : ℝ) - toR t.logn| ≤ 200 / SR ∧
    0 ≤ t.p0 ∧ |toR t.p0 - (n : ℝ) ^ (-(13 : ℝ) / 20)| ≤ 1 / SR ∧
    ‖toC t.sr t.si - Complex.exp ((-(Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 25 / SR ∧
    ‖toC t.bsr1 t.bsi1 - Complex.exp ((-(2 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 55 / SR ∧
    ‖toC t.bsr2 t.bsi2 - Complex.exp ((-(4 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 115 / SR ∧
    ‖toC t.bsr3 t.bsi3 - Complex.exp ((-(8 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 235 / SR := by
  intro n t
  have hlog := logTbl_approx (n := n) (by dsimp [n]; omega) (by dsimp [n]; omega)
  have hpow := powTbls_sound hidx
  have hfields :
      t.logn = logTbl.getD n 0 ∧ t.p0 = powSig0Tbl.getD idx 0 ∧
      t.sr = (mkStep128 (logTbl.getD n 0)).1 ∧ t.si = (mkStep128 (logTbl.getD n 0)).2 ∧
      t.bsr1 = cmulR t.sr t.si t.sr t.si ∧ t.bsi1 = cmulI t.sr t.si t.sr t.si ∧
      t.bsr2 = cmulR t.bsr1 t.bsi1 t.bsr1 t.bsi1 ∧ t.bsi2 = cmulI t.bsr1 t.bsi1 t.bsr1 t.bsi1 ∧
      t.bsr3 = cmulR t.bsr2 t.bsi2 t.bsr2 t.bsi2 ∧ t.bsi3 = cmulI t.bsr2 t.bsi2 t.bsr2 t.bsi2 := by
    dsimp only [t, n]
    unfold mkTermSpec
    rcases h : mkStep128 (logTbl.getD (2 * idx + 1) 0) with ⟨sr, si⟩
    dsimp only; rw [h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsr : ‖toC t.sr t.si - Complex.exp ((-(Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 25 / SR := by
    rw [hfields.2.2.1, hfields.2.2.2.1]
    exact mkStep128_approx hlog.1 hlog.2.1 hlog.2.2
  have hsq : ∀ (ar ai : ℤ) (θ e : ℝ), 0 ≤ e → e ≤ 1 / 1000 →
      ‖toC ar ai - Complex.exp (-(θ : ℂ) * I)‖ ≤ e →
      ‖toC (cmulR ar ai ar ai) (cmulI ar ai ar ai) - Complex.exp (-((2 * θ : ℝ) : ℂ) * I)‖ ≤
        (2 + 1 / 100) * e + 2 / SR := by
    intro ar ai θ e he0 he1 h
    have hexp : Complex.exp (-(θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I) = Complex.exp (-((2 * θ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]
    have hm := norm_cmul_approx' h h
    rw [norm_exp_neg_real_I θ] at hm
    have hee : e * e ≤ (1 / 1000 : ℝ) * e := mul_le_mul_of_nonneg_right he1 he0
    linarith
  have hSR_pos : (0 : ℝ) < SR := SR_pos
  have hSR_inv_pos : (0 : ℝ) < SR⁻¹ := inv_pos.mpr hSR_pos
  have hbs1 : ‖toC t.bsr1 t.bsi1 - Complex.exp ((-(2 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 55 / SR := by
    have h1 := hsq t.sr t.si (Real.log (n : ℝ) / 128) (25 / SR) (by positivity) (by rw [SR_val]; norm_num) hsr
    have heq : (2 * (Real.log (n : ℝ) / 128) : ℝ) = 2 * Real.log (n : ℝ) / 128 := by ring
    rw [heq] at h1
    rw [hfields.2.2.2.2.1, hfields.2.2.2.2.2.1]
    refine le_trans h1 ?_; simp only [div_eq_mul_inv]; linarith
  have hbs2 : ‖toC t.bsr2 t.bsi2 - Complex.exp ((-(4 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 115 / SR := by
    have h1 := hsq t.bsr1 t.bsi1 (2 * Real.log (n : ℝ) / 128) (55 / SR) (by positivity) (by rw [SR_val]; norm_num) hbs1
    have heq : (2 * (2 * Real.log (n : ℝ) / 128) : ℝ) = 4 * Real.log (n : ℝ) / 128 := by ring
    rw [heq] at h1
    rw [hfields.2.2.2.2.2.2.1, hfields.2.2.2.2.2.2.2.1]
    refine le_trans h1 ?_; simp only [div_eq_mul_inv]; linarith
  have hbs3 : ‖toC t.bsr3 t.bsi3 - Complex.exp ((-(8 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 235 / SR := by
    have h1 := hsq t.bsr2 t.bsi2 (4 * Real.log (n : ℝ) / 128) (115 / SR) (by positivity) (by rw [SR_val]; norm_num) hbs2
    have heq : (2 * (4 * Real.log (n : ℝ) / 128) : ℝ) = 8 * Real.log (n : ℝ) / 128 := by ring
    rw [heq] at h1
    rw [hfields.2.2.2.2.2.2.2.2.1, hfields.2.2.2.2.2.2.2.2.2]
    refine le_trans h1 ?_; simp only [div_eq_mul_inv]; linarith
  rw [hfields.1, hfields.2.1]
  exact ⟨hlog.1, hlog.2.1, hlog.2.2, hpow.1, hpow.2.1, hsr, hbs1, hbs2, hbs3⟩

private lemma initCurFromSpec_fields (sk fuel e0 : ℕ) (ts : TermSpec) :
    (initCurFromSpec sk fuel e0 ts).logn = ts.logn ∧
    (initCurFromSpec sk fuel e0 ts).zr = (ts.p0 * (cpowFuel fuel e0 ts.sr ts.si S 0).1) / S ∧
    (initCurFromSpec sk fuel e0 ts).zi = (ts.p0 * (cpowFuel fuel e0 ts.sr ts.si S 0).2) / S ∧
    (initCurFromSpec sk fuel e0 ts).bsr = (match sk with | 0 => ts.bsr1 | 1 => ts.bsr2 | _ => ts.bsr3) ∧
    (initCurFromSpec sk fuel e0 ts).bsi = (match sk with | 0 => ts.bsi1 | 1 => ts.bsi2 | _ => ts.bsi3) := by
  cases sk with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ k => cases k <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma initCurFromSpec_sound {idx sk fuel e0 : ℕ} (hidx : idx < 68)
    (hfuel : fuel ≤ 13) (he0 : e0 < 2 ^ fuel)
    {mag : ℝ} (hmag : (2 * idx + 1 : ℝ) ^ (-(13 : ℝ) / 20) ≤ mag) (_hmag1 : mag ≤ 1) :
    let n : ℕ := 2 * idx + 1
    let cur := initCurFromSpec sk fuel e0 (mkTermSpec idx)
    let eStep : ℕ := match sk with | 0 => 2 | 1 => 4 | _ => 8
    0 ≤ cur.logn ∧ cur.logn ≤ 6 * S ∧ |Real.log (n : ℝ) - toR cur.logn| ≤ 200 / SR ∧
    ‖toC cur.bsr cur.bsi - Complex.exp ((-(eStep * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 235 / SR ∧
    ‖toC cur.zr cur.zi - ((n : ℂ) ^ (-(((13 / 20 : ℝ) : ℂ) + (((e0 : ℝ) / 128 : ℝ) : ℂ) * I)))‖ ≤
      mag * (260000 / SR) + 4 / SR := by
  intro n cur eStep
  have hSR : (0 : ℝ) < SR := SR_pos
  have ht := mkTermSpec_sound hidx
  set ts := mkTermSpec idx
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hcp_bound : ((201 / 100 : ℝ) ^ fuel - 1) * (25 / SR + 4 / SR) ≤ 260000 / SR := by
    have hpow : (201 / 100 : ℝ) ^ fuel ≤ (201 / 100 : ℝ) ^ (13 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) hfuel
    have hnum : ((201 / 100 : ℝ) ^ (13 : ℕ) - 1) * 29 ≤ 260000 := by norm_num
    have hinv : 0 < SR⁻¹ := inv_pos.mpr SR_pos
    simp only [div_eq_mul_inv]
    nlinarith
  have hcp := cpowFuel_approx fuel e0 ts.sr ts.si S 0
    (Complex.exp ((-(Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)) 1 (25 / SR) 0
    he0 (norm_exp_neg_real_I _) (by simp) (div_nonneg (by norm_num) SR_pos.le) le_rfl
    ht.2.2.2.2.2.1 (by simp [toC_one]) (by linarith [hcp_bound, show (260000 : ℝ) / SR ≤ 1 / 100 by rw [SR_val]; norm_num])
  have hpow_exp : Complex.exp ((-(Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I) ^ e0 =
      Complex.exp ((-(e0 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hcp2 : ‖toC (cpowFuel fuel e0 ts.sr ts.si S 0).1 (cpowFuel fuel e0 ts.sr ts.si S 0).2 -
      Complex.exp ((-(e0 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 260000 / SR := by
    rw [one_mul, hpow_exp, zero_add] at hcp
    exact le_trans hcp hcp_bound
  set pr := (cpowFuel fuel e0 ts.sr ts.si S 0).1
  set pi := (cpowFuel fuel e0 ts.sr ts.si S 0).2
  set w := Complex.exp ((-(e0 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)
  have hzr_err : ‖toC ((ts.p0 * pr) / S) ((ts.p0 * pi) / S) - (toR ts.p0 : ℂ) * toC pr pi‖ ≤ 2 / SR := by
    have h1 := norm_toC_cmul_sub_le ts.p0 0 pr pi
    have heq1 : cmulR ts.p0 0 pr pi = (ts.p0 * pr) / S := by unfold cmulR; simp
    have heq2 : cmulI ts.p0 0 pr pi = (ts.p0 * pi) / S := by unfold cmulI; simp
    have heq3 : toC ts.p0 0 = (toR ts.p0 : ℂ) := by simp [toC, toR]
    rwa [heq1, heq2, heq3] at h1
  have hn_eq : (2 * (idx : ℝ) + 1) = (n : ℝ) := by dsimp [n]; push_cast; ring
  have hmag_n : (n : ℝ) ^ (-(13 : ℝ) / 20) ≤ mag := by rwa [← hn_eq]
  have hp0_nn : 0 ≤ toR ts.p0 := div_nonneg (by exact_mod_cast ht.2.2.2.1) SR_pos.le
  have hp0_err : |toR ts.p0 - (n : ℝ) ^ (-(13 : ℝ) / 20)| ≤ 1 / SR := ht.2.2.2.2.1
  have hprod_err : ‖(toR ts.p0 : ℂ) * toC pr pi - (((n : ℝ) ^ (-(13 : ℝ) / 20) : ℝ) : ℂ) * w‖ ≤
      mag * (260000 / SR) + 2 / SR := by
    have hsplit : (toR ts.p0 : ℂ) * toC pr pi - (((n : ℝ) ^ (-(13 : ℝ) / 20) : ℝ) : ℂ) * w =
        (((n : ℝ) ^ (-(13 : ℝ) / 20) : ℝ) : ℂ) * (toC pr pi - w) +
        ((toR ts.p0 - (n : ℝ) ^ (-(13 : ℝ) / 20) : ℝ) : ℂ) * w +
        ((toR ts.p0 - (n : ℝ) ^ (-(13 : ℝ) / 20) : ℝ) : ℂ) * (toC pr pi - w) := by push_cast; ring
    rw [hsplit]
    refine le_trans (norm_add3_le' _ _ _) ?_
    have hw_norm : ‖w‖ = 1 := norm_exp_neg_real_I _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm, mul_one,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have h1 : (n : ℝ) ^ (-(13 : ℝ) / 20) * ‖toC pr pi - w‖ ≤ mag * (260000 / SR) :=
      mul_le_mul hmag_n hcp2 (norm_nonneg _) (le_trans (Real.rpow_nonneg (Nat.cast_nonneg n) _) hmag_n)
    have h2 : |toR ts.p0 - (n : ℝ) ^ (-(13 : ℝ) / 20)| * ‖toC pr pi - w‖ ≤ (1 / SR) * (260000 / SR) :=
      mul_le_mul hp0_err hcp2 (norm_nonneg _) (by positivity)
    have h3 : (1 / SR) * (260000 / SR) ≤ 1 / SR := by rw [SR_val]; norm_num
    have h2sr : (2 : ℝ) / SR = 1 / SR + 1 / SR := by ring
    linarith
  have hfinal_z : ‖toC ((ts.p0 * pr) / S) ((ts.p0 * pi) / S) -
      ((n : ℂ) ^ (-(((13 / 20 : ℝ) : ℂ) + (((e0 : ℝ) / 128 : ℝ) : ℂ) * I)))‖ ≤
      mag * (260000 / SR) + 4 / SR := by
    rw [nat_cpow_neg_split n hn_pos (13 / 20) ((e0 : ℝ) / 128)]
    have hw_eq : Complex.exp ((-(((e0 : ℝ) / 128) * Real.log (n : ℝ)) : ℝ) * I) = w := by
      dsimp [w]; congr 1; push_cast; ring
    have hpow_eq : -(13 / 20 : ℝ) = -(13 : ℝ) / 20 := by ring
    rw [hw_eq, hpow_eq]
    have hsplit : toC ((ts.p0 * pr) / S) ((ts.p0 * pi) / S) - (((n : ℝ) ^ (-(13 : ℝ) / 20) : ℝ) : ℂ) * w =
        (toC ((ts.p0 * pr) / S) ((ts.p0 * pi) / S) - (toR ts.p0 : ℂ) * toC pr pi) +
        ((toR ts.p0 : ℂ) * toC pr pi - (((n : ℝ) ^ (-(13 : ℝ) / 20) : ℝ) : ℂ) * w) := by ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    have h4sr : (4 : ℝ) / SR = 2 / SR + 2 / SR := by ring
    linarith [hzr_err, hprod_err]
  have hf := initCurFromSpec_fields sk fuel e0 ts
  have hbs_ok : ‖toC cur.bsr cur.bsi - Complex.exp ((-(eStep * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 235 / SR := by
    change ‖toC (initCurFromSpec sk fuel e0 ts).bsr (initCurFromSpec sk fuel e0 ts).bsi - _‖ ≤ _
    rw [hf.2.2.2.1, hf.2.2.2.2]
    cases sk with
    | zero =>
      change ‖toC ts.bsr1 ts.bsi1 - Complex.exp ((-(((2 : ℕ) : ℝ) * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 235 / SR
      have h1 : ‖toC ts.bsr1 ts.bsi1 - Complex.exp ((-(2 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 55 / SR := ht.2.2.2.2.2.2.1
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
      refine le_trans h1 ?_
      simp only [div_eq_mul_inv]; linarith [inv_pos.mpr SR_pos]
    | succ sk1 =>
      cases sk1 with
      | zero =>
        change ‖toC ts.bsr2 ts.bsi2 - Complex.exp ((-(((4 : ℕ) : ℝ) * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 235 / SR
        have h1 : ‖toC ts.bsr2 ts.bsi2 - Complex.exp ((-(4 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 115 / SR := ht.2.2.2.2.2.2.2.1
        rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
        refine le_trans h1 ?_
        simp only [div_eq_mul_inv]; linarith [inv_pos.mpr SR_pos]
      | succ _ =>
        change ‖toC ts.bsr3 ts.bsi3 - Complex.exp ((-(((8 : ℕ) : ℝ) * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 235 / SR
        have h1 : ‖toC ts.bsr3 ts.bsi3 - Complex.exp ((-(8 * Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 235 / SR := ht.2.2.2.2.2.2.2.2
        rw [show ((8 : ℕ) : ℝ) = 8 by norm_num]; exact h1
  have hlog_eq : cur.logn = ts.logn := hf.1
  have hzr_eq : cur.zr = (ts.p0 * pr) / S ∧ cur.zi = (ts.p0 * pi) / S := ⟨hf.2.1, hf.2.2.1⟩
  rw [hlog_eq, hzr_eq.1, hzr_eq.2]
  exact ⟨ht.1, ht.2.1, ht.2.2.1, hbs_ok, hfinal_z⟩

-- Single vertical step invariant on one TermCur
lemma termCur_step_approx {t : TermCur} {n : ℕ} {σ τ dt mag ez : ℝ}
    (hn : 0 < n) (_hσ : 13 / 20 ≤ σ)
    (hmag : (n : ℝ) ^ (-σ) ≤ mag) (hmag1 : mag ≤ 1)
    (_hez0 : 0 ≤ ez) (hez1 : ez ≤ 1 / 1000)
    (hlog0 : 0 ≤ t.logn) (hlog6 : t.logn ≤ 6 * S) (hlog : |Real.log (n : ℝ) - toR t.logn| ≤ 200 / SR)
    (hbs : ‖toC t.bsr t.bsi - Complex.exp ((-(dt * Real.log (n : ℝ) : ℝ) : ℂ) * I)‖ ≤ 235 / SR)
    (hz : ‖toC t.zr t.zi - ((n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))‖ ≤ ez) :
    let s : ℂ := (σ : ℂ) + (τ : ℂ) * I
    let s' : ℂ := (σ : ℂ) + ((τ + dt : ℝ) : ℂ) * I
    ‖toC (-((t.logn * t.zr) / S)) (-((t.logn * t.zi) / S)) - (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-s))‖ ≤
      6 * ez + 205 / SR ∧
    ‖toC (cmulR t.zr t.zi t.bsr t.bsi) (cmulI t.zr t.zi t.bsr t.bsi) - ((n : ℂ) ^ (-s'))‖ ≤
      ez + mag * (240 / SR) + 3 / SR := by
  intro s s'
  have hns : ‖((n : ℂ) ^ (-s))‖ ≤ mag := by
    rw [norm_nat_cpow_neg n hn s]; simpa [s] using hmag
  have hns1 : ‖((n : ℂ) ^ (-s))‖ ≤ 1 := le_trans hns hmag1
  constructor
  · have hcm : ‖toC ((t.logn * t.zr) / S) ((t.logn * t.zi) / S) - (toR t.logn : ℂ) * toC t.zr t.zi‖ ≤ 2 / SR := by
      have h1 := norm_toC_cmul_sub_le t.logn 0 t.zr t.zi
      have e1 : cmulR t.logn 0 t.zr t.zi = (t.logn * t.zr) / S := by unfold cmulR; simp
      have e2 : cmulI t.logn 0 t.zr t.zi = (t.logn * t.zi) / S := by unfold cmulI; simp
      have e3 : toC t.logn 0 = (toR t.logn : ℂ) := by simp [toC, toR]
      rwa [e1, e2, e3] at h1
    have hneg_eq : toC (-((t.logn * t.zr) / S)) (-((t.logn * t.zi) / S)) - (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-s)) =
        -(toC ((t.logn * t.zr) / S) ((t.logn * t.zi) / S) - (Real.log (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s))) := by
      rw [toC_neg]; ring
    rw [hneg_eq, norm_neg]
    have hsplit : toC ((t.logn * t.zr) / S) ((t.logn * t.zi) / S) - (Real.log (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s)) =
        (toC ((t.logn * t.zr) / S) ((t.logn * t.zi) / S) - (toR t.logn : ℂ) * toC t.zr t.zi) +
        (toR t.logn : ℂ) * (toC t.zr t.zi - ((n : ℂ) ^ (-s))) +
        ((toR t.logn - Real.log (n : ℝ) : ℝ) : ℂ) * ((n : ℂ) ^ (-s)) := by push_cast; ring
    rw [hsplit]
    refine le_trans (norm_add3_le' _ _ _) ?_
    have hlog_le6 : |toR t.logn| ≤ 6 := by
      have hnn : 0 ≤ toR t.logn := div_nonneg (by exact_mod_cast hlog0) SR_pos.le
      rw [abs_of_nonneg hnn]; unfold toR; rw [div_le_iff₀ SR_pos]
      have : (t.logn : ℝ) ≤ ((6 * S : ℤ) : ℝ) := by exact_mod_cast hlog6
      push_cast at this; rw [show (S : ℝ) = SR by rfl] at this; linarith
    have h2 : ‖(toR t.logn : ℂ) * (toC t.zr t.zi - ((n : ℂ) ^ (-s)))‖ ≤ 6 * ez := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hlog_le6 hz (norm_nonneg _) (by norm_num)
    have h3 : ‖((toR t.logn - Real.log (n : ℝ) : ℝ) : ℂ) * ((n : ℂ) ^ (-s))‖ ≤ 200 / SR := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have := mul_le_mul hlog hns1 (norm_nonneg _) (div_nonneg (by norm_num) SR_pos.le)
      linarith
    have hSR_pos : (0 : ℝ) < SR := SR_pos
    linarith [hcm, h2, h3, show (2 : ℝ) / SR + 200 / SR ≤ 205 / SR by rw [SR_val]; norm_num]
  · have hSR_pos : (0 : ℝ) < SR := SR_pos
    have hmul_s : ((n : ℂ) ^ (-s)) * Complex.exp ((-(dt * Real.log (n : ℝ) : ℝ) : ℂ) * I) = ((n : ℂ) ^ (-s')) := by
      rw [nat_cpow_neg_split n hn σ τ, nat_cpow_neg_split n hn σ (τ + dt), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [← hmul_s]
    have hm := norm_cmul_approx' hz hbs
    have hexp1 : ‖Complex.exp ((-(dt * Real.log (n : ℝ) : ℝ) : ℂ) * I)‖ = 1 := norm_exp_neg_real_I _
    rw [hexp1, mul_one] at hm
    have h1 : ‖(n : ℂ) ^ (-s)‖ * (235 / SR) ≤ mag * (235 / SR) :=
      mul_le_mul_of_nonneg_right hns (by positivity)
    have h2 : ez * (235 / SR) ≤ 1 / SR := by
      have : (1 / 1000 : ℝ) * (235 / SR) ≤ 1 / SR := by simp only [div_eq_mul_inv]; linarith [inv_pos.mpr SR_pos]
      nlinarith [mul_le_mul_of_nonneg_right hez1 (show (0 : ℝ) ≤ 235 / SR by positivity)]
    have hmag0 : 0 ≤ mag := le_trans (norm_nonneg _) hns
    have hSR0 : 0 ≤ 1 / SR := div_nonneg zero_le_one SR_pos.le
    have h3 : mag * (235 / SR) ≤ mag * (240 / SR) := by
      refine mul_le_mul_of_nonneg_left ?_ hmag0
      simp only [div_eq_mul_inv]; linarith [inv_pos.mpr SR_pos]
    have h4 : (1 : ℝ) / SR + 2 / SR = 3 / SR := by ring
    linarith

-- List-marching soundness on a list of TermCur paired with residue indices `ns`
private lemma marchVertList_aux (σ τ dt ez : ℝ) (hσ : 13 / 20 ≤ σ) (hez0 : 0 ≤ ez) (hez1 : ez ≤ 1 / 1000) :
    ∀ (xs : List TermCur) (ns : List ℕ) (r0 i0 dr0 di0 : ℤ) (out : List TermCur) (outN : List ℕ),
      xs.length = ns.length →
      (∀ p ∈ xs.zip ns, 0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
        |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
        ‖toC p.1.bsr p.1.bsi - Complex.exp ((-(dt * Real.log (p.2 : ℝ) : ℝ) : ℂ) * I)‖ ≤ 235 / SR ∧
        ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))‖ ≤ ez) →
      (∀ p ∈ out.zip outN, 0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
        |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
        ‖toC p.1.bsr p.1.bsi - Complex.exp ((-(dt * Real.log (p.2 : ℝ) : ℝ) : ℂ) * I)‖ ≤ 235 / SR ∧
        ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-((σ : ℂ) + ((τ + dt : ℝ) : ℂ) * I)))‖ ≤ ez + 243 / SR) →
      out.length = outN.length →
      let res := marchVertList xs r0 i0 dr0 di0 out
      ‖toC res.1.r res.1.i - (toC r0 i0 + (ns.map fun n : ℕ => ((n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))).sum)‖ ≤
        (xs.length : ℝ) * ez ∧
      ‖toC res.1.dr res.1.di - (toC dr0 di0 + (ns.map fun n : ℕ => (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))).sum)‖ ≤
        (xs.length : ℝ) * (6 * ez + 205 / SR) ∧
      ∃ ns' : List ℕ, ns'.Perm (ns ++ outN) ∧ res.2.length = ns'.length ∧
        (∀ p ∈ res.2.zip ns', 0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
          |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
          ‖toC p.1.bsr p.1.bsi - Complex.exp ((-(dt * Real.log (p.2 : ℝ) : ℝ) : ℂ) * I)‖ ≤ 235 / SR ∧
          ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-((σ : ℂ) + ((τ + dt : ℝ) : ℂ) * I)))‖ ≤ ez + 243 / SR) := by
  intro xs
  induction xs with
  | nil =>
    intro ns r0 i0 dr0 di0 out outN hlen _ hout houtLen
    cases ns with
    | nil =>
      simp only [marchVertList, List.map_nil, List.sum_nil, add_zero, sub_self, norm_zero,
        List.length_nil, Nat.cast_zero, zero_mul, le_refl, true_and, List.nil_append]
      exact ⟨outN, List.Perm.refl _, houtLen, hout⟩
    | cons _ _ => simp at hlen
  | cons t rest ih =>
    intro ns r0 i0 dr0 di0 out outN hlen hxs hout houtLen
    cases ns with
    | nil => simp at hlen
    | cons n nrest =>
      have hlen' : rest.length = nrest.length := by simpa using hlen
      have ht_mem : (t, n) ∈ (t :: rest).zip (n :: nrest) := by simp
      have ⟨hn, hl0, hl6, hlog, hbs, hz⟩ := hxs (t, n) ht_mem
      have hmag1 : (n : ℝ) ^ (-σ) ≤ 1 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      have ⟨hd_err, hstep_err⟩ := termCur_step_approx hn hσ hmag1 le_rfl hez0 hez1 hl0 hl6 hlog hbs hz
      have hstep_err' : ‖toC (cmulR t.zr t.zi t.bsr t.bsi) (cmulI t.zr t.zi t.bsr t.bsi) -
          ((n : ℂ) ^ (-((σ : ℂ) + ((τ + dt : ℝ) : ℂ) * I)))‖ ≤ ez + 243 / SR := by
        refine le_trans hstep_err ?_
        have : (1 : ℝ) * (240 / SR) + 3 / SR = 243 / SR := by ring
        linarith
      let t' : TermCur := ⟨t.logn, t.bsr, t.bsi, cmulR t.zr t.zi t.bsr t.bsi, cmulI t.zr t.zi t.bsr t.bsi⟩
      have hout' : ∀ p ∈ (t' :: out).zip (n :: outN), 0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
          |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
          ‖toC p.1.bsr p.1.bsi - Complex.exp ((-(dt * Real.log (p.2 : ℝ) : ℝ) : ℂ) * I)‖ ≤ 235 / SR ∧
          ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-((σ : ℂ) + ((τ + dt : ℝ) : ℂ) * I)))‖ ≤ ez + 243 / SR := by
        intro p hp
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨hn, hl0, hl6, hlog, hbs, hstep_err'⟩
        · exact hout p hp'
      have hrest := ih nrest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S)
        (t' :: out) (n :: outN) hlen'
        (fun p hp => hxs p (by simp [hp])) hout' (by simp [houtLen])
      rcases hrest with ⟨hr_ih, hdr_ih, ns', hperm, hns'len, hns'ok⟩
      simp only [marchVertList, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, ns', hperm.trans (by
        have h1 : nrest ++ n :: outN = nrest ++ [n] ++ outN := by simp
        have h2 : n :: nrest ++ outN = [n] ++ nrest ++ outN := by simp
        rw [h1, h2]
        exact (List.perm_append_comm.append_right outN)), hns'len, hns'ok⟩
      · have hsplit : toC (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.r
            (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.i -
            (toC r0 i0 + ((n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)) + (nrest.map fun k : ℕ => ((k : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))).sum)) =
            (toC (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.r
              (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.i -
              (toC (r0 + t.zr) (i0 + t.zi) + (nrest.map fun k : ℕ => ((k : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))).sum)) +
            (toC t.zr t.zi - ((n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))) := by
          rw [toC_add]; ring
        rw [hsplit]
        linarith [norm_add_le
          (toC (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.r
            (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.i -
            (toC (r0 + t.zr) (i0 + t.zi) + (nrest.map fun k : ℕ => ((k : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))).sum))
          (toC t.zr t.zi - ((n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I))))]
      · have hsplit : toC (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.dr
            (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.di -
            (toC dr0 di0 + ((-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I))) +
              (nrest.map fun k : ℕ => (-(Real.log (k : ℝ) : ℂ)) * ((k : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))).sum)) =
            (toC (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.dr
              (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.di -
              (toC (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) +
                (nrest.map fun k : ℕ => (-(Real.log (k : ℝ) : ℂ)) * ((k : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))).sum)) +
            (toC (-((t.logn * t.zr) / S)) (-((t.logn * t.zi) / S)) -
              (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))) := by
          rw [toC_sub, toC_neg]; ring
        rw [hsplit]
        linarith [norm_add_le
          (toC (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.dr
            (marchVertList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.di -
            (toC (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) +
              (nrest.map fun k : ℕ => (-(Real.log (k : ℝ) : ℂ)) * ((k : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)))).sum))
          (toC (-((t.logn * t.zr) / S)) (-((t.logn * t.zi) / S)) -
            (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I))))]

-- `evalEm4Bdry` soundness: matches the 4 boundary terms of `H_em4_main` and `H_em4_main_d1`!
private lemma em4_scale_div (a b d : ℤ) (hd : 0 < d) :
    ‖toC (a / d) (b / d) - toC a b / (d : ℂ)‖ ≤ 2 / SR := by
  have h1 := abs_toR_ediv_sub_le a d hd
  have h2 := abs_toR_ediv_sub_le b d hd
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hdR : (d : ℂ) = ((d : ℝ) : ℂ) := by push_cast; rfl
  have hre_eq : (toC (a / d) (b / d) - toC a b / (d : ℂ)).re =
      toR (a / d) - ((a : ℝ) / (d : ℝ)) / SR := by
    rw [hdR]; simp [Complex.sub_re, toC, Complex.div_ofReal_re, toR]; ring
  have him_eq : (toC (a / d) (b / d) - toC a b / (d : ℂ)).im =
      toR (b / d) - ((b : ℝ) / (d : ℝ)) / SR := by
    rw [hdR]; simp [Complex.sub_im, toC, Complex.div_ofReal_im, toR]; ring
  rw [hre_eq, him_eq]
  have hadd : (1 : ℝ) / SR + 1 / SR = 2 / SR := by ring
  linarith

private lemma em4_mulZ (k a b : ℤ) : toC (k * a) (k * b) = (k : ℂ) * toC a b := by
  apply Complex.ext <;> simp [toC, toR, mul_div_assoc]

private lemma em4_toC_lB (lB a b : ℤ) :
    ‖toC ((lB * a) / S) ((lB * b) / S) - (toR lB : ℂ) * toC a b‖ ≤ 2 / SR := by
  have h1 := norm_toC_cmul_sub_le lB 0 a b
  have e1 : cmulR lB 0 a b = (lB * a) / S := by unfold cmulR; simp
  have e2 : cmulI lB 0 a b = (lB * b) / S := by unfold cmulI; simp
  have e3 : toC lB 0 = (toR lB : ℂ) := by simp [toC, toR]
  rwa [e1, e2, e3] at h1

private lemma evalEm4Bdry_t12 {B_nat : ℕ} {lB sig t br bi : ℤ} {s : ℂ} {q_ub ebd : ℝ}
    (_hB33 : 33 ≤ B_nat) (hB135 : B_nat ≤ 135)
    (hs_eq : toC sig t = s) (hs1 : s ≠ 1)
    (hq : ‖(s - 1)⁻¹‖ ≤ q_ub) (hq3 : q_ub ≤ 3)
    (hlB : |Real.log (B_nat : ℝ) - toR lB| ≤ 200 / SR)
    (hlogB_nn : 0 ≤ Real.log (B_nat : ℝ)) (hlogB_le6 : Real.log (B_nat : ℝ) ≤ 6)
    (htoR_lB_le6 : |toR lB| ≤ 6)
    (_hebd0 : 0 ≤ ebd) (hebd_hi : ebd ≤ 50000 / SR)
    (hb : ‖toC br bi - ((B_nat : ℂ) ^ (-s))‖ ≤ ebd)
    (hb_norm : ‖((B_nat : ℂ) ^ (-s))‖ ≤ 1 / 9)
    (hB_pow1 : ((B_nat : ℂ) ^ (1 - s)) = (B_nat : ℂ) * ((B_nat : ℂ) ^ (-s))) :
    let B : ℤ := (B_nat : ℤ)
    let fr := (B * br) / 8; let fi := (B * bi) / 8
    let qr := cdivR S 0 (sig - S) t; let qi := cdivI S 0 (sig - S) t
    let q2r := cmulR qr qi qr qi; let q2i := cmulI qr qi qr qi
    let t1r := cmulR fr fi qr qi; let t1i := cmulI fr fi qr qi
    let dqr := -((lB * qr) / S) - q2r; let dqi := -((lB * qi) / S) - q2i
    let dt1r := cmulR fr fi dqr dqi; let dt1i := cmulI fr fi dqr dqi
    let t2r := br / 2; let t2i := bi / 2
    let dt2r := -((lB * t2r) / S); let dt2i := -((lB * t2i) / S)
    ‖toC t1r t1i - ((B_nat : ℂ) ^ (1 - s)) / (8 * (s - 1))‖ ≤ 3 / 100000 ∧
    ‖toC dt1r dt1i - (((B_nat : ℂ) ^ (1 - s)) / 8) * (-(Real.log (B_nat : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2)‖ ≤ 25 / 100000 ∧
    ‖toC t2r t2i - (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s))‖ ≤ 1 / 1000000 ∧
    ‖toC dt2r dt2i - (1 / 2 : ℂ) * (-(Real.log (B_nat : ℝ) : ℂ)) * ((B_nat : ℂ) ^ (-s))‖ ≤ 1 / 100000 := by
  intro B fr fi qr qi q2r q2i t1r t1i dqr dqi dt1r dt1i t2r t2i dt2r dt2i
  have hB_le135 : (B_nat : ℝ) ≤ 135 := by exact_mod_cast hB135
  have hsm1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hSR_pos : (0 : ℝ) < SR := SR_pos
  have hfr_err : ‖toC fr fi - ((B_nat : ℂ) ^ (1 - s)) / 8‖ ≤ (135 / 8 : ℝ) * ebd + 2 / SR := by
    have h1 := em4_scale_div (B * br) (B * bi) 8 (by decide)
    rw [em4_mulZ] at h1
    have h2 : (B : ℂ) * toC br bi / (8 : ℂ) - ((B_nat : ℂ) ^ (1 - s)) / 8 =
        ((B_nat : ℂ) / 8) * (toC br bi - ((B_nat : ℂ) ^ (-s))) := by
      rw [hB_pow1]; dsimp [B]; push_cast; ring
    have h3 : ‖(B : ℂ) * toC br bi / (8 : ℂ) - ((B_nat : ℂ) ^ (1 - s)) / 8‖ ≤ (135 / 8 : ℝ) * ebd := by
      rw [h2, norm_mul, norm_div, Complex.norm_natCast, show ‖(8 : ℂ)‖ = 8 by norm_num]
      exact mul_le_mul (div_le_div_of_nonneg_right hB_le135 (by norm_num)) hb (norm_nonneg _) (by norm_num)
    have htri := norm_add_le (toC fr fi - (B : ℂ) * toC br bi / (8 : ℂ))
      ((B : ℂ) * toC br bi / (8 : ℂ) - ((B_nat : ℂ) ^ (1 - s)) / 8)
    have heq : (toC fr fi - (B : ℂ) * toC br bi / (8 : ℂ)) +
        ((B : ℂ) * toC br bi / (8 : ℂ) - ((B_nat : ℂ) ^ (1 - s)) / 8) =
        toC fr fi - ((B_nat : ℂ) ^ (1 - s)) / 8 := by ring
    rw [heq] at htri; dsimp [fr, fi] at htri ⊢; linarith
  have hfr_norm : ‖((B_nat : ℂ) ^ (1 - s)) / 8‖ ≤ 2 := by
    rw [hB_pow1, norm_div, norm_mul, Complex.norm_natCast, show ‖(8 : ℂ)‖ = 8 by norm_num]
    have : (B_nat : ℝ) * ‖(B_nat : ℂ) ^ (-s)‖ ≤ 135 * (1 / 9) :=
      mul_le_mul hB_le135 hb_norm (norm_nonneg _) (by norm_num)
    linarith
  have hsm1_toC : toC (sig - S) t = s - 1 := by
    have : toC (sig - S) t = toC sig t - toC S 0 := by rw [← toC_sub]; simp
    rw [this, hs_eq, toC_one]
  have hqr_err : ‖toC qr qi - (s - 1)⁻¹‖ ≤ 2 / SR := by
    have hden_pos : 0 < (sig - S) * (sig - S) + t * t := by
      by_contra hle; push Not at hle
      have h0 : sig - S = 0 ∧ t = 0 := ⟨by nlinarith [mul_self_nonneg (sig - S), mul_self_nonneg t],
        by nlinarith [mul_self_nonneg (sig - S), mul_self_nonneg t]⟩
      have : s - 1 = 0 := by rw [← hsm1_toC, h0.1, h0.2, toC_zero]
      exact hsm1_ne this
    have h1 := norm_toC_cdiv_sub_le S 0 (sig - S) t hden_pos
    rw [toC_one, hsm1_toC, one_div] at h1
    exact h1
  have hq2_err : ‖toC q2r q2i - (s - 1)⁻¹ ^ 2‖ ≤ 15 / SR := by
    rw [sq]
    have h1 := norm_cmul_approx' hqr_err hqr_err
    have hq_le3 : ‖(s - 1)⁻¹‖ ≤ 3 := le_trans hq hq3
    have hm1 : (2 / SR) * ‖(s - 1)⁻¹‖ ≤ (2 / SR) * 3 := mul_le_mul_of_nonneg_left hq_le3 (by positivity)
    have hm2 : ‖(s - 1)⁻¹‖ * (2 / SR) ≤ 3 * (2 / SR) := mul_le_mul_of_nonneg_right hq_le3 (by positivity)
    have hsq2 : (2 / SR) * (2 / SR) ≤ 1 / SR := by rw [SR_val]; norm_num
    have h15 : (2 / SR) * 3 + 3 * (2 / SR) + 1 / SR + 2 / SR = 15 / SR := by ring
    linarith [h1, hm1, hm2, hsq2, h15]
  have ht1_err : ‖toC t1r t1i - ((B_nat : ℂ) ^ (1 - s)) / (8 * (s - 1))‖ ≤ 3 / 100000 := by
    have heq : ((B_nat : ℂ) ^ (1 - s)) / (8 * (s - 1)) = (((B_nat : ℂ) ^ (1 - s)) / 8) * (s - 1)⁻¹ := by
      field_simp [hsm1_ne]
    rw [heq]
    have hm := norm_cmul_approx' hfr_err hqr_err
    have hq_le3 : ‖(s - 1)⁻¹‖ ≤ 3 := le_trans hq hq3
    have h1 : ((135 / 8 : ℝ) * ebd + 2 / SR) * ‖(s - 1)⁻¹‖ ≤ ((135 / 8 : ℝ) * (50000 / SR) + 2 / SR) * 3 := by gcongr
    have h2 : ‖((B_nat : ℂ) ^ (1 - s)) / 8‖ * (2 / SR) ≤ 2 * (2 / SR) := by gcongr
    have h3 : ((135 / 8 : ℝ) * ebd + 2 / SR) * (2 / SR) ≤ ((135 / 8 : ℝ) * (50000 / SR) + 2 / SR) * (2 / SR) := by gcongr
    linarith [hm, h1, h2, h3, show ((135 / 8 : ℝ) * (50000 / SR) + 2 / SR) * 3 + 2 * (2 / SR) +
      ((135 / 8 : ℝ) * (50000 / SR) + 2 / SR) * (2 / SR) + 2 / SR ≤ 3 / 100000 by rw [SR_val]; norm_num]
  have hdq_err : ‖toC dqr dqi - (-(Real.log (B_nat : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2)‖ ≤ 700 / SR := by
    have h1 := em4_toC_lB lB qr qi
    have hneg_eq : toC dqr dqi = -toC ((lB * qr) / S) ((lB * qi) / S) - toC q2r q2i := by
      dsimp [dqr, dqi]; rw [toC_sub, toC_neg]
    rw [hneg_eq]
    have hsplit : -toC ((lB * qr) / S) ((lB * qi) / S) - toC q2r q2i -
        (-(Real.log (B_nat : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) =
        -(toC ((lB * qr) / S) ((lB * qi) / S) - (toR lB : ℂ) * toC qr qi) -
        (toR lB : ℂ) * (toC qr qi - (s - 1)⁻¹) -
        ((toR lB - Real.log (B_nat : ℝ) : ℝ) : ℂ) * (s - 1)⁻¹ -
        (toC q2r q2i - (s - 1)⁻¹ ^ 2) := by
      rw [div_eq_mul_inv, one_div, inv_pow]; push_cast; ring
    rw [hsplit]
    refine le_trans (norm_sub4_le' _ _ _ _) ?_
    rw [norm_neg]
    have hq_le3 : ‖(s - 1)⁻¹‖ ≤ 3 := le_trans hq hq3
    have ha : ‖(toR lB : ℂ) * (toC qr qi - (s - 1)⁻¹)‖ ≤ 6 * (2 / SR) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul htoR_lB_le6 hqr_err (norm_nonneg _) (by norm_num)
    have hb' : ‖((toR lB - Real.log (B_nat : ℝ) : ℝ) : ℂ) * (s - 1)⁻¹‖ ≤ (200 / SR) * 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul hlB hq_le3 (norm_nonneg _) (by positivity)
    linarith [h1, ha, hb', hq2_err,
      show (2 : ℝ) / SR + 6 * (2 / SR) + (200 / SR) * 3 + 15 / SR ≤ 700 / SR by rw [SR_val]; norm_num]
  have hdq_norm : ‖-(Real.log (B_nat : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2‖ ≤ 27 := by
    have hq_le3 : ‖(s - 1)⁻¹‖ ≤ 3 := le_trans hq hq3
    have h1 : ‖-(Real.log (B_nat : ℝ) : ℂ) / (s - 1)‖ ≤ 18 := by
      rw [div_eq_mul_inv, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      exact le_trans (mul_le_mul hlogB_le6 hq_le3 (norm_nonneg _) (by norm_num)) (by norm_num)
    have h2 : ‖(1 : ℂ) / (s - 1) ^ 2‖ ≤ 9 := by
      rw [one_div, ← inv_pow, norm_pow]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hq_le3 2) (by norm_num)
    linarith [norm_sub_le (-(Real.log (B_nat : ℝ) : ℂ) / (s - 1)) ((1 : ℂ) / (s - 1) ^ 2)]
  have hdt1_err : ‖toC dt1r dt1i - (((B_nat : ℂ) ^ (1 - s)) / 8) * (-(Real.log (B_nat : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2)‖ ≤
      25 / 100000 := by
    have hm := norm_cmul_approx' hfr_err hdq_err
    have h1 : ((135 / 8 : ℝ) * ebd + 2 / SR) * ‖-(Real.log (B_nat : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2‖ ≤
        ((135 / 8 : ℝ) * (50000 / SR) + 2 / SR) * 27 := by gcongr
    have h2 : ‖((B_nat : ℂ) ^ (1 - s)) / 8‖ * (700 / SR) ≤ 2 * (700 / SR) := by gcongr
    have h3 : ((135 / 8 : ℝ) * ebd + 2 / SR) * (700 / SR) ≤
        ((135 / 8 : ℝ) * (50000 / SR) + 2 / SR) * (700 / SR) := by gcongr
    linarith [hm, h1, h2, h3, show ((135 / 8 : ℝ) * (50000 / SR) + 2 / SR) * 27 + 2 * (700 / SR) +
      ((135 / 8 : ℝ) * (50000 / SR) + 2 / SR) * (700 / SR) + 2 / SR ≤ 25 / 100000 by rw [SR_val]; norm_num]
  have ht2_err : ‖toC t2r t2i - (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s))‖ ≤ 1 / 1000000 := by
    have h1 := em4_scale_div br bi 2 (by decide)
    have h2 : toC br bi / (2 : ℂ) - (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s)) =
        (1 / 2 : ℂ) * (toC br bi - ((B_nat : ℂ) ^ (-s))) := by ring
    have h3 : ‖toC br bi / (2 : ℂ) - (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s))‖ ≤ (1 / 2 : ℝ) * ebd := by
      rw [h2, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]; gcongr
    have htri := norm_add_le (toC t2r t2i - toC br bi / (2 : ℂ)) (toC br bi / (2 : ℂ) - (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s)))
    have heq : (toC t2r t2i - toC br bi / (2 : ℂ)) + (toC br bi / (2 : ℂ) - (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s))) =
        toC t2r t2i - (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s)) := by ring
    rw [heq] at htri
    linarith [htri, h1, h3, show (2 : ℝ) / SR + (1 / 2 : ℝ) * (50000 / SR) ≤ 1 / 1000000 by rw [SR_val]; norm_num]
  have hdt2_err : ‖toC dt2r dt2i - (1 / 2 : ℂ) * (-(Real.log (B_nat : ℝ) : ℂ)) * ((B_nat : ℂ) ^ (-s))‖ ≤ 1 / 100000 := by
    have h1 := em4_toC_lB lB t2r t2i
    have hneg : toC dt2r dt2i = -toC ((lB * t2r) / S) ((lB * t2i) / S) := by dsimp [dt2r, dt2i]; rw [toC_neg]
    rw [hneg]
    have hsplit : -toC ((lB * t2r) / S) ((lB * t2i) / S) - (1 / 2 : ℂ) * (-(Real.log (B_nat : ℝ) : ℂ)) * ((B_nat : ℂ) ^ (-s)) =
        -(toC ((lB * t2r) / S) ((lB * t2i) / S) - (toR lB : ℂ) * toC t2r t2i) -
        (toR lB : ℂ) * (toC t2r t2i - (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s))) -
        ((toR lB - Real.log (B_nat : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s))) := by push_cast; ring
    rw [hsplit]
    refine le_trans (norm_sub3_le' _ _ _) ?_
    rw [norm_neg]
    have ha : ‖(toR lB : ℂ) * (toC t2r t2i - (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s)))‖ ≤ 6 * (1 / 1000000) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul htoR_lB_le6 ht2_err (norm_nonneg _) (by norm_num)
    have hb' : ‖((toR lB - Real.log (B_nat : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s)))‖ ≤ (200 / SR) * 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact mul_le_mul hlB (by linarith [hb_norm]) (by positivity) (by positivity)
    linarith [h1, ha, hb', show (2 : ℝ) / SR + 6 * (1 / 1000000) + (200 / SR) * 1 ≤ 1 / 100000 by rw [SR_val]; norm_num]
  exact ⟨ht1_err, hdt1_err, ht2_err, hdt2_err⟩

private lemma evalEm4Bdry_t3 {B_nat : ℕ} {lB sig t br bi : ℤ} {s : ℂ} {ebd : ℝ}
    (hB33 : 33 ≤ B_nat) (hs_eq : toC sig t = s) (hs_norm : ‖s‖ ≤ 41)
    (hlB : |Real.log (B_nat : ℝ) - toR lB| ≤ 200 / SR)
    (hlogB_nn : 0 ≤ Real.log (B_nat : ℝ)) (hlogB_le6 : Real.log (B_nat : ℝ) ≤ 6)
    (hebd0 : 0 ≤ ebd) (hebd_hi : ebd ≤ 50000 / SR)
    (hb : ‖toC br bi - ((B_nat : ℂ) ^ (-s))‖ ≤ ebd)
    (hb_norm : ‖((B_nat : ℂ) ^ (-s))‖ ≤ 1 / 9)
    (hB_powm1 : ((B_nat : ℂ) ^ (-s - 1)) = ((B_nat : ℂ) ^ (-s)) / (B_nat : ℂ)) :
    let B : ℤ := (B_nat : ℤ)
    let b1r := br / B; let b1i := bi / B
    let t3r := (2 * cmulR sig t b1r b1i) / 3; let t3i := (2 * cmulI sig t b1r b1i) / 3
    let u3r := S - (sig * lB) / S; let u3i := -((t * lB) / S)
    let dt3r := (2 * cmulR u3r u3i b1r b1i) / 3; let dt3i := (2 * cmulI u3r u3i b1r b1i) / 3
    ‖toC t3r t3i - ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1))‖ ≤ 1 / 1000000 ∧
    ‖toC dt3r dt3i - ((2 / 3 : ℂ) * (1 - s * (Real.log (B_nat : ℝ) : ℂ))) * ((B_nat : ℂ) ^ (-s - 1))‖ ≤ 1 / 100000 := by
  intro B b1r b1i t3r t3i u3r u3i dt3r dt3i
  have hB_ge33 : (33 : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hB33
  have hSR_pos : (0 : ℝ) < SR := SR_pos
  have hb1_err : ‖toC b1r b1i - ((B_nat : ℂ) ^ (-s - 1))‖ ≤ 2000 / SR := by
    have h1 := em4_scale_div br bi B (by dsimp [B]; omega)
    rw [hB_powm1]
    have h2 : ‖toC br bi / (B : ℂ) - ((B_nat : ℂ) ^ (-s)) / (B_nat : ℂ)‖ ≤ ebd / 33 := by
      have : toC br bi / (B : ℂ) - ((B_nat : ℂ) ^ (-s)) / (B_nat : ℂ) =
          (toC br bi - ((B_nat : ℂ) ^ (-s))) / (B_nat : ℂ) := by dsimp [B]; push_cast; ring
      rw [this, norm_div, Complex.norm_natCast]
      exact div_le_div₀ hebd0 hb (by norm_num) hB_ge33
    have htri := norm_add_le (toC b1r b1i - toC br bi / (B : ℂ)) (toC br bi / (B : ℂ) - ((B_nat : ℂ) ^ (-s)) / (B_nat : ℂ))
    have heq : (toC b1r b1i - toC br bi / (B : ℂ)) + (toC br bi / (B : ℂ) - ((B_nat : ℂ) ^ (-s)) / (B_nat : ℂ)) =
        toC b1r b1i - ((B_nat : ℂ) ^ (-s)) / (B_nat : ℂ) := by ring
    rw [heq] at htri
    linarith [htri, h1, h2, show (2 : ℝ) / SR + (50000 / SR) / 33 ≤ 2000 / SR by rw [SR_val]; norm_num]
  have hb1_norm : ‖((B_nat : ℂ) ^ (-s - 1))‖ ≤ 1 / 200 := by
    rw [hB_powm1, norm_div, Complex.norm_natCast]
    exact le_trans (div_le_div₀ (by norm_num) hb_norm (by norm_num) hB_ge33) (by norm_num)
  have ht3_err : ‖toC t3r t3i - ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1))‖ ≤ 1 / 1000000 := by
    have h1 := em4_scale_div (2 * cmulR sig t b1r b1i) (2 * cmulI sig t b1r b1i) 3 (by decide)
    rw [em4_mulZ] at h1
    have hm := norm_cmul_approx' (show ‖toC sig t - s‖ ≤ 0 by rw [hs_eq, sub_self, norm_zero]) hb1_err
    simp only [zero_mul, zero_add, add_zero] at hm
    have h2 : (2 : ℂ) * toC (cmulR sig t b1r b1i) (cmulI sig t b1r b1i) / (3 : ℂ) -
        ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1)) =
        (2 / 3 : ℂ) * (toC (cmulR sig t b1r b1i) (cmulI sig t b1r b1i) - s * ((B_nat : ℂ) ^ (-s - 1))) := by ring
    have h3 : ‖(2 : ℂ) * toC (cmulR sig t b1r b1i) (cmulI sig t b1r b1i) / (3 : ℂ) -
        ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1))‖ ≤ (2 / 3 : ℝ) * (41 * (2000 / SR) + 2 / SR) := by
      rw [h2, norm_mul, show ‖(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) by norm_num]
      have : ‖s‖ * (2000 / SR) + 2 / SR ≤ 41 * (2000 / SR) + 2 / SR := by gcongr
      exact mul_le_mul_of_nonneg_left (le_trans hm this) (by norm_num)
    have htri := norm_add_le (toC t3r t3i - (2 : ℂ) * toC (cmulR sig t b1r b1i) (cmulI sig t b1r b1i) / (3 : ℂ))
      ((2 : ℂ) * toC (cmulR sig t b1r b1i) (cmulI sig t b1r b1i) / (3 : ℂ) - ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1)))
    have heq : (toC t3r t3i - (2 : ℂ) * toC (cmulR sig t b1r b1i) (cmulI sig t b1r b1i) / (3 : ℂ)) +
        ((2 : ℂ) * toC (cmulR sig t b1r b1i) (cmulI sig t b1r b1i) / (3 : ℂ) - ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1))) =
        toC t3r t3i - ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1)) := by ring
    rw [heq] at htri
    linarith [htri, h1, h3, show (2 : ℝ) / SR + (2 / 3 : ℝ) * (41 * (2000 / SR) + 2 / SR) ≤ 1 / 1000000 by rw [SR_val]; norm_num]
  have hu3_err : ‖toC u3r u3i - (1 - s * (Real.log (B_nat : ℝ) : ℂ))‖ ≤ 9000 / SR := by
    have h1 := em4_toC_lB lB sig t
    have heq_u3 : toC u3r u3i = 1 - toC ((lB * sig) / S) ((lB * t) / S) := by
      dsimp [u3r, u3i]; rw [← toC_one, ← toC_sub]; congr 1 <;> ring
    rw [heq_u3]
    have hsplit : 1 - toC ((lB * sig) / S) ((lB * t) / S) - (1 - s * (Real.log (B_nat : ℝ) : ℂ)) =
        -(toC ((lB * sig) / S) ((lB * t) / S) - (toR lB : ℂ) * toC sig t) -
        ((toR lB - Real.log (B_nat : ℝ) : ℝ) : ℂ) * s := by rw [hs_eq]; push_cast; ring
    rw [hsplit]
    have htri := norm_sub_le (-(toC ((lB * sig) / S) ((lB * t) / S) - (toR lB : ℂ) * toC sig t))
      (((toR lB - Real.log (B_nat : ℝ) : ℝ) : ℂ) * s)
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at htri
    have h2 : |Real.log (B_nat : ℝ) - toR lB| * ‖s‖ ≤ (200 / SR) * 41 := mul_le_mul hlB hs_norm (norm_nonneg _) (by positivity)
    linarith [htri, h1, h2, show (2 : ℝ) / SR + (200 / SR) * 41 ≤ 9000 / SR by rw [SR_val]; norm_num]
  have hu3_norm : ‖(1 : ℂ) - s * (Real.log (B_nat : ℝ) : ℂ)‖ ≤ 250 := by
    have h1 : ‖s * (Real.log (B_nat : ℝ) : ℂ)‖ ≤ 41 * 6 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      exact mul_le_mul hs_norm hlogB_le6 hlogB_nn (by norm_num)
    linarith [norm_sub_le (1 : ℂ) (s * (Real.log (B_nat : ℝ) : ℂ)), norm_one (α := ℂ)]
  have hdt3_err : ‖toC dt3r dt3i - ((2 / 3 : ℂ) * (1 - s * (Real.log (B_nat : ℝ) : ℂ))) * ((B_nat : ℂ) ^ (-s - 1))‖ ≤
      1 / 100000 := by
    have h1 := em4_scale_div (2 * cmulR u3r u3i b1r b1i) (2 * cmulI u3r u3i b1r b1i) 3 (by decide)
    rw [em4_mulZ] at h1
    have hm := norm_cmul_approx' hu3_err hb1_err
    have h2 : (2 : ℂ) * toC (cmulR u3r u3i b1r b1i) (cmulI u3r u3i b1r b1i) / (3 : ℂ) -
        ((2 / 3 : ℂ) * (1 - s * (Real.log (B_nat : ℝ) : ℂ))) * ((B_nat : ℂ) ^ (-s - 1)) =
        (2 / 3 : ℂ) * (toC (cmulR u3r u3i b1r b1i) (cmulI u3r u3i b1r b1i) -
          (1 - s * (Real.log (B_nat : ℝ) : ℂ)) * ((B_nat : ℂ) ^ (-s - 1))) := by ring
    have h3 : ‖(2 : ℂ) * toC (cmulR u3r u3i b1r b1i) (cmulI u3r u3i b1r b1i) / (3 : ℂ) -
        ((2 / 3 : ℂ) * (1 - s * (Real.log (B_nat : ℝ) : ℂ))) * ((B_nat : ℂ) ^ (-s - 1))‖ ≤
        (2 / 3 : ℝ) * ((9000 / SR) * (1 / 200) + 250 * (2000 / SR) + (9000 / SR) * (2000 / SR) + 2 / SR) := by
      rw [h2, norm_mul, show ‖(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) by norm_num]
      refine mul_le_mul_of_nonneg_left (le_trans hm ?_) (by norm_num)
      have ha : (9000 / SR) * ‖(B_nat : ℂ) ^ (-s - 1)‖ ≤ (9000 / SR) * (1 / 200) := by gcongr
      have hb' : ‖(1 : ℂ) - s * (Real.log (B_nat : ℝ) : ℂ)‖ * (2000 / SR) ≤ 250 * (2000 / SR) := by gcongr
      exact add_le_add (add_le_add (add_le_add ha hb') le_rfl) le_rfl
    have hsplit : toC dt3r dt3i - ((2 / 3 : ℂ) * (1 - s * (Real.log (B_nat : ℝ) : ℂ))) * ((B_nat : ℂ) ^ (-s - 1)) =
        (toC dt3r dt3i - (2 : ℂ) * toC (cmulR u3r u3i b1r b1i) (cmulI u3r u3i b1r b1i) / (3 : ℂ)) +
        ((2 : ℂ) * toC (cmulR u3r u3i b1r b1i) (cmulI u3r u3i b1r b1i) / (3 : ℂ) -
          ((2 / 3 : ℂ) * (1 - s * (Real.log (B_nat : ℝ) : ℂ))) * ((B_nat : ℂ) ^ (-s - 1))) := by ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    have hnum : (2 : ℝ) / SR + (2 / 3 : ℝ) * ((9000 / SR) * (1 / 200) + 250 * (2000 / SR) +
        (9000 / SR) * (2000 / SR) + 2 / SR) ≤ 1 / 100000 := by rw [SR_val]; norm_num
    exact le_trans (add_le_add h1 h3) hnum
  exact ⟨ht3_err, hdt3_err⟩

private lemma evalEm4Bdry_t4 {B_nat : ℕ} {lB sig t br bi : ℤ} {s : ℂ} {ebd : ℝ}
    (hB33 : 33 ≤ B_nat) (hs_eq : toC sig t = s) (hs_norm : ‖s‖ ≤ 41)
    (hlB : |Real.log (B_nat : ℝ) - toR lB| ≤ 200 / SR)
    (hlogB_nn : 0 ≤ Real.log (B_nat : ℝ)) (hlogB_le6 : Real.log (B_nat : ℝ) ≤ 6)
    (htoR_lB_le6 : |toR lB| ≤ 6)
    (hebd0 : 0 ≤ ebd) (hebd_hi : ebd ≤ 50000 / SR)
    (hb : ‖toC br bi - ((B_nat : ℂ) ^ (-s))‖ ≤ ebd)
    (hb_norm : ‖((B_nat : ℂ) ^ (-s))‖ ≤ 1 / 9)
    (hB_powm3 : ((B_nat : ℂ) ^ (-s - 3)) = ((B_nat : ℂ) ^ (-s)) / ((B_nat : ℂ) ^ 3)) :
    let B : ℤ := (B_nat : ℤ)
    let B3 := B * B * B
    let b3r := br / B3; let b3i := bi / B3
    let p01r := cmulR sig t (sig + S) t; let p01i := cmulI sig t (sig + S) t
    let Pr := cmulR p01r p01i (sig + 2 * S) t; let Pi := cmulI p01r p01i (sig + 2 * S) t
    let s2r := cmulR sig t sig t; let s2i := cmulI sig t sig t
    let Ppr := 3 * s2r + 6 * sig + 2 * S; let Ppi := 3 * s2i + 6 * t
    let t4r := -((32 * cmulR Pr Pi b3r b3i) / 45); let t4i := -((32 * cmulI Pr Pi b3r b3i) / 45)
    let u4r := Ppr - (lB * Pr) / S; let u4i := Ppi - (lB * Pi) / S
    let dt4r := -((32 * cmulR u4r u4i b3r b3i) / 45); let dt4i := -((32 * cmulI u4r u4i b3r b3i) / 45)
    ‖toC t4r t4i - (-((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * ((B_nat : ℂ) ^ (-s - 3)))‖ ≤ 1 / 1000000 ∧
    ‖toC dt4r dt4i - (-((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) -
      (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2)))) * ((B_nat : ℂ) ^ (-s - 3)))‖ ≤ 1 / 100000 := by
  intro B B3 b3r b3i p01r p01i Pr Pi s2r s2i Ppr Ppi t4r t4i u4r u4i dt4r dt4i
  have hB_ge33 : (33 : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hB33
  have hSR_pos : (0 : ℝ) < SR := SR_pos
  have hb3_err : ‖toC b3r b3i - ((B_nat : ℂ) ^ (-s - 3))‖ ≤ 5 / SR := by
    have hB3_pos : 0 < B3 := by dsimp [B3, B]; positivity
    have h1 := em4_scale_div br bi B3 hB3_pos
    rw [hB_powm3]
    have hB3_ge : (35937 : ℝ) ≤ (B_nat : ℝ) ^ 3 := by
      have : (33 : ℝ) ^ 3 ≤ (B_nat : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hB_ge33 3
      norm_num at this; linarith
    have h2 : ‖toC br bi / (B3 : ℂ) - ((B_nat : ℂ) ^ (-s)) / ((B_nat : ℂ) ^ 3)‖ ≤ ebd / 35937 := by
      have : toC br bi / (B3 : ℂ) - ((B_nat : ℂ) ^ (-s)) / ((B_nat : ℂ) ^ 3) =
          (toC br bi - ((B_nat : ℂ) ^ (-s))) / ((B_nat : ℂ) ^ 3) := by dsimp [B3, B]; push_cast; ring
      rw [this, norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div₀ hebd0 hb (by norm_num) hB3_ge
    have htri := norm_add_le (toC b3r b3i - toC br bi / (B3 : ℂ)) (toC br bi / (B3 : ℂ) - ((B_nat : ℂ) ^ (-s)) / ((B_nat : ℂ) ^ 3))
    have heq : (toC b3r b3i - toC br bi / (B3 : ℂ)) + (toC br bi / (B3 : ℂ) - ((B_nat : ℂ) ^ (-s)) / ((B_nat : ℂ) ^ 3)) =
        toC b3r b3i - ((B_nat : ℂ) ^ (-s)) / ((B_nat : ℂ) ^ 3) := by ring
    rw [heq] at htri
    linarith [htri, h1, h2, show (2 : ℝ) / SR + (50000 / SR) / 35937 ≤ 5 / SR by rw [SR_val]; norm_num]
  have hb3_norm : ‖((B_nat : ℂ) ^ (-s - 3))‖ ≤ 1 / 300000 := by
    rw [hB_powm3, norm_div, norm_pow, Complex.norm_natCast]
    have hB3_ge : (35937 : ℝ) ≤ (B_nat : ℝ) ^ 3 := by
      have : (33 : ℝ) ^ 3 ≤ (B_nat : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hB_ge33 3
      norm_num at this; linarith
    exact le_trans (div_le_div₀ (by norm_num) hb_norm (by norm_num) hB3_ge) (by norm_num)
  have hsp1_toC : toC (sig + S) t = s + 1 := by
    have : toC (sig + S) t = toC sig t + toC S 0 := by rw [← toC_add]; simp
    rw [this, hs_eq, toC_one]
  have hsp2_toC : toC (sig + 2 * S) t = s + 2 := by
    have : toC (sig + 2 * S) t = toC sig t + toC S 0 + toC S 0 := by rw [← toC_add, ← toC_add]; congr 1 <;> ring
    rw [this, hs_eq, toC_one]; ring
  have hP_err : ‖toC Pr Pi - s * (s + 1) * (s + 2)‖ ≤ 90 / SR := by
    have hp01 : ‖toC p01r p01i - s * (s + 1)‖ ≤ 2 / SR := by
      have h1 := norm_toC_cmul_sub_le sig t (sig + S) t
      rwa [hs_eq, hsp1_toC] at h1
    have hsp2_norm : ‖s + 2‖ ≤ 43 := by linarith [norm_add_le s (2 : ℂ), show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hsp2_err : ‖toC (sig + 2 * S) t - (s + 2)‖ ≤ 0 := by rw [hsp2_toC, sub_self, norm_zero]
    have hm := norm_cmul_approx' hp01 hsp2_err
    simp only [mul_zero, add_zero] at hm
    have hbd : (2 / SR) * ‖s + 2‖ + 2 / SR ≤ 90 / SR := by
      have : (2 / SR) * ‖s + 2‖ ≤ (2 / SR) * 43 := by gcongr
      rw [SR_val] at this ⊢; linarith
    exact le_trans hm hbd
  have hP_norm : ‖s * (s + 1) * (s + 2)‖ ≤ 75000 := by
    have h1 : ‖s + 1‖ ≤ 42 := by linarith [norm_add_le s (1 : ℂ), norm_one (α := ℂ)]
    have h2 : ‖s + 2‖ ≤ 43 := by linarith [norm_add_le s (2 : ℂ), show ‖(2 : ℂ)‖ = 2 by norm_num]
    rw [norm_mul, norm_mul]
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 41 * 42 * 43 := by gcongr
      _ ≤ 75000 := by norm_num
  have hPp_err : ‖toC Ppr Ppi - (3 * s ^ 2 + 6 * s + 2)‖ ≤ 6 / SR := by
    have hs2 : ‖toC s2r s2i - s ^ 2‖ ≤ 2 / SR := by
      have h1 := norm_toC_cmul_sub_le sig t sig t
      rwa [hs_eq, ← sq] at h1
    have heq : toC Ppr Ppi = (3 : ℂ) * toC s2r s2i + (6 : ℂ) * toC sig t + (2 : ℂ) * toC S 0 := by
      dsimp [Ppr, Ppi]; apply Complex.ext <;> simp [toC, toR] <;> ring
    rw [heq, hs_eq, toC_one]
    have hsub : (3 : ℂ) * toC s2r s2i + (6 : ℂ) * s + (2 : ℂ) * 1 - (3 * s ^ 2 + 6 * s + 2) =
        (3 : ℂ) * (toC s2r s2i - s ^ 2) := by ring
    rw [hsub, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    linarith [show (3 : ℝ) * (2 / SR) = 6 / SR by ring]
  have hPp_norm : ‖(3 : ℂ) * s ^ 2 + 6 * s + 2‖ ≤ 5300 := by
    refine le_trans (norm_add3_le' _ _ _) ?_
    simp only [norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(6 : ℂ)‖ = 6 by norm_num,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    nlinarith [norm_nonneg s]
  have ht4_err : ‖toC t4r t4i - (-((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * ((B_nat : ℂ) ^ (-s - 3)))‖ ≤
      1 / 1000000 := by
    have h1 := em4_scale_div (32 * cmulR Pr Pi b3r b3i) (32 * cmulI Pr Pi b3r b3i) 45 (by decide)
    rw [em4_mulZ] at h1
    have hm := norm_cmul_approx' hP_err hb3_err
    have hneg_eq : toC t4r t4i = -toC ((32 * cmulR Pr Pi b3r b3i) / 45) ((32 * cmulI Pr Pi b3r b3i) / 45) := by
      dsimp [t4r, t4i]; rw [toC_neg]
    rw [hneg_eq]
    have hsub : -toC ((32 * cmulR Pr Pi b3r b3i) / 45) ((32 * cmulI Pr Pi b3r b3i) / 45) -
        (-((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * ((B_nat : ℂ) ^ (-s - 3))) =
        -(toC ((32 * cmulR Pr Pi b3r b3i) / 45) ((32 * cmulI Pr Pi b3r b3i) / 45) -
          (32 : ℂ) * toC (cmulR Pr Pi b3r b3i) (cmulI Pr Pi b3r b3i) / (45 : ℂ)) -
        (32 / 45 : ℂ) * (toC (cmulR Pr Pi b3r b3i) (cmulI Pr Pi b3r b3i) - s * (s + 1) * (s + 2) * ((B_nat : ℂ) ^ (-s - 3))) := by ring
    rw [hsub]
    have htri := norm_sub_le (-(toC ((32 * cmulR Pr Pi b3r b3i) / 45) ((32 * cmulI Pr Pi b3r b3i) / 45) -
        (32 : ℂ) * toC (cmulR Pr Pi b3r b3i) (cmulI Pr Pi b3r b3i) / (45 : ℂ)))
      ((32 / 45 : ℂ) * (toC (cmulR Pr Pi b3r b3i) (cmulI Pr Pi b3r b3i) - s * (s + 1) * (s + 2) * ((B_nat : ℂ) ^ (-s - 3))))
    rw [norm_neg, norm_mul, show ‖(32 / 45 : ℂ)‖ = (32 / 45 : ℝ) by norm_num] at htri
    have hm' : ‖toC (cmulR Pr Pi b3r b3i) (cmulI Pr Pi b3r b3i) - s * (s + 1) * (s + 2) * ((B_nat : ℂ) ^ (-s - 3))‖ ≤
        (90 / SR) * (1 / 300000) + 75000 * (5 / SR) + (90 / SR) * (5 / SR) + 2 / SR := by
      refine le_trans hm ?_; gcongr
    linarith [htri, h1, hm', show (2 : ℝ) / SR + (32 / 45 : ℝ) * ((90 / SR) * (1 / 300000) +
      75000 * (5 / SR) + (90 / SR) * (5 / SR) + 2 / SR) ≤ 1 / 1000000 by rw [SR_val]; norm_num]
  have hu4_err : ‖toC u4r u4i - ((3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2)))‖ ≤
      16000000 / SR := by
    have h1 := em4_toC_lB lB Pr Pi
    have heq : toC u4r u4i = toC Ppr Ppi - toC ((lB * Pr) / S) ((lB * Pi) / S) := by
      dsimp [u4r, u4i]; rw [toC_sub]
    rw [heq]
    have hsplit : toC Ppr Ppi - toC ((lB * Pr) / S) ((lB * Pi) / S) -
        ((3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2))) =
        (toC Ppr Ppi - (3 * s ^ 2 + 6 * s + 2)) -
        (toC ((lB * Pr) / S) ((lB * Pi) / S) - (toR lB : ℂ) * toC Pr Pi) -
        (toR lB : ℂ) * (toC Pr Pi - s * (s + 1) * (s + 2)) -
        ((toR lB - Real.log (B_nat : ℝ) : ℝ) : ℂ) * (s * (s + 1) * (s + 2)) := by push_cast; ring
    rw [hsplit]
    refine le_trans (norm_sub4_le' _ _ _ _) ?_
    have ha : ‖(toR lB : ℂ) * (toC Pr Pi - s * (s + 1) * (s + 2))‖ ≤ 6 * (90 / SR) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul htoR_lB_le6 hP_err (norm_nonneg _) (by norm_num)
    have hb' : ‖((toR lB - Real.log (B_nat : ℝ) : ℝ) : ℂ) * (s * (s + 1) * (s + 2))‖ ≤ (200 / SR) * 75000 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul hlB hP_norm (norm_nonneg _) (by positivity)
    linarith [hPp_err, h1, ha, hb',
      show (6 : ℝ) / SR + 2 / SR + 6 * (90 / SR) + (200 / SR) * 75000 ≤ 16000000 / SR by rw [SR_val]; norm_num]
  have hu4_norm : ‖(3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2))‖ ≤ 460000 := by
    have h1 : ‖(Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2))‖ ≤ 6 * 75000 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB_nn]
      exact mul_le_mul hlogB_le6 hP_norm (norm_nonneg _) (by norm_num)
    linarith [norm_sub_le (3 * s ^ 2 + 6 * s + 2) ((Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2)))]
  have hdt4_err : ‖toC dt4r dt4i - (-((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) -
      (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2)))) * ((B_nat : ℂ) ^ (-s - 3)))‖ ≤ 1 / 100000 := by
    have h1 := em4_scale_div (32 * cmulR u4r u4i b3r b3i) (32 * cmulI u4r u4i b3r b3i) 45 (by decide)
    rw [em4_mulZ] at h1
    have hm := norm_cmul_approx' hu4_err hb3_err
    have hneg_eq : toC dt4r dt4i = -toC ((32 * cmulR u4r u4i b3r b3i) / 45) ((32 * cmulI u4r u4i b3r b3i) / 45) := by
      dsimp [dt4r, dt4i]; rw [toC_neg]
    rw [hneg_eq]
    have hsub : -toC ((32 * cmulR u4r u4i b3r b3i) / 45) ((32 * cmulI u4r u4i b3r b3i) / 45) -
        (-((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2)))) * ((B_nat : ℂ) ^ (-s - 3))) =
        -(toC ((32 * cmulR u4r u4i b3r b3i) / 45) ((32 * cmulI u4r u4i b3r b3i) / 45) -
          (32 : ℂ) * toC (cmulR u4r u4i b3r b3i) (cmulI u4r u4i b3r b3i) / (45 : ℂ)) -
        (32 / 45 : ℂ) * (toC (cmulR u4r u4i b3r b3i) (cmulI u4r u4i b3r b3i) -
          ((3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2))) * ((B_nat : ℂ) ^ (-s - 3))) := by ring
    rw [hsub]
    have htri := norm_sub_le (-(toC ((32 * cmulR u4r u4i b3r b3i) / 45) ((32 * cmulI u4r u4i b3r b3i) / 45) -
        (32 : ℂ) * toC (cmulR u4r u4i b3r b3i) (cmulI u4r u4i b3r b3i) / (45 : ℂ)))
      ((32 / 45 : ℂ) * (toC (cmulR u4r u4i b3r b3i) (cmulI u4r u4i b3r b3i) -
        ((3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2))) * ((B_nat : ℂ) ^ (-s - 3))))
    rw [norm_neg, norm_mul, show ‖(32 / 45 : ℂ)‖ = (32 / 45 : ℝ) by norm_num] at htri
    have hm' : ‖toC (cmulR u4r u4i b3r b3i) (cmulI u4r u4i b3r b3i) -
        ((3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2))) * ((B_nat : ℂ) ^ (-s - 3))‖ ≤
        (16000000 / SR) * (1 / 300000) + 460000 * (5 / SR) + (16000000 / SR) * (5 / SR) + 2 / SR := by
      refine le_trans hm ?_; gcongr
    linarith [htri, h1, hm', show (2 : ℝ) / SR + (32 / 45 : ℝ) * ((16000000 / SR) * (1 / 300000) +
      460000 * (5 / SR) + (16000000 / SR) * (5 / SR) + 2 / SR) ≤ 1 / 100000 by rw [SR_val]; norm_num]
  exact ⟨ht4_err, hdt4_err⟩

lemma evalEm4Bdry_approx {B_nat : ℕ} {lB sig t br bi : ℤ} {s : ℂ} {q_ub ebd : ℝ}
    (hB33 : 33 ≤ B_nat) (hB135 : B_nat ≤ 135)
    (hsig : toR sig = s.re) (ht : toR t = s.im)
    (hre1 : 13 / 20 ≤ s.re) (hre2 : s.re ≤ 2) (him0 : 0 ≤ s.im) (him40 : s.im ≤ 40)
    (hs1 : s ≠ 1) (hq : ‖(s - 1)⁻¹‖ ≤ q_ub) (_hq_pos : 0 < q_ub) (hq3 : q_ub ≤ 3)
    (hlog0 : 0 ≤ lB) (hlog6 : lB ≤ 6 * S) (hlB : |Real.log (B_nat : ℝ) - toR lB| ≤ 200 / SR)
    (hebd0 : 0 ≤ ebd) (hebd_hi : ebd ≤ 50000 / SR)
    (hb : ‖toC br bi - ((B_nat : ℂ) ^ (-s))‖ ≤ ebd) :
    let e := evalEm4Bdry (B_nat : ℤ) lB sig t br bi
    let val_exact : ℂ :=
      ((B_nat : ℂ) ^ (1 - s)) / (8 * (s - 1)) +
      (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s)) +
      ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1)) -
      ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * ((B_nat : ℂ) ^ (-s - 3))
    let d1_exact : ℂ :=
      (((B_nat : ℂ) ^ (1 - s)) / 8) * (-(Real.log (B_nat : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) +
      (1 / 2 : ℂ) * (-(Real.log (B_nat : ℝ) : ℂ)) * ((B_nat : ℂ) ^ (-s)) +
      ((2 / 3 : ℂ) * (1 - s * (Real.log (B_nat : ℝ) : ℂ))) * ((B_nat : ℂ) ^ (-s - 1)) -
      ((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2)))) *
        ((B_nat : ℂ) ^ (-s - 3))
    ‖toC e.r e.i - val_exact‖ ≤ 5 / 100000 ∧
    ‖toC e.dr e.di - d1_exact‖ ≤ 3 / 10000 := by
  intro e val_exact d1_exact
  have hBpos : (0 : ℝ) < (B_nat : ℝ) := by exact_mod_cast (show 0 < B_nat by omega)
  have hB_ge33 : (33 : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hB33
  have hs_eq : toC sig t = s := by apply Complex.ext <;> simp [toC, hsig, ht]
  have hs_norm : ‖s‖ ≤ 41 := by
    have hsq : ‖s‖ ^ 2 ≤ 41 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg s]
  have hB_pow1 : ((B_nat : ℂ) ^ (1 - s)) = (B_nat : ℂ) * ((B_nat : ℂ) ^ (-s)) := by
    have hcast : (B_nat : ℂ) = ((B_nat : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ofReal_cpow_eq_cexp hBpos, ofReal_cpow_eq_cexp hBpos]
    have h1 : ((B_nat : ℝ) : ℂ) = Complex.exp (Real.log (B_nat : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hBpos]
    conv_rhs => rw [h1, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hB_powm1 : ((B_nat : ℂ) ^ (-s - 1)) = ((B_nat : ℂ) ^ (-s)) / (B_nat : ℂ) := by
    have hcast : (B_nat : ℂ) = ((B_nat : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ofReal_cpow_eq_cexp hBpos, ofReal_cpow_eq_cexp hBpos]
    have h1 : ((B_nat : ℝ) : ℂ) = Complex.exp (Real.log (B_nat : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hBpos]
    conv_rhs => rw [h1, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hB_powm3 : ((B_nat : ℂ) ^ (-s - 3)) = ((B_nat : ℂ) ^ (-s)) / ((B_nat : ℂ) ^ 3) := by
    have hcast : (B_nat : ℂ) = ((B_nat : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ofReal_cpow_eq_cexp hBpos, ofReal_cpow_eq_cexp hBpos]
    have h1 : ((B_nat : ℝ) : ℂ) ^ 3 = Complex.exp ((3 : ℂ) * (Real.log (B_nat : ℝ) : ℂ)) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hBpos]
    conv_rhs => rw [h1, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hb_norm : ‖((B_nat : ℂ) ^ (-s))‖ ≤ 1 / 9 := by
    rw [norm_nat_cpow_neg B_nat (by omega) s]
    have h1 : (B_nat : ℝ) ^ (-s.re) ≤ (33 : ℝ) ^ (-(13 : ℝ) / 20) := by
      calc (B_nat : ℝ) ^ (-s.re) ≤ (33 : ℝ) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hB_ge33 (by linarith)
        _ ≤ (33 : ℝ) ^ (-(13 : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine le_trans h1 ?_
    have hpow : ((33 : ℝ) ^ (-(13 : ℝ) / 20)) ^ (20 : ℕ) ≤ (1 / 9 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast ((33 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (-(13 : ℝ) / 20) * (20 : ℕ) = -((13 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast, div_pow, one_pow, inv_eq_one_div,
        div_le_div_iff₀ (by norm_num) (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  have hlogB_le6 : Real.log (B_nat : ℝ) ≤ 6 := by
    have h1 : (B_nat : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) * (1 : ℝ) := by norm_num; exact_mod_cast (show B_nat ≤ 256 by omega)
    exact log_le_of_mul_pow2 hBpos one_pos h1 (by norm_num)
  have hlogB_nn : 0 ≤ Real.log (B_nat : ℝ) := Real.log_nonneg (by linarith)
  have htoR_lB_le6 : |toR lB| ≤ 6 := by
    have hnn : 0 ≤ toR lB := div_nonneg (by exact_mod_cast hlog0) SR_pos.le
    rw [abs_of_nonneg hnn]; unfold toR; rw [div_le_iff₀ SR_pos]
    have : (lB : ℝ) ≤ ((6 * S : ℤ) : ℝ) := by exact_mod_cast hlog6
    push_cast at this; rw [show (S : ℝ) = SR by rfl] at this; linarith
  set B : ℤ := (B_nat : ℤ)
  set fr := (B * br) / 8; set fi := (B * bi) / 8
  set qr := cdivR S 0 (sig - S) t; set qi := cdivI S 0 (sig - S) t
  set q2r := cmulR qr qi qr qi; set q2i := cmulI qr qi qr qi
  set t1r := cmulR fr fi qr qi; set t1i := cmulI fr fi qr qi
  set dqr := -((lB * qr) / S) - q2r; set dqi := -((lB * qi) / S) - q2i
  set dt1r := cmulR fr fi dqr dqi; set dt1i := cmulI fr fi dqr dqi
  set t2r := br / 2; set t2i := bi / 2
  set dt2r := -((lB * t2r) / S); set dt2i := -((lB * t2i) / S)
  set b1r := br / B; set b1i := bi / B
  set t3r := (2 * cmulR sig t b1r b1i) / 3; set t3i := (2 * cmulI sig t b1r b1i) / 3
  set u3r := S - (sig * lB) / S; set u3i := -((t * lB) / S)
  set dt3r := (2 * cmulR u3r u3i b1r b1i) / 3; set dt3i := (2 * cmulI u3r u3i b1r b1i) / 3
  set B3 := B * B * B
  set b3r := br / B3; set b3i := bi / B3
  set p01r := cmulR sig t (sig + S) t; set p01i := cmulI sig t (sig + S) t
  set Pr := cmulR p01r p01i (sig + 2 * S) t; set Pi := cmulI p01r p01i (sig + 2 * S) t
  set s2r := cmulR sig t sig t; set s2i := cmulI sig t sig t
  set Ppr := 3 * s2r + 6 * sig + 2 * S; set Ppi := 3 * s2i + 6 * t
  set t4r := -((32 * cmulR Pr Pi b3r b3i) / 45); set t4i := -((32 * cmulI Pr Pi b3r b3i) / 45)
  set u4r := Ppr - (lB * Pr) / S; set u4i := Ppi - (lB * Pi) / S
  set dt4r := -((32 * cmulR u4r u4i b3r b3i) / 45); set dt4i := -((32 * cmulI u4r u4i b3r b3i) / 45)
  have ⟨ht1_err, hdt1_err, ht2_err, hdt2_err⟩ :=
    evalEm4Bdry_t12 hB33 hB135 hs_eq hs1 hq hq3 hlB hlogB_nn hlogB_le6 htoR_lB_le6 hebd0 hebd_hi hb hb_norm hB_pow1
  have ⟨ht3_err, hdt3_err⟩ :=
    evalEm4Bdry_t3 hB33 hs_eq hs_norm hlB hlogB_nn hlogB_le6 hebd0 hebd_hi hb hb_norm hB_powm1
  have ⟨ht4_err, hdt4_err⟩ :=
    evalEm4Bdry_t4 hB33 hs_eq hs_norm hlB hlogB_nn hlogB_le6 htoR_lB_le6 hebd0 hebd_hi hb hb_norm hB_powm3
  constructor
  · have hsum : toC e.r e.i - val_exact =
        (toC t1r t1i - ((B_nat : ℂ) ^ (1 - s)) / (8 * (s - 1))) +
        (toC t2r t2i - (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s))) +
        (toC t3r t3i - ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1))) +
        (toC t4r t4i - (-((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * ((B_nat : ℂ) ^ (-s - 3)))) := by
      dsimp [e, evalEm4Bdry, val_exact]
      simp only [toC_add]; ring
    rw [hsum]
    refine le_trans (norm_add4_le' _ _ _ _) ?_
    linarith [ht1_err, ht2_err, ht3_err, ht4_err]
  · have hsum : toC e.dr e.di - d1_exact =
        (toC dt1r dt1i - (((B_nat : ℂ) ^ (1 - s)) / 8) * (-(Real.log (B_nat : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2)) +
        (toC dt2r dt2i - (1 / 2 : ℂ) * (-(Real.log (B_nat : ℝ) : ℂ)) * ((B_nat : ℂ) ^ (-s))) +
        (toC dt3r dt3i - ((2 / 3 : ℂ) * (1 - s * (Real.log (B_nat : ℝ) : ℂ))) * ((B_nat : ℂ) ^ (-s - 1))) +
        (toC dt4r dt4i - (-((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2)))) *
          ((B_nat : ℂ) ^ (-s - 3)))) := by
      dsimp [e, evalEm4Bdry, d1_exact]
      simp only [toC_add]; ring
    rw [hsum]
    refine le_trans (norm_add4_le' _ _ _ _) ?_
    linarith [hdt1_err, hdt2_err, hdt3_err, hdt4_err]

-- `toG0` soundness: propagates L_0 and L_0' error to g_0 and g_0'!

lemma dirDot_eq (d : ℕ) (hd : d < 8) (r i : ℤ) :
    toR (dirDot d r i) = (starRingEnd ℂ (dirVec ⟨d, hd⟩) * toC r i).re := by
  interval_cases d <;> simp [dirDot, dirVec, toC, toR, add_div, sub_div, neg_div]

lemma dirDot_I_eq (d : ℕ) (hd : d < 8) (r i : ℤ) :
    toR (dirDot d (-i) r) = (starRingEnd ℂ (dirVec ⟨d, hd⟩) * (I * toC r i)).re := by
  have h1 : I * toC r i = toC (-i) r := by
    apply Complex.ext <;> simp [toC, toR, neg_div]
  rw [h1]; exact dirDot_eq d hd (-i) r

lemma dirNormUb_sound (d : ℕ) (hd : d < 8) :
    ‖dirVec ⟨d, hd⟩‖ ≤ (dirNormUb d : ℝ) / 1000 := by
  have hsq2 : ∀ z : ℂ, ‖z‖ ^ 2 = 2 → ‖z‖ ≤ 1415 / 1000 := fun z hz => by
    nlinarith [norm_nonneg z]
  interval_cases d <;> dsimp [dirVec, dirNormUb]
  · norm_num
  · exact hsq2 (1 + I) (by rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num)
  · norm_num
  · exact hsq2 (-1 + I) (by rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num)
  · norm_num
  · exact hsq2 (-1 - I) (by rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num)
  · norm_num
  · exact hsq2 (1 - I) (by rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num)

lemma dirNormUb_pos (d : ℕ) : (0 : ℤ) < dirNormUb d := by
  unfold dirNormUb; split_ifs <;> decide

private lemma norm_lb_of_sq_le {a b fn : ℤ} (hfn : 0 ≤ fn) (hsq : fn * fn ≤ a * a + b * b) :
    toR fn ≤ ‖toC a b‖ := by
  have hfnR : 0 ≤ toR fn := div_nonneg (by exact_mod_cast hfn) SR_pos.le
  have hsqR : (toR fn) ^ 2 ≤ ‖toC a b‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im, toR, toR, toR]
    have h1 : ((fn * fn : ℤ) : ℝ) ≤ ((a * a + b * b : ℤ) : ℝ) := by exact_mod_cast hsq
    push_cast at h1
    have hSR2 : 0 < SR ^ 2 := sq_pos_of_pos SR_pos
    rw [div_pow, show (a : ℝ) / SR * ((a : ℝ) / SR) + (b : ℝ) / SR * ((b : ℝ) / SR) =
      ((a : ℝ) * (a : ℝ) + (b : ℝ) * (b : ℝ)) / SR ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) hSR2.le
  nlinarith [norm_nonneg (toC a b)]

private lemma norm_ub_of_le_sq {a b fdn : ℤ} (hfdn : 0 ≤ fdn) (hsq : a * a + b * b ≤ fdn * fdn) :
    ‖toC a b‖ ≤ toR fdn := by
  have hfdnR : 0 ≤ toR fdn := div_nonneg (by exact_mod_cast hfdn) SR_pos.le
  have hsqR : ‖toC a b‖ ^ 2 ≤ (toR fdn) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im, toR, toR, toR]
    have h1 : ((a * a + b * b : ℤ) : ℝ) ≤ ((fdn * fdn : ℤ) : ℝ) := by exact_mod_cast hsq
    push_cast at h1
    have hSR2 : 0 < SR ^ 2 := sq_pos_of_pos SR_pos
    rw [div_pow, show (a : ℝ) / SR * ((a : ℝ) / SR) + (b : ℝ) / SR * ((b : ℝ) / SR) =
      ((a : ℝ) * (a : ℝ) + (b : ℝ) * (b : ℝ)) / SR ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) hSR2.le
  nlinarith [norm_nonneg (toC a b)]

lemma checkVertFunc_sound {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {σ tm : ℝ} {d : ℕ} (hd : d < 8) {fr fi fdr fdi e0 e1 M2 h_den : ℤ}
    (hh_pos : 0 < h_den) (hM2_nn : 0 ≤ M2)
    (hmem : ∀ τ ∈ Set.Icc (tm - 1 / (h_den : ℝ)) (tm + 1 / (h_den : ℝ)), (σ : ℂ) + (τ : ℂ) * I ∈ U)
    (hbd2 : ∀ τ ∈ Set.Icc (tm - 1 / (h_den : ℝ)) (tm + 1 / (h_den : ℝ)),
      ‖deriv (deriv f) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ (M2 : ℝ))
    (hf0 : ‖toC fr fi - f ((σ : ℂ) + (tm : ℂ) * I)‖ ≤ toR e0)
    (hf1 : ‖toC fdr fdi - deriv f ((σ : ℂ) + (tm : ℂ) * I)‖ ≤ toR e1)
    (hok : (checkVertFunc d fr fi fdr fdi e0 e1 M2 h_den).1 = true) :
    (∀ τ ∈ Set.Icc (tm - 1 / (h_den : ℝ)) (tm + 1 / (h_den : ℝ)),
      sectorPos ⟨d, hd⟩ (f ((σ : ℂ) + (τ : ℂ) * I))) ∧
    ∫ τ in (tm - 1 / (h_den : ℝ))..(tm + 1 / (h_den : ℝ)),
      ‖deriv f ((σ : ℂ) + (τ : ℂ) * I) / f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      (2 / (h_den : ℝ)) * toR (checkVertFunc d fr fi fdr fdi e0 e1 M2 h_den).2 := by
  set h : ℝ := 1 / (h_den : ℝ)
  have hhR_pos : (0 : ℝ) < (h_den : ℝ) := by exact_mod_cast hh_pos
  have hh0 : 0 ≤ h := by positivity
  have hM2R : (0 : ℝ) ≤ (M2 : ℝ) := by exact_mod_cast hM2_nn
  unfold checkVertFunc at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hm_pos, hfn_nn⟩, hfn_sq⟩, hfdn_nn⟩, hfdn_sq⟩, hlb_pos⟩
  set err_unit := e0 + e1 / h_den + (M2 * S) / (2 * h_den * h_den) + 3
  set un := dirNormUb d
  set val := dirDot d fr fi
  set lin := Int.natAbs (dirDot d (-fdi) fdr)
  set m := val - (lin : ℤ) / h_den - (un * err_unit) / 1000 - 2
  set fn := normLb1 fr fi
  set fdn := normUb1 fdr fdi
  set lb_direct := fn - e0 - (fdn + e1) / h_den - (M2 * S) / (2 * h_den * h_den) - 3
  set lb_dir := (m * 1000) / un
  set lb := if lb_direct ≤ lb_dir then lb_dir else lb_direct
  set ub_fd := fdn + e1 + (M2 * S) / (2 * h_den) + 2
  have hun_pos : (0 : ℤ) < un := dirNormUb_pos d
  have hunR_pos : (0 : ℝ) < (un : ℝ) := by exact_mod_cast hun_pos
  have hfn_le : toR fn ≤ ‖toC fr fi‖ := norm_lb_of_sq_le hfn_nn hfn_sq
  have hfdn_ge : ‖toC fdr fdi‖ ≤ toR fdn := norm_ub_of_le_sq hfdn_nn hfdn_sq
  have h2hh_pos : (0 : ℤ) < 2 * h_den * h_den := by nlinarith
  have hSR : (0 : ℝ) < SR := SR_pos
  -- Error bound on f(σ+iτ) - (toC fr fi + (τ-tm)*I*toC fdr fdi)
  have herr_unit_ge : toR e0 + toR e1 * h + (M2 : ℝ) * h ^ 2 / 2 ≤ toR err_unit := by
    have h1 := (ediv_bounds e1 h_den hh_pos).2
    have h2 := (ediv_bounds (M2 * S) (2 * h_den * h_den) h2hh_pos).2
    have hS : (S : ℝ) = SR := rfl
    dsimp [err_unit, toR, h]
    push_cast at h1 h2 ⊢; rw [hS] at h2
    rw [le_div_iff₀ hSR]
    have he1_eq : (e1 : ℝ) / SR * (1 / (h_den : ℝ)) * SR = (e1 : ℝ) / (h_den : ℝ) := by field_simp [hSR.ne', hhR_pos.ne']
    have hM2_eq : (M2 : ℝ) * (1 / (h_den : ℝ)) ^ 2 / 2 * SR = (M2 : ℝ) * SR / (2 * (h_den : ℝ) * (h_den : ℝ)) := by
      field_simp [hSR.ne', hhR_pos.ne']
    have he0_eq : (e0 : ℝ) / SR * SR = (e0 : ℝ) := by field_simp [hSR.ne']
    linarith
  have htay := (taylor1_bounds hU hf hh0 hM2R hmem hbd2).2
  have hrem : ∀ τ ∈ Set.Icc (tm - h) (tm + h),
      ‖f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi)‖ ≤ toR err_unit := by
    intro τ hτ
    have hτ_abs : |τ - tm| ≤ h := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have hτ_sq : (τ - tm) ^ 2 ≤ h ^ 2 := by rw [← sq_abs (τ - tm)]; nlinarith [abs_nonneg (τ - tm)]
    have h1 := htay τ hτ
    rw [Complex.norm_I, one_pow, one_mul] at h1
    have hsplit : f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi) =
        (f ((σ : ℂ) + (τ : ℂ) * I) - f ((σ : ℂ) + (tm : ℂ) * I) - ((τ - tm : ℝ) : ℂ) * I * deriv f ((σ : ℂ) + (tm : ℂ) * I)) -
        (toC fr fi - f ((σ : ℂ) + (tm : ℂ) * I)) -
        ((τ - tm : ℝ) : ℂ) * I * (toC fdr fdi - deriv f ((σ : ℂ) + (tm : ℂ) * I)) := by ring
    rw [hsplit]
    refine le_trans (norm_sub3_le' _ _ _) ?_
    have hlin : ‖((τ - tm : ℝ) : ℂ) * I * (toC fdr fdi - deriv f ((σ : ℂ) + (tm : ℂ) * I))‖ ≤ toR e1 * h := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have he1_nn : 0 ≤ toR e1 := le_trans (norm_nonneg _) hf1
      calc |τ - tm| * ‖toC fdr fdi - deriv f ((σ : ℂ) + (tm : ℂ) * I)‖
          ≤ h * toR e1 := mul_le_mul hτ_abs hf1 (norm_nonneg _) hh0
        _ = toR e1 * h := mul_comm _ _
    have hM : (M2 : ℝ) * (τ - tm) ^ 2 / 2 ≤ (M2 : ℝ) * h ^ 2 / 2 := by gcongr
    linarith
  have hsec_m : ∀ τ ∈ Set.Icc (tm - h) (tm + h),
      toR m ≤ (starRingEnd ℂ (dirVec ⟨d, hd⟩) * f ((σ : ℂ) + (τ : ℂ) * I)).re := by
    intro τ hτ
    have hτ_abs : |τ - tm| ≤ h := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have hdecomp : starRingEnd ℂ (dirVec ⟨d, hd⟩) * f ((σ : ℂ) + (τ : ℂ) * I) =
        starRingEnd ℂ (dirVec ⟨d, hd⟩) * toC fr fi +
        ((τ - tm : ℝ) : ℂ) * (starRingEnd ℂ (dirVec ⟨d, hd⟩) * (I * toC fdr fdi)) +
        starRingEnd ℂ (dirVec ⟨d, hd⟩) * (f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi)) := by ring
    rw [hdecomp, Complex.add_re, Complex.add_re, ← dirDot_eq d hd fr fi]
    have hre_lin : (((τ - tm : ℝ) : ℂ) * (starRingEnd ℂ (dirVec ⟨d, hd⟩) * (I * toC fdr fdi))).re =
        (τ - tm) * toR (dirDot d (-fdi) fdr) := by
      rw [Complex.re_ofReal_mul, ← dirDot_I_eq d hd fdr fdi]
    rw [hre_lin]
    have hlin_bd : |(τ - tm) * toR (dirDot d (-fdi) fdr)| ≤ toR ((lin : ℤ) / h_den) + 1 / SR := by
      rw [abs_mul]
      have hlin_abs : |toR (dirDot d (-fdi) fdr)| = ((lin : ℤ) : ℝ) / SR := by
        dsimp [lin, toR]; rw [abs_div, abs_of_pos SR_pos]; congr 1
        exact_mod_cast (Int.abs_eq_natAbs (dirDot d (-fdi) fdr))
      rw [hlin_abs]
      have h1 : |τ - tm| * (((lin : ℤ) : ℝ) / SR) ≤ h * (((lin : ℤ) : ℝ) / SR) :=
        mul_le_mul_of_nonneg_right hτ_abs (by positivity)
      have h2 := (ediv_bounds (lin : ℤ) h_den hh_pos).2
      have hSR := SR_pos
      have h3 : h * (((lin : ℤ) : ℝ) / SR) ≤ toR ((lin : ℤ) / h_den) + 1 / SR := by
        dsimp [toR, h]
        have heq : (1 / (h_den : ℝ)) * (((lin : ℤ) : ℝ) / SR) = (((lin : ℤ) : ℝ) / (h_den : ℝ)) / SR := by ring
        rw [heq, ← add_div, div_le_div_iff_of_pos_right hSR]; linarith
      linarith
    have herr_bd : |(starRingEnd ℂ (dirVec ⟨d, hd⟩) *
        (f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi))).re| ≤
        toR ((un * err_unit) / 1000) + 1 / SR := by
      have h1 := Complex.abs_re_le_norm (starRingEnd ℂ (dirVec ⟨d, hd⟩) *
        (f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi)))
      rw [norm_mul, RCLike.norm_conj] at h1
      have h2 : ‖dirVec ⟨d, hd⟩‖ * ‖f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi)‖ ≤
          ((un : ℝ) / 1000) * toR err_unit :=
        mul_le_mul (dirNormUb_sound d hd) (hrem τ hτ) (norm_nonneg _) (by positivity)
      have h3 := (ediv_bounds (un * err_unit) 1000 (by decide)).2
      have h4 : ((un : ℝ) / 1000) * toR err_unit ≤ toR ((un * err_unit) / 1000) + 1 / SR := by
        dsimp [toR]; push_cast at h3 ⊢
        have heq : (un : ℝ) / 1000 * ((err_unit : ℝ) / SR) = ((un : ℝ) * (err_unit : ℝ) / 1000) / SR := by ring
        rw [heq, ← add_div, div_le_div_iff_of_pos_right hSR]; linarith
      linarith
    have hre1 := (abs_le.mp hlin_bd).1
    have hre2 := (abs_le.mp herr_bd).1
    have hm_eq : toR m = toR (dirDot d fr fi) - toR ((lin : ℤ) / h_den) - toR ((un * err_unit) / 1000) - 2 / SR := by
      dsimp [m, val, toR]; push_cast; ring
    linarith [show (2 : ℝ) / SR = 2 * (1 / SR) by ring]
  have hsec : ∀ τ ∈ Set.Icc (tm - h) (tm + h), sectorPos ⟨d, hd⟩ (f ((σ : ℂ) + (τ : ℂ) * I)) := by
    intro τ hτ
    unfold sectorPos
    have hmR : (0 : ℝ) < toR m := div_pos (by exact_mod_cast hm_pos) SR_pos
    linarith [hsec_m τ hτ]
  refine ⟨hsec, ?_⟩
  -- Lower bound ‖f(σ+iτ)‖ ≥ toR lb
  have hflb : ∀ τ ∈ Set.Icc (tm - h) (tm + h), toR lb ≤ ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ := by
    intro τ hτ
    have h1_dir : toR lb_dir ≤ ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ := by
      have h1 := hsec_m τ hτ
      have h2 : (starRingEnd ℂ (dirVec ⟨d, hd⟩) * f ((σ : ℂ) + (τ : ℂ) * I)).re ≤
          ‖dirVec ⟨d, hd⟩‖ * ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ := by
        have := Complex.re_le_norm (starRingEnd ℂ (dirVec ⟨d, hd⟩) * f ((σ : ℂ) + (τ : ℂ) * I))
        rwa [norm_mul, RCLike.norm_conj] at this
      have h3 : ‖dirVec ⟨d, hd⟩‖ * ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ ((un : ℝ) / 1000) * ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ :=
        mul_le_mul_of_nonneg_right (dirNormUb_sound d hd) (norm_nonneg _)
      have h4 := (ediv_bounds (m * 1000) un hun_pos).1
      have h5 : toR lb_dir ≤ toR m / ((un : ℝ) / 1000) := by
        dsimp [lb_dir, toR]; push_cast at h4 ⊢
        rw [le_div_iff₀ (by positivity)]
        have : ((m * 1000 / un : ℤ) : ℝ) / SR * ((un : ℝ) / 1000) =
            ((m * 1000 / un : ℤ) : ℝ) * (un : ℝ) / (1000 * SR) := by ring
        rw [this, div_le_div_iff₀ (by positivity) SR_pos]
        have : ((m * 1000 / un : ℤ) : ℝ) * (un : ℝ) ≤ (m : ℝ) * 1000 := (le_div_iff₀ hunR_pos).mp h4
        nlinarith [SR_pos]
      have h6 : toR m / ((un : ℝ) / 1000) ≤ ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have h2_direct : toR lb_direct ≤ ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ := by
      have hτ_abs : |τ - tm| ≤ h := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
      have h1 := hrem τ hτ
      have h2 := norm_sub_norm_le (toC fr fi) (f ((σ : ℂ) + (τ : ℂ) * I))
      have h3 : ‖toC fr fi - f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
          ‖((τ - tm : ℝ) : ℂ) * I * toC fdr fdi‖ + toR err_unit := by
        have hsplit : toC fr fi - f ((σ : ℂ) + (τ : ℂ) * I) =
            -((τ - tm : ℝ) : ℂ) * I * toC fdr fdi -
            (f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi)) := by ring
        rw [hsplit]
        have ht := norm_sub_le (-((τ - tm : ℝ) : ℂ) * I * toC fdr fdi)
          (f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi))
        have hneg : ‖-((τ - tm : ℝ) : ℂ) * I * toC fdr fdi‖ = ‖((τ - tm : ℝ) : ℂ) * I * toC fdr fdi‖ := by
          rw [show -((τ - tm : ℝ) : ℂ) * I * toC fdr fdi = -(((τ - tm : ℝ) : ℂ) * I * toC fdr fdi) by ring, norm_neg]
        linarith
      have h4 : ‖((τ - tm : ℝ) : ℂ) * I * toC fdr fdi‖ ≤ toR fdn * h := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        calc |τ - tm| * ‖toC fdr fdi‖ ≤ h * toR fdn := mul_le_mul hτ_abs hfdn_ge (norm_nonneg _) hh0
          _ = toR fdn * h := mul_comm _ _
      have hdiv_fd : toR fdn * h + toR e1 * h ≤ toR ((fdn + e1) / h_den) + 1 / SR := by
        have hd1 := (ediv_bounds (fdn + e1) h_den hh_pos).2
        dsimp [toR, h]; push_cast at hd1 ⊢
        have heq : (fdn : ℝ) / SR * (1 / (h_den : ℝ)) + (e1 : ℝ) / SR * (1 / (h_den : ℝ)) =
            (((fdn : ℝ) + (e1 : ℝ)) / (h_den : ℝ)) / SR := by ring
        rw [heq, ← add_div, div_le_div_iff_of_pos_right hSR]; linarith
      have hdiv_M2 : (M2 : ℝ) * h ^ 2 / 2 ≤ toR ((M2 * S) / (2 * h_den * h_den)) + 1 / SR := by
        have hd2 := (ediv_bounds (M2 * S) (2 * h_den * h_den) h2hh_pos).2
        have hS : (S : ℝ) = SR := rfl
        dsimp [toR, h]; push_cast at hd2 ⊢; rw [hS] at hd2
        rw [← add_div, le_div_iff₀ hSR]
        have : (M2 : ℝ) * (1 / (h_den : ℝ)) ^ 2 / 2 * SR = (M2 : ℝ) * SR / (2 * (h_den : ℝ) * (h_den : ℝ)) := by
          field_simp [hSR.ne', hhR_pos.ne']
        linarith
      have hlb_eq : toR lb_direct = toR fn - toR e0 - toR ((fdn + e1) / h_den) -
          toR ((M2 * S) / (2 * h_den * h_den)) - 3 / SR := by
        dsimp [lb_direct, toR]; push_cast; ring
      -- Note: use the direct Taylor bound f(σ+iτ) = toC fr fi + (τ-tm)I*toC fdr fdi + rem with rem ≤ e0 + e1*h + M2*h^2/2!
      have hrem_tight : ‖f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi)‖ ≤
          toR e0 + toR e1 * h + (M2 : ℝ) * h ^ 2 / 2 := by
        have hτ_sq : (τ - tm) ^ 2 ≤ h ^ 2 := by rw [← sq_abs (τ - tm)]; nlinarith [abs_nonneg (τ - tm)]
        have ht1 := htay τ hτ; rw [Complex.norm_I, one_pow, one_mul] at ht1
        have hsplit : f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi) =
            (f ((σ : ℂ) + (τ : ℂ) * I) - f ((σ : ℂ) + (tm : ℂ) * I) - ((τ - tm : ℝ) : ℂ) * I * deriv f ((σ : ℂ) + (tm : ℂ) * I)) -
            (toC fr fi - f ((σ : ℂ) + (tm : ℂ) * I)) -
            ((τ - tm : ℝ) : ℂ) * I * (toC fdr fdi - deriv f ((σ : ℂ) + (tm : ℂ) * I)) := by ring
        rw [hsplit]
        refine le_trans (norm_sub3_le' _ _ _) ?_
        have hlin : ‖((τ - tm : ℝ) : ℂ) * I * (toC fdr fdi - deriv f ((σ : ℂ) + (tm : ℂ) * I))‖ ≤ toR e1 * h := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
          calc |τ - tm| * ‖toC fdr fdi - deriv f ((σ : ℂ) + (tm : ℂ) * I)‖
              ≤ h * toR e1 := mul_le_mul hτ_abs hf1 (norm_nonneg _) hh0
            _ = toR e1 * h := mul_comm _ _
        have hM : (M2 : ℝ) * (τ - tm) ^ 2 / 2 ≤ (M2 : ℝ) * h ^ 2 / 2 := by gcongr
        linarith
      have h3' : ‖toC fr fi - f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
          toR fdn * h + toR e0 + toR e1 * h + (M2 : ℝ) * h ^ 2 / 2 := by
        have hsplit : toC fr fi - f ((σ : ℂ) + (τ : ℂ) * I) =
            -((τ - tm : ℝ) : ℂ) * I * toC fdr fdi -
            (f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi)) := by ring
        rw [hsplit]
        have ht := norm_sub_le (-((τ - tm : ℝ) : ℂ) * I * toC fdr fdi)
          (f ((σ : ℂ) + (τ : ℂ) * I) - (toC fr fi + ((τ - tm : ℝ) : ℂ) * I * toC fdr fdi))
        have hneg : ‖-((τ - tm : ℝ) : ℂ) * I * toC fdr fdi‖ = ‖((τ - tm : ℝ) : ℂ) * I * toC fdr fdi‖ := by
          rw [show -((τ - tm : ℝ) : ℂ) * I * toC fdr fdi = -(((τ - tm : ℝ) : ℂ) * I * toC fdr fdi) by ring, norm_neg]
        linarith
      linarith [hfn_le, h2, h3', hdiv_fd, hdiv_M2, hlb_eq, show (0 : ℝ) ≤ 1 / SR by positivity, show (3 : ℝ) / SR = 3 * (1 / SR) by ring]
    dsimp [lb]; split_ifs
    · exact h1_dir
    · exact h2_direct
  have hlbR_pos : 0 < toR lb := div_pos (by exact_mod_cast hlb_pos) SR_pos
  have hint := taylor1_logderiv_integral_le hU hf hh0 hM2R hlbR_pos hmem hbd2 hflb
  rw [Complex.norm_I, mul_one] at hint
  have hub_ge : ‖deriv f ((σ : ℂ) + (tm : ℂ) * I)‖ + h / 2 * (M2 : ℝ) ≤ toR ub_fd := by
    have hfd_le : ‖deriv f ((σ : ℂ) + (tm : ℂ) * I)‖ ≤ toR fdn + toR e1 := by
      have := norm_sub_norm_le (deriv f ((σ : ℂ) + (tm : ℂ) * I)) (toC fdr fdi)
      rw [norm_sub_rev] at this; linarith
    have hdM : h / 2 * (M2 : ℝ) ≤ toR ((M2 * S) / (2 * h_den)) + 1 / SR := by
      have hd := (ediv_bounds (M2 * S) (2 * h_den) (by omega)).2
      have hS : (S : ℝ) = SR := rfl
      dsimp [toR, h]; push_cast at hd ⊢; rw [hS] at hd
      rw [← add_div, le_div_iff₀ hSR]
      have : 1 / (h_den : ℝ) / 2 * (M2 : ℝ) * SR = (M2 : ℝ) * SR / (2 * (h_den : ℝ)) := by
        field_simp [hSR.ne', hhR_pos.ne']
      linarith
    have hub_eq : toR ub_fd = toR fdn + toR e1 + toR ((M2 * S) / (2 * h_den)) + 2 / SR := by
      dsimp [ub_fd, toR]; push_cast; ring
    linarith [show (0 : ℝ) ≤ 1 / SR by positivity, show (2 : ℝ) / SR = 2 * (1 / SR) by ring]
  have hrat_ge : toR ub_fd / toR lb ≤ toR ((ub_fd * S) / lb + 1) := by
    have hd := (ediv_bounds (ub_fd * S) lb hlb_pos).2
    have hS : (S : ℝ) = SR := rfl
    dsimp [toR]; push_cast at hd ⊢; rw [hS] at hd
    rw [div_div_div_cancel_right₀ hSR.ne', le_div_iff₀ hSR]
    have : (ub_fd : ℝ) / (lb : ℝ) * SR = (ub_fd : ℝ) * SR / (lb : ℝ) := by ring
    linarith
  have h2h : 2 * h = 2 / (h_den : ℝ) := by dsimp [h]; ring
  calc ∫ τ in (tm - h)..(tm + h), ‖deriv f ((σ : ℂ) + (τ : ℂ) * I) / f ((σ : ℂ) + (τ : ℂ) * I)‖
      ≤ (2 * h) * (‖deriv f ((σ : ℂ) + (tm : ℂ) * I)‖ + h / 2 * (M2 : ℝ)) / toR lb := hint
    _ = (2 / (h_den : ℝ)) * ((‖deriv f ((σ : ℂ) + (tm : ℂ) * I)‖ + h / 2 * (M2 : ℝ)) / toR lb) := by rw [h2h]; ring
    _ ≤ (2 / (h_den : ℝ)) * (toR ub_fd / toR lb) := by gcongr
    _ ≤ (2 / (h_den : ℝ)) * toR ((ub_fd * S) / lb + 1) := by gcongr
    _ = (2 / (h_den : ℝ)) * toR (checkVertFunc d fr fi fdr fdi e0 e1 M2 h_den).2 := rfl

lemma checkTopFunc_sound {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {isG0 : Bool} {σm : ℝ} {d : ℕ} (hd : d < 8) {fr fi fdr fdi : ℤ}
    (hmem : ∀ σ ∈ Set.Icc (σm - 1 / 40) (σm + 1 / 40), (σ : ℂ) + (40 : ℂ) * I ∈ U)
    (hbd2 : ∀ σ ∈ Set.Icc (σm - 1 / 40) (σm + 1 / 40),
      ‖deriv (deriv f) ((σ : ℂ) + (40 : ℂ) * I)‖ ≤ if isG0 then 66 else 60)
    (hf0 : ‖toC fr fi - f ((σm : ℂ) + (40 : ℂ) * I)‖ ≤ toR 41500000000)
    (hf1 : ‖toC fdr fdi - deriv f ((σm : ℂ) + (40 : ℂ) * I)‖ ≤
      toR (if isG0 then 259500000000 else 218000000000))
    (hok : checkTopFunc isG0 d fr fi fdr fdi = true) :
    ∀ σ ∈ Set.Icc (σm - 1 / 40) (σm + 1 / 40),
      sectorPos ⟨d, hd⟩ (f ((σ : ℂ) + (40 : ℂ) * I)) ∧
      ‖deriv f ((σ : ℂ) + (40 : ℂ) * I) / f ((σ : ℂ) + (40 : ℂ) * I)‖ ≤
        if isG0 then 9998 / 1000 else 10 := by
  unfold checkTopFunc at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hm_pos, hfn_nn⟩, hfn_sq⟩, hfdn_nn⟩, hfdn_sq⟩, hlb_pos⟩, hbound_ok⟩
  set E0 : ℤ := 41500000000
  set E1 : ℤ := if isG0 then 259500000000 else 218000000000
  set M2 : ℤ := if isG0 then 66 else 60
  set h_den : ℤ := 40
  set h : ℝ := 1 / 40
  set err_unit := E0 + E1 / h_den + (M2 * S) / (2 * h_den * h_den) + 3
  set un := dirNormUb d
  set val := dirDot d fr fi
  set lin := Int.natAbs (dirDot d fdr fdi)
  set m := val - (lin : ℤ) / h_den - (un * err_unit) / 1000 - 2
  set fn := normLb1 fr fi
  set fdn := normUb1 fdr fdi
  set lb := fn - E0 - (fdn + E1) / h_den - (M2 * S) / (2 * h_den * h_den) - 3
  set ub_fd := fdn + E1 + (M2 * S) / h_den + 2
  have hM2_cast : (M2 : ℝ) = if isG0 then 66 else 60 := by cases isG0 <;> simp [M2]
  have hM2_nn : (0 : ℝ) ≤ (M2 : ℝ) := by rw [hM2_cast]; split_ifs <;> norm_num
  have hfn_le : toR fn ≤ ‖toC fr fi‖ := norm_lb_of_sq_le hfn_nn hfn_sq
  have hfdn_ge : ‖toC fdr fdi‖ ≤ toR fdn := norm_ub_of_le_sq hfdn_nn hfdn_sq
  have hrew : ∀ σ : ℝ, ((40 : ℂ) * I) + (σ : ℂ) * 1 = (σ : ℂ) + (40 : ℂ) * I := fun σ => by ring
  have hmem' : ∀ σ ∈ Set.Icc (σm - h) (σm + h), ((40 : ℂ) * I) + (σ : ℂ) * 1 ∈ U := fun σ hσ => by
    rw [hrew]; exact hmem σ hσ
  have hbd2' : ∀ σ ∈ Set.Icc (σm - h) (σm + h), ‖deriv (deriv f) (((40 : ℂ) * I) + (σ : ℂ) * 1)‖ ≤ (M2 : ℝ) := fun σ hσ => by
    rw [hrew, hM2_cast]; exact hbd2 σ hσ
  have ⟨htay1, htay2⟩ := taylor1_bounds hU hf (by norm_num : (0 : ℝ) ≤ h) hM2_nn hmem' hbd2'
  have hSR := SR_pos
  have hS : (S : ℝ) = SR := rfl
  have hdiv_M2 : (M2 : ℝ) * h ^ 2 / 2 ≤ toR ((M2 * S) / (2 * h_den * h_den)) + 1 / SR := by
    have hd2 := (ediv_bounds (M2 * S) (2 * h_den * h_den) (by decide)).2
    dsimp [toR, h, h_den]; push_cast at hd2 ⊢; rw [hS] at hd2
    rw [← add_div, le_div_iff₀ hSR]
    have : (M2 : ℝ) * (1 / 40) ^ 2 / 2 * SR = (M2 : ℝ) * SR / (2 * 40 * 40) := by ring
    linarith
  have herr_unit_ge : toR E0 + toR E1 * h + (M2 : ℝ) * h ^ 2 / 2 ≤ toR err_unit := by
    have hd1 := (ediv_bounds E1 h_den (by decide)).2
    have h1 : toR E1 * h ≤ toR (E1 / h_den) + 1 / SR := by
      dsimp [toR, h, h_den]
      have heq : (E1 : ℝ) / SR * (1 / 40) = ((E1 : ℝ) / 40) / SR := by ring
      rw [heq, ← add_div, div_le_div_iff_of_pos_right hSR]; linarith
    have heu : toR err_unit = toR E0 + toR (E1 / h_den) + toR ((M2 * S) / (2 * h_den * h_den)) + 3 / SR := by
      dsimp [err_unit, toR]; push_cast; ring
    linarith [hdiv_M2, show (0 : ℝ) ≤ 1 / SR by positivity, show (3 : ℝ) / SR = 3 * (1 / SR) by ring]
  intro σ hσ
  have hσ_abs : |σ - σm| ≤ h := by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
  have hσ_sq : (σ - σm) ^ 2 ≤ h ^ 2 := by rw [← sq_abs (σ - σm)]; nlinarith [abs_nonneg (σ - σm)]
  have hrem_tight : ‖f ((σ : ℂ) + (40 : ℂ) * I) - (toC fr fi + ((σ - σm : ℝ) : ℂ) * toC fdr fdi)‖ ≤
      toR E0 + toR E1 * h + (M2 : ℝ) * h ^ 2 / 2 := by
    have h2 := htay2 σ hσ
    rw [hrew, hrew, norm_one, one_pow, one_mul, mul_one] at h2
    have hsplit : f ((σ : ℂ) + (40 : ℂ) * I) - (toC fr fi + ((σ - σm : ℝ) : ℂ) * toC fdr fdi) =
        (f ((σ : ℂ) + (40 : ℂ) * I) - f ((σm : ℂ) + (40 : ℂ) * I) - ((σ - σm : ℝ) : ℂ) * deriv f ((σm : ℂ) + (40 : ℂ) * I)) -
        (toC fr fi - f ((σm : ℂ) + (40 : ℂ) * I)) -
        ((σ - σm : ℝ) : ℂ) * (toC fdr fdi - deriv f ((σm : ℂ) + (40 : ℂ) * I)) := by ring
    rw [hsplit]
    refine le_trans (norm_sub3_le' _ _ _) ?_
    have hlin : ‖((σ - σm : ℝ) : ℂ) * (toC fdr fdi - deriv f ((σm : ℂ) + (40 : ℂ) * I))‖ ≤ toR E1 * h := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |σ - σm| * ‖toC fdr fdi - deriv f ((σm : ℂ) + (40 : ℂ) * I)‖
          ≤ h * toR E1 := mul_le_mul hσ_abs hf1 (norm_nonneg _) (by dsimp [h]; norm_num)
        _ = toR E1 * h := mul_comm _ _
    have hM : (M2 : ℝ) * (σ - σm) ^ 2 / 2 ≤ (M2 : ℝ) * h ^ 2 / 2 := by gcongr
    have hcomb := add_le_add (add_le_add (le_trans h2 hM) hf0) hlin
    calc _ ≤ (M2 : ℝ) * h ^ 2 / 2 + toR E0 + toR E1 * h := hcomb
      _ = toR E0 + toR E1 * h + (M2 : ℝ) * h ^ 2 / 2 := by ring
  constructor
  · unfold sectorPos
    have hdecomp : starRingEnd ℂ (dirVec ⟨d, hd⟩) * f ((σ : ℂ) + (40 : ℂ) * I) =
        starRingEnd ℂ (dirVec ⟨d, hd⟩) * toC fr fi +
        ((σ - σm : ℝ) : ℂ) * (starRingEnd ℂ (dirVec ⟨d, hd⟩) * toC fdr fdi) +
        starRingEnd ℂ (dirVec ⟨d, hd⟩) * (f ((σ : ℂ) + (40 : ℂ) * I) - (toC fr fi + ((σ - σm : ℝ) : ℂ) * toC fdr fdi)) := by ring
    rw [hdecomp, Complex.add_re, Complex.add_re, ← dirDot_eq d hd fr fi,
      Complex.re_ofReal_mul, ← dirDot_eq d hd fdr fdi]
    have hlin_bd : |(σ - σm) * toR (dirDot d fdr fdi)| ≤ toR ((lin : ℤ) / h_den) + 1 / SR := by
      rw [abs_mul]
      have hlin_abs : |toR (dirDot d fdr fdi)| = ((lin : ℤ) : ℝ) / SR := by
        dsimp [lin, toR]; rw [abs_div, abs_of_pos hSR]; congr 1
        exact_mod_cast (Int.abs_eq_natAbs (dirDot d fdr fdi))
      rw [hlin_abs]
      have h1 : |σ - σm| * (((lin : ℤ) : ℝ) / SR) ≤ h * (((lin : ℤ) : ℝ) / SR) :=
        mul_le_mul_of_nonneg_right hσ_abs (by positivity)
      have h2 := (ediv_bounds (lin : ℤ) h_den (by decide)).2
      have h3 : h * (((lin : ℤ) : ℝ) / SR) ≤ toR ((lin : ℤ) / h_den) + 1 / SR := by
        dsimp [toR, h, h_den]; push_cast at h2 ⊢
        have heq : (1 / 40 : ℝ) * ((lin : ℝ) / SR) = ((lin : ℝ) / 40) / SR := by ring
        rw [heq, ← add_div, div_le_div_iff_of_pos_right hSR]; linarith
      linarith
    have herr_bd : |(starRingEnd ℂ (dirVec ⟨d, hd⟩) *
        (f ((σ : ℂ) + (40 : ℂ) * I) - (toC fr fi + ((σ - σm : ℝ) : ℂ) * toC fdr fdi))).re| ≤
        toR ((un * err_unit) / 1000) + 1 / SR := by
      have h1 := Complex.abs_re_le_norm (starRingEnd ℂ (dirVec ⟨d, hd⟩) *
        (f ((σ : ℂ) + (40 : ℂ) * I) - (toC fr fi + ((σ - σm : ℝ) : ℂ) * toC fdr fdi)))
      rw [norm_mul, RCLike.norm_conj] at h1
      have h2 : ‖dirVec ⟨d, hd⟩‖ * ‖f ((σ : ℂ) + (40 : ℂ) * I) - (toC fr fi + ((σ - σm : ℝ) : ℂ) * toC fdr fdi)‖ ≤
          ((un : ℝ) / 1000) * toR err_unit :=
        mul_le_mul (dirNormUb_sound d hd) (le_trans hrem_tight herr_unit_ge) (norm_nonneg _)
          (by have := dirNormUb_pos d; positivity)
      have h3 := (ediv_bounds (un * err_unit) 1000 (by decide)).2
      have h4 : ((un : ℝ) / 1000) * toR err_unit ≤ toR ((un * err_unit) / 1000) + 1 / SR := by
        dsimp [toR]; push_cast at h3 ⊢
        have heq : (un : ℝ) / 1000 * ((err_unit : ℝ) / SR) = ((un : ℝ) * (err_unit : ℝ) / 1000) / SR := by ring
        rw [heq, ← add_div, div_le_div_iff_of_pos_right hSR]; linarith
      linarith
    have hm_eq : toR m = toR (dirDot d fr fi) - toR ((lin : ℤ) / h_den) - toR ((un * err_unit) / 1000) - 2 / SR := by
      dsimp [m, val, toR]; push_cast; ring
    have hmR : (0 : ℝ) < toR m := div_pos (by exact_mod_cast hm_pos) hSR
    linarith [(abs_le.mp hlin_bd).1, (abs_le.mp herr_bd).1, show (2 : ℝ) / SR = 2 * (1 / SR) by ring]
  · -- Ratio bound ‖deriv f / f‖ ≤ ub_fd / lb ≤ 9998/1000 or 10
    have hflb : toR lb ≤ ‖f ((σ : ℂ) + (40 : ℂ) * I)‖ := by
      have h2 := norm_sub_norm_le (toC fr fi) (f ((σ : ℂ) + (40 : ℂ) * I))
      have h4 : ‖((σ - σm : ℝ) : ℂ) * toC fdr fdi‖ ≤ toR fdn * h := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |σ - σm| * ‖toC fdr fdi‖ ≤ h * toR fdn := mul_le_mul hσ_abs hfdn_ge (norm_nonneg _) (by dsimp [h]; norm_num)
          _ = toR fdn * h := mul_comm _ _
      have h3' : ‖toC fr fi - f ((σ : ℂ) + (40 : ℂ) * I)‖ ≤
          toR fdn * h + toR E0 + toR E1 * h + (M2 : ℝ) * h ^ 2 / 2 := by
        have hsplit : toC fr fi - f ((σ : ℂ) + (40 : ℂ) * I) =
            -((σ - σm : ℝ) : ℂ) * toC fdr fdi -
            (f ((σ : ℂ) + (40 : ℂ) * I) - (toC fr fi + ((σ - σm : ℝ) : ℂ) * toC fdr fdi)) := by ring
        rw [hsplit]
        have ht := norm_sub_le (-((σ - σm : ℝ) : ℂ) * toC fdr fdi)
          (f ((σ : ℂ) + (40 : ℂ) * I) - (toC fr fi + ((σ - σm : ℝ) : ℂ) * toC fdr fdi))
        have hneg : ‖-((σ - σm : ℝ) : ℂ) * toC fdr fdi‖ = ‖((σ - σm : ℝ) : ℂ) * toC fdr fdi‖ := by
          rw [show -((σ - σm : ℝ) : ℂ) * toC fdr fdi = -(((σ - σm : ℝ) : ℂ) * toC fdr fdi) by ring, norm_neg]
        rw [hneg] at ht
        have hadd := add_le_add h4 hrem_tight
        simpa only [add_assoc] using le_trans ht hadd
      have hdiv_fd : toR fdn * h + toR E1 * h ≤ toR ((fdn + E1) / h_den) + 1 / SR := by
        have hd1 := (ediv_bounds (fdn + E1) h_den (by decide)).2
        dsimp [toR, h, h_den]; push_cast at hd1 ⊢
        have heq : (fdn : ℝ) / SR * (1 / 40) + (E1 : ℝ) / SR * (1 / 40) = (((fdn : ℝ) + (E1 : ℝ)) / 40) / SR := by ring
        rw [heq, ← add_div, div_le_div_iff_of_pos_right hSR]; linarith
      have hlb_eq : toR lb = toR fn - toR E0 - toR ((fdn + E1) / h_den) - toR ((M2 * S) / (2 * h_den * h_den)) - 3 / SR := by
        dsimp [lb, toR]; push_cast; ring
      linarith [hfn_le, h2, h3', hdiv_fd, hdiv_M2, hlb_eq, show (0 : ℝ) ≤ 1 / SR by positivity, show (3 : ℝ) / SR = 3 * (1 / SR) by ring]
    have hfdub : ‖deriv f ((σ : ℂ) + (40 : ℂ) * I)‖ ≤ toR ub_fd := by
      have ht1 := htay1 σ hσ
      rw [hrew, hrew, norm_one, one_mul] at ht1
      have hdiff := norm_sub_norm_le (deriv f ((σ : ℂ) + (40 : ℂ) * I)) (deriv f ((σm : ℂ) + (40 : ℂ) * I))
      have hmid := norm_sub_norm_le (deriv f ((σm : ℂ) + (40 : ℂ) * I)) (toC fdr fdi)
      rw [norm_sub_rev] at hmid
      have hMh : (M2 : ℝ) * |σ - σm| ≤ toR ((M2 * S) / h_den) + 1 / SR := by
        have h1 : (M2 : ℝ) * |σ - σm| ≤ (M2 : ℝ) * (1 / 40) := mul_le_mul_of_nonneg_left hσ_abs hM2_nn
        have hd := (ediv_bounds (M2 * S) h_den (by decide)).2
        dsimp [toR, h, h_den]; push_cast at hd ⊢; rw [hS] at hd
        have h2 : (M2 : ℝ) * (1 / 40) ≤ (((M2 * S) / 40 : ℤ) : ℝ) / SR + 1 / SR := by
          rw [← add_div, le_div_iff₀ hSR]
          have : (M2 : ℝ) * (1 / 40) * SR = (M2 : ℝ) * SR / 40 := by ring
          linarith
        linarith
      have hub_eq : toR ub_fd = toR fdn + toR E1 + toR ((M2 * S) / h_den) + 2 / SR := by
        dsimp [ub_fd, toR]; push_cast; ring
      linarith [show (0 : ℝ) ≤ 1 / SR by positivity, show (2 : ℝ) / SR = 2 * (1 / SR) by ring]
    have hlbR_pos : 0 < toR lb := div_pos (by exact_mod_cast hlb_pos) hSR
    rw [norm_div]
    have h1 : ‖deriv f ((σ : ℂ) + (40 : ℂ) * I)‖ / ‖f ((σ : ℂ) + (40 : ℂ) * I)‖ ≤ toR ub_fd / toR lb :=
      div_le_div₀ (le_trans (norm_nonneg _) hfdub) hfdub hlbR_pos hflb
    refine le_trans h1 ?_
    cases isG0
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbound_ok ⊢
      have hR : ((ub_fd : ℤ) : ℝ) ≤ ((10 * lb : ℤ) : ℝ) := Int.cast_le.mpr hbound_ok
      push_cast at hR
      dsimp [toR]; rw [div_div_div_cancel_right₀ hSR.ne', div_le_iff₀ (by exact_mod_cast hlb_pos)]
      linarith
    · simp only [↓reduceIte, decide_eq_true_eq] at hbound_ok ⊢
      have hR : ((1000 * ub_fd : ℤ) : ℝ) ≤ ((9998 * lb : ℤ) : ℝ) := Int.cast_le.mpr hbound_ok
      push_cast at hR
      dsimp [toR]; rw [div_div_div_cancel_right₀ hSR.ne', div_le_iff₀ (by exact_mod_cast hlb_pos)]
      linarith

-- ### 5. Coarse Bounds, `stepVertClass`, `runVertBlockGo`, `checkVertChunk`, and `runTopGo` Soundness

private def nsList (M c : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => (8 * (M - 1 - k) + (2 * c + 1)) :: nsList M c k

private lemma nsList_length (M c k : ℕ) : (nsList M c k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [nsList, ih]

private lemma nsList_perm_range (M c : ℕ) :
    ∀ k ≤ M, (nsList M c k).Perm ((List.range k).map fun j => 8 * (M - k + j) + (2 * c + 1)) := by
  intro k
  induction k with
  | zero => intro _; simp [nsList]
  | succ k ih =>
    intro hk
    have hsub : (List.range (k + 1)).map (fun j => 8 * (M - (k + 1) + j) + (2 * c + 1)) =
        (8 * (M - 1 - k) + (2 * c + 1)) :: (List.range k).map (fun j => 8 * (M - k + j) + (2 * c + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · congr 2; omega
      · apply List.map_congr_left
        intro j _; dsimp [Function.comp_def]; congr 2; omega
    rw [hsub]
    exact List.Perm.cons _ (ih (by omega))

private lemma nsList_sum_eq (M c : ℕ) (f : ℕ → ℂ) {ns : List ℕ} (hperm : ns.Perm (nsList M c M)) :
    (ns.map f).sum = ∑ j ∈ Finset.range M, f (8 * j + (2 * c + 1)) := by
  have h1 : ns.Perm ((List.range M).map fun j => 8 * j + (2 * c + 1)) := by
    have hp := nsList_perm_range M c M le_rfl
    simp only [Nat.sub_self, zero_add] at hp
    exact hperm.trans hp
  rw [(h1.map f).sum_eq, List.map_map]
  have haux : ∀ n : ℕ, ((List.range n).map (fun j => f (8 * j + (2 * c + 1)))).sum =
      ∑ j ∈ Finset.range n, f (8 * j + (2 * c + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]
  exact haux M

private lemma rpow33_neg13_20_le : (33 : ℝ) ^ (-(13 : ℝ) / 20) ≤ 1 / 9 := by
  have hpow : ((33 : ℝ) ^ (-(13 : ℝ) / 20)) ^ (20 : ℕ) ≤ (1 / 9 : ℝ) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast ((33 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      show (-(13 : ℝ) / 20) * (20 : ℕ) = -((13 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, div_pow, one_pow, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow

private def VertClassInv (M c : ℕ) (τ dt ez ebd : ℝ) (xs : List TermCur) (bd : TermCur) : Prop :=
  (∃ ns : List ℕ, ns.Perm (nsList M c M) ∧ xs.length = ns.length ∧
    ∀ p ∈ xs.zip ns, 0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
      |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
      ‖toC p.1.bsr p.1.bsi - Complex.exp ((-(dt * Real.log (p.2 : ℝ) : ℝ) : ℂ) * I)‖ ≤ 235 / SR ∧
      ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-(((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)))‖ ≤ ez) ∧
  (0 ≤ bd.logn ∧ bd.logn ≤ 6 * S ∧
    |Real.log ((8 * M + (2 * c + 1) : ℕ) : ℝ) - toR bd.logn| ≤ 200 / SR ∧
    ‖toC bd.bsr bd.bsi - Complex.exp ((-(dt * Real.log ((8 * M + (2 * c + 1) : ℕ) : ℝ) : ℝ) : ℂ) * I)‖ ≤ 235 / SR ∧
    ‖toC bd.zr bd.zi - (((8 * M + (2 * c + 1) : ℕ) : ℂ) ^ (-(((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)))‖ ≤ ebd)

private lemma initVertClassInv {M c sk fuel e0 : ℕ} (hM4 : 4 ≤ M) (hM16 : M ≤ 16) (hc : c < 4)
    (hfuel : fuel ≤ 13) (he0 : e0 < 2 ^ fuel) :
    let dt : ℝ := ((match sk with | 0 => 2 | 1 => 4 | _ => 8 : ℕ) : ℝ) / 128
    VertClassInv M c ((e0 : ℝ) / 128) dt (260004 / SR) (29000 / SR)
      (initListFromSpec sk fuel e0 (mkSpecList M c M))
      (initCurFromSpec sk fuel e0 (mkTermSpec (4 * M + c))) := by
  intro dt
  have hlist : ∀ k : ℕ, k ≤ M →
      (initListFromSpec sk fuel e0 (mkSpecList M c k)).length = (nsList M c k).length ∧
      ∀ p ∈ (initListFromSpec sk fuel e0 (mkSpecList M c k)).zip (nsList M c k),
        0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
        |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
        ‖toC p.1.bsr p.1.bsi - Complex.exp ((-(dt * Real.log (p.2 : ℝ) : ℝ) : ℂ) * I)‖ ≤ 235 / SR ∧
        ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-(((13 / 20 : ℝ) : ℂ) + (((e0 : ℝ) / 128 : ℝ) : ℂ) * I)))‖ ≤ 260004 / SR := by
    intro k
    induction k with
    | zero => intro _; simp [mkSpecList, initListFromSpec, nsList]
    | succ k ih =>
      intro hk
      have ⟨hlen, hrest⟩ := ih (by omega)
      simp only [mkSpecList, initListFromSpec, nsList, List.length_cons, List.zip_cons_cons, List.mem_cons]
      refine ⟨by omega, ?_⟩
      intro p hp
      rcases hp with rfl | hp'
      · set idx := 4 * (M - 1 - k) + c
        have hidx : idx < 68 := by dsimp [idx]; omega
        have hn_eq : 2 * idx + 1 = 8 * (M - 1 - k) + (2 * c + 1) := by dsimp [idx]; omega
        have hmag1 : (2 * (idx : ℝ) + 1) ^ (-(13 : ℝ) / 20) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [show (0 : ℝ) ≤ (idx : ℝ) from Nat.cast_nonneg idx]) (by norm_num)
        have hc := initCurFromSpec_sound (sk := sk) (fuel := fuel) (e0 := e0) hidx hfuel he0 hmag1 le_rfl
        generalize initCurFromSpec sk fuel e0 (mkTermSpec idx) = cur at hc ⊢
        dsimp only at hc
        rw [hn_eq] at hc
        refine ⟨by omega, hc.1, hc.2.1, hc.2.2.1, ?_, ?_⟩
        · have hbs := hc.2.2.2.1
          dsimp only [dt]; rw [← mul_div_right_comm]; exact hbs
        · have hz := hc.2.2.2.2
          have : (1 : ℝ) * (260000 / SR) + 4 / SR = 260004 / SR := by ring
          linarith
      · exact hrest p hp'
  have ⟨hl, hxs⟩ := hlist M le_rfl
  constructor
  · exact ⟨nsList M c M, List.Perm.refl _, hl, hxs⟩
  · set idx := 4 * M + c
    have hidx : idx < 68 := by dsimp [idx]; omega
    have hn_eq : 2 * idx + 1 = 8 * M + (2 * c + 1) := by dsimp [idx]; omega
    have hge33 : (33 : ℝ) ≤ 2 * (idx : ℝ) + 1 := by
      have : 33 ≤ 2 * idx + 1 := by omega
      exact_mod_cast this
    have hmag : (2 * (idx : ℝ) + 1) ^ (-(13 : ℝ) / 20) ≤ 1 / 9 :=
      le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hge33 (by norm_num)) rpow33_neg13_20_le
    have hc := initCurFromSpec_sound (sk := sk) (fuel := fuel) (e0 := e0) hidx hfuel he0 hmag (by norm_num)
    generalize initCurFromSpec sk fuel e0 (mkTermSpec idx) = cur at hc ⊢
    dsimp only at hc
    rw [hn_eq] at hc
    refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_, ?_⟩
    · have hbs := hc.2.2.2.1
      dsimp only [dt]; rw [← mul_div_right_comm]; exact hbs
    · have hz := hc.2.2.2.2
      have hSR0 : (0 : ℝ) ≤ 1 / SR := div_nonneg zero_le_one SR_pos.le
      have hnum : (1 / 9 : ℝ) * (260000 / SR) + 4 / SR ≤ 29000 / SR := by
        simp only [div_eq_mul_inv]; linarith [inv_pos.mpr SR_pos]
      linarith

private lemma stepVertClass_sound {M c : ℕ} {τ dt ez ebd : ℝ} {xs : List TermCur} {bd : TermCur}
    {sig t : ℤ}
    (hM4 : 4 ≤ M) (hM16 : M ≤ 16) (hc : c < 4)
    (hτ0 : 0 ≤ τ) (hτ40 : τ ≤ 40)
    (hsig : toR sig = 13 / 20) (ht : toR t = τ)
    (hez0 : 0 ≤ ez) (hez_hi : ez ≤ 270000 / SR)
    (hebd0 : 0 ≤ ebd) (hebd_hi : ebd ≤ 50000 / SR)
    (hinv : VertClassInv M c τ dt ez ebd xs bd) :
    let res := stepVertClass (8 * (M : ℤ) + (2 * (c : ℤ) + 1)) xs bd sig t
    let s : ℂ := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I
    ‖toC res.1.r res.1.i - H_em4_main (2 * c + 1) M s‖ ≤ 6 / 100000 ∧
    ‖toC res.1.dr res.1.di - H_em4_main_d1 (2 * c + 1) M s‖ ≤ 33 / 100000 ∧
    VertClassInv M c (τ + dt) dt (ez + 243 / SR) (ebd + 30 / SR) res.2.1 res.2.2 := by
  intro res s
  have hSR : (0 : ℝ) < SR := SR_pos
  rcases hinv with ⟨⟨ns, hperm, hlen, hxs⟩, ⟨hbl0, hbl6, hblog, hbbs, hbz⟩⟩
  have hSR_val : (1 : ℝ) / SR = 1 / 1000000000000 := by rw [SR_val]
  have hez1 : ez ≤ 1 / 1000 := le_trans hez_hi (by rw [SR_val]; norm_num)
  have hebd1 : ebd ≤ 1 / 1000 := le_trans hebd_hi (by rw [SR_val]; norm_num)
  have hm := marchVertList_aux (13 / 20) τ dt ez le_rfl hez0 hez1 xs ns 0 0 0 0 [] [] hlen hxs
    (by simp) rfl
  dsimp only at hm
  rcases hm with ⟨hm_r, hm_dr, ns', hperm', hns'len, hns'ok⟩
  rw [List.append_nil] at hperm'
  have hxs_len : xs.length = M := by rw [hlen, hperm.length_eq, nsList_length]
  have hsum_val : (ns.map fun n : ℕ => ((n : ℂ) ^ (-s))).sum =
      ∑ j ∈ Finset.range M, (((8 * j + (2 * c + 1) : ℕ) : ℂ) ^ (-s)) :=
    nsList_sum_eq M c (fun n => ((n : ℂ) ^ (-s))) hperm
  have hsum_d1 : (ns.map fun n : ℕ => (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-s))).sum =
      ∑ j ∈ Finset.range M, (-(Real.log (8 * j + (2 * c + 1) : ℕ) : ℂ)) * (((8 * j + (2 * c + 1) : ℕ) : ℂ) ^ (-s)) :=
    nsList_sum_eq M c (fun n => (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-s))) hperm
  rw [toC_zero, zero_add, hxs_len] at hm_r hm_dr
  rw [hsum_val] at hm_r
  rw [hsum_d1] at hm_dr
  set B_nat : ℕ := 8 * M + (2 * c + 1)
  have hB33 : 33 ≤ B_nat := by dsimp [B_nat]; omega
  have hB135 : B_nat ≤ 135 := by dsimp [B_nat]; omega
  have hB_cast : (B_nat : ℤ) = 8 * (M : ℤ) + (2 * (c : ℤ) + 1) := by dsimp [B_nat]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have hq3 : ‖(s - 1)⁻¹‖ ≤ 3 := by
    rw [norm_inv, inv_eq_one_div]
    have hre : 7 / 20 ≤ ‖s - 1‖ := by
      have h1 := Complex.abs_re_le_norm (s - 1)
      have h2 : (s - 1).re = -(7 / 20 : ℝ) := by simp [s]; norm_num
      rw [h2, abs_neg, abs_of_pos (by norm_num)] at h1; exact h1
    exact le_trans (one_div_le_one_div_of_le (by norm_num) hre) (by norm_num)
  have heb := evalEm4Bdry_approx (B_nat := B_nat) (lB := bd.logn) (sig := sig) (t := t)
    (br := bd.zr) (bi := bd.zi) (s := s) (q_ub := 3) (ebd := ebd)
    hB33 hB135 (by simpa [s] using hsig) (by simpa [s] using ht)
    (by simp [s]) (by simp [s]; norm_num) (by simp [s]; exact hτ0) (by simp [s]; exact hτ40)
    hs1 hq3 (by norm_num) le_rfl hbl0 hbl6 hblog hebd0 hebd_hi hbz
  dsimp only at heb
  have hbd_mag : (B_nat : ℝ) ^ (-(13 / 20 : ℝ)) ≤ 1 / 9 := by
    have hge33 : (33 : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hB33
    have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num) hge33 (by norm_num : -(13 / 20 : ℝ) ≤ 0)
    have h2 : -(13 / 20 : ℝ) = -(13 : ℝ) / 20 := by ring
    rw [h2] at h1 ⊢
    exact le_trans h1 rpow33_neg13_20_le
  have hbd_step := (termCur_step_approx (t := bd) (n := B_nat) (σ := 13 / 20) (τ := τ) (dt := dt)
    (mag := 1 / 9) (ez := ebd) (by omega) le_rfl hbd_mag (by norm_num) hebd0 hebd1 hbl0 hbl6 hblog hbbs hbz).2
  have hbd_step' : ‖toC (cmulR bd.zr bd.zi bd.bsr bd.bsi) (cmulI bd.zr bd.zi bd.bsr bd.bsi) -
      ((B_nat : ℂ) ^ (-(((13 / 20 : ℝ) : ℂ) + ((τ + dt : ℝ) : ℂ) * I)))‖ ≤ ebd + 30 / SR := by
    refine le_trans hbd_step ?_
    have hnum : (1 / 9 : ℝ) * (240 / SR) + 3 / SR ≤ 30 / SR := by
      simp only [div_eq_mul_inv]; linarith [inv_pos.mpr SR_pos]
    linarith
  have hM_le16 : (M : ℝ) ≤ 16 := by exact_mod_cast hM16
  have hM_err0 : (M : ℝ) * ez ≤ 1 / 100000 := by
    have h1 : (M : ℝ) * ez ≤ 16 * (270000 / SR) := mul_le_mul hM_le16 hez_hi hez0 (by norm_num)
    rw [SR_val] at h1; linarith
  have hM_err1 : (M : ℝ) * (6 * ez + 205 / SR) ≤ 3 / 100000 := by
    have h1 : (M : ℝ) * (6 * ez + 205 / SR) ≤ 16 * (6 * (270000 / SR) + 205 / SR) := by
      have : 0 ≤ 6 * ez + 205 / SR := by positivity
      gcongr
    exact le_trans h1 (by rw [SR_val]; norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hsplit : toC res.1.r res.1.i - H_em4_main (2 * c + 1) M s =
        (toC (marchVertList xs 0 0 0 0 []).1.r (marchVertList xs 0 0 0 0 []).1.i -
          ∑ j ∈ Finset.range M, (((8 * j + (2 * c + 1) : ℕ) : ℂ) ^ (-s))) +
        (toC (evalEm4Bdry (B_nat : ℤ) bd.logn sig t bd.zr bd.zi).r
          (evalEm4Bdry (B_nat : ℤ) bd.logn sig t bd.zr bd.zi).i -
          (((B_nat : ℂ) ^ (1 - s)) / (8 * (s - 1)) + (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s)) +
            ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1)) -
            ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * ((B_nat : ℂ) ^ (-s - 3)))) := by
      dsimp [res, stepVertClass, H_em4_main]; rw [← hB_cast, toC_add]; ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    linarith [hm_r, heb.1, hM_err0]
  · have hsplit : toC res.1.dr res.1.di - H_em4_main_d1 (2 * c + 1) M s =
        (toC (marchVertList xs 0 0 0 0 []).1.dr (marchVertList xs 0 0 0 0 []).1.di -
          ∑ j ∈ Finset.range M, (-(Real.log (8 * j + (2 * c + 1) : ℕ) : ℂ)) * (((8 * j + (2 * c + 1) : ℕ) : ℂ) ^ (-s))) +
        (toC (evalEm4Bdry (B_nat : ℤ) bd.logn sig t bd.zr bd.zi).dr
          (evalEm4Bdry (B_nat : ℤ) bd.logn sig t bd.zr bd.zi).di -
          ((((B_nat : ℂ) ^ (1 - s)) / 8) * (-(Real.log (B_nat : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) +
            (1 / 2 : ℂ) * (-(Real.log (B_nat : ℝ) : ℂ)) * ((B_nat : ℂ) ^ (-s)) +
            ((2 / 3 : ℂ) * (1 - s * (Real.log (B_nat : ℝ) : ℂ))) * ((B_nat : ℂ) ^ (-s - 1)) -
            ((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2)))) *
              ((B_nat : ℂ) ^ (-s - 3)))) := by
      dsimp [res, stepVertClass, H_em4_main_d1]; rw [← hB_cast, toC_add]; ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    linarith [hm_dr, heb.2, hM_err1]
  · exact ⟨⟨ns', hperm'.trans hperm, hns'len, hns'ok⟩, ⟨hbl0, hbl6, hblog, hbbs, hbd_step'⟩⟩

-- Combine 4 residue classes into L_func 0..3 and g0_func error bounds

private lemma and_seven_eq_mod (x : ℕ) : x &&& 7 = x % 8 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 3

private lemma and_seven_lt (x : ℕ) : x &&& 7 < 8 := by
  rw [and_seven_eq_mod]; omega

private lemma shiftRight_three_add (m k : ℕ) : (m >>> 3) >>> (3 * k) = m >>> (3 * (k + 1)) := by
  rw [← Nat.shiftRight_add]; congr 1; omega

private lemma toR_sig0S : toR sig0S = 13 / 20 := by
  have h : sig0S = 650000000000 := rfl
  rw [h]; unfold toR; rw [SR_val]; norm_num

private lemma toR_step128S (e : ℤ) : toR (e * step128S) = (e : ℝ) / 128 := by
  have h : step128S = 7812500000 := rfl
  rw [h]; unfold toR; rw [SR_val]; push_cast; ring

private lemma toR_step40S (e : ℤ) : toR (e * step40S) = (e : ℝ) / 40 := by
  have h : step40S = 25000000000 := rfl
  rw [h]; unfold toR; rw [SR_val]; push_cast; ring

private lemma checkInvHypot_sound {sig_num sig_den t_num t_den u : ℤ}
    (hsd : 0 < sig_den) (htd : 0 < t_den)
    (hok : checkInvHypot sig_num sig_den t_num t_den u = true)
    {τ : ℝ} (hτ_lo : 0 ≤ (t_num : ℝ) / (t_den : ℝ)) (hτ : (t_num : ℝ) / (t_den : ℝ) ≤ τ)
    {σ : ℝ} (hσ : |σ| = |(sig_num : ℝ) / (sig_den : ℝ)|) :
    0 ≤ toR u ∧ 1 / ‖(σ : ℂ) + (τ : ℂ) * I‖ ≤ toR u := by
  unfold checkInvHypot at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hApos, hu0⟩, hBge⟩
  have h1 := inv_hypot_le_of_sq_ge hsd htd hu0 hApos hBge
  have huR : 0 ≤ toR u := div_nonneg (by exact_mod_cast hu0) SR_pos.le
  refine ⟨huR, le_trans ?_ h1⟩
  have hnorm_eq : ‖(σ : ℂ) + (τ : ℂ) * I‖ = Real.sqrt (σ ^ 2 + τ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  rw [hnorm_eq]
  have hsq_ge : ((sig_num : ℝ) / (sig_den : ℝ)) ^ 2 + ((t_num : ℝ) / (t_den : ℝ)) ^ 2 ≤ σ ^ 2 + τ ^ 2 := by
    have hσ2 : σ ^ 2 = ((sig_num : ℝ) / (sig_den : ℝ)) ^ 2 := by
      rw [← sq_abs σ, hσ, sq_abs]
    nlinarith
  have hpos_lo : 0 < ((sig_num : ℝ) / (sig_den : ℝ)) ^ 2 + ((t_num : ℝ) / (t_den : ℝ)) ^ 2 := by
    have hsdR : (0 : ℝ) < (sig_den : ℝ) := by exact_mod_cast hsd
    have htdR : (0 : ℝ) < (t_den : ℝ) := by exact_mod_cast htd
    have hAR : (0 : ℝ) < ((sig_num * sig_num * t_den * t_den + t_num * t_num * sig_den * sig_den : ℤ) : ℝ) := by
      exact_mod_cast hApos
    have heq : ((sig_num : ℝ) / (sig_den : ℝ)) ^ 2 + ((t_num : ℝ) / (t_den : ℝ)) ^ 2 =
        ((sig_num * sig_num * t_den * t_den + t_num * t_num * sig_den * sig_den : ℤ) : ℝ) /
          ((sig_den : ℝ) ^ 2 * (t_den : ℝ) ^ 2) := by push_cast; field_simp [hsdR.ne', htdR.ne']
    rw [heq]; positivity
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos_lo) (Real.sqrt_le_sqrt hsq_ge)

private noncomputable def ysLeft (j : ℕ) : ℝ :=
  if j < 768 then (j : ℝ) / 64
  else if j < 1024 then 12 + ((j - 768 : ℕ) : ℝ) / 32
  else 20 + ((j - 1024 : ℕ) : ℝ) / 16

private lemma ysLeft_zero : ysLeft 0 = 0 := by unfold ysLeft; norm_num
private lemma ysLeft_end : ysLeft 1344 = 40 := by unfold ysLeft; norm_num

private lemma ysLeft_mono (j : ℕ) (hj : j < 1344) : ysLeft j ≤ ysLeft (j + 1) := by
  unfold ysLeft
  split_ifs with h1 h2 h3 h4 h5 h6
  · have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show j ≤ j + 1 by omega)
    linarith
  · have hj_eq : j = 767 := by omega
    subst hj_eq; norm_num
  · omega
  · omega
  · have : ((j - 768 : ℕ) : ℝ) ≤ ((j + 1 - 768 : ℕ) : ℝ) := by exact_mod_cast (show j - 768 ≤ j + 1 - 768 by omega)
    linarith
  · have hj_eq : j = 1023 := by omega
    subst hj_eq; norm_num
  · omega
  · omega
  · have : ((j - 1024 : ℕ) : ℝ) ≤ ((j + 1 - 1024 : ℕ) : ℝ) := by exact_mod_cast (show j - 1024 ≤ j + 1 - 1024 by omega)
    linarith

private lemma ysLeft_block_eq (zid bLoc s : ℕ) (_hzid : zid < 4)
    (hb : (zid = 0 ∧ bLoc < 8) ∨ (zid = 1 ∧ bLoc < 16) ∨ (zid = 2 ∧ bLoc < 8) ∨ (zid = 3 ∧ bLoc < 10))
    (hs : s ≤ 32) :
    let e0 : ℕ := zoneEStart zid + bLoc * 32 * zoneEStep zid
    let es : ℤ := (zoneEStep zid : ℤ)
    ysLeft (32 * (zoneBlkOff zid + bLoc) + s) = (((e0 : ℤ) - es / 2 + (s : ℤ) * es : ℤ) : ℝ) / 128 := by
  intro e0 es
  rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · simp only [e0, es, zoneEStart, zoneEStep, zoneBlkOff, ysLeft]
    split_ifs with h1 <;> try omega
    rw [show ((2 : ℕ) : ℤ) / 2 = 1 by decide]; push_cast; ring
  · simp only [e0, es, zoneEStart, zoneEStep, zoneBlkOff, ysLeft]
    split_ifs with h1 h2
    · rw [show ((2 : ℕ) : ℤ) / 2 = 1 by decide]; push_cast; ring
    · have hbl : bLoc = 15 ∧ s = 32 := by omega
      rw [hbl.1, hbl.2]; norm_num
    · omega
  · simp only [e0, es, zoneEStart, zoneEStep, zoneBlkOff, ysLeft]
    split_ifs with h1 h2
    · omega
    · have hsub : ((32 * (24 + bLoc) + s - 768 : ℕ) : ℝ) = (32 * (bLoc : ℝ) + (s : ℝ)) := by
        have : 32 * (24 + bLoc) + s - 768 = 32 * bLoc + s := by omega
        rw [this]; push_cast; ring
      rw [hsub, show ((4 : ℕ) : ℤ) / 2 = 2 by decide]; push_cast; ring
    · have hbl : bLoc = 7 ∧ s = 32 := by omega
      rw [hbl.1, hbl.2]; norm_num
  · simp only [e0, es, zoneEStart, zoneEStep, zoneBlkOff, ysLeft]
    split_ifs with h1 h2
    · omega
    · omega
    · have hsub : ((32 * (32 + bLoc) + s - 1024 : ℕ) : ℝ) = (32 * (bLoc : ℝ) + (s : ℝ)) := by
        have : 32 * (32 + bLoc) + s - 1024 = 32 * bLoc + s := by omega
        rw [this]; push_cast; ring
      rw [hsub, show ((8 : ℕ) : ℤ) / 2 = 4 by decide]; push_cast; ring

private lemma runVertRangeGo_zero (s0 s1 s2 s3 : List TermSpec) (bs0 bs1 bs2 bs3 : TermSpec)
    (zid bStart : ℕ) (acc : ℤ) :
    runVertRangeGo s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart 0 acc = (true, acc) := rfl

private lemma runVertRangeGo_succ (s0 s1 s2 s3 : List TermSpec) (bs0 bs1 bs2 bs3 : TermSpec)
    (zid bStart c : ℕ) (acc : ℤ) (ok1 : Bool) (v1 : ℤ)
    (hblk : runVertBlockWith s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid (bStart + c) = (ok1, v1)) :
    runVertRangeGo s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart (c + 1) acc =
      if ok1 then runVertRangeGo s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart c (acc + v1) else (false, 0) := by
  conv_lhs => unfold runVertRangeGo
  rw [hblk]

private lemma topCur_step_approx {t : TopCur} {n : ℕ} {σ mag ez : ℝ}
    (hn : 0 < n) (_hσ : 13 / 20 ≤ σ)
    (hmag : (n : ℝ) ^ (-σ) ≤ mag) (hmag1 : mag ≤ 1)
    (hez0 : 0 ≤ ez) (hez1 : ez ≤ 1 / 1000)
    (hlog0 : 0 ≤ t.logn) (hlog6 : t.logn ≤ 6 * S) (hlog : |Real.log (n : ℝ) - toR t.logn| ≤ 200 / SR)
    (_hps0 : 0 ≤ t.ps) (hps : |toR t.ps - (n : ℝ) ^ (-(1 : ℝ) / 20)| ≤ 1 / SR)
    (hz : ‖toC t.zr t.zi - ((n : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))‖ ≤ ez) :
    let s : ℂ := (σ : ℂ) + (40 : ℂ) * I
    let s' : ℂ := ((σ + 1 / 20 : ℝ) : ℂ) + (40 : ℂ) * I
    ‖toC (-((t.logn * t.zr) / S)) (-((t.logn * t.zi) / S)) - (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-s))‖ ≤
      6 * ez + 205 / SR ∧
    ‖toC ((t.zr * t.ps) / S) ((t.zi * t.ps) / S) - ((n : ℂ) ^ (-s'))‖ ≤
      ez + mag * (1 / SR) + 3 / SR := by
  intro s s'
  have hns : ‖((n : ℂ) ^ (-s))‖ ≤ mag := by
    rw [norm_nat_cpow_neg n hn s]; simpa [s] using hmag
  have hns1 : ‖((n : ℂ) ^ (-s))‖ ≤ 1 := le_trans hns hmag1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hstep1 : (n : ℝ) ^ (-(1 : ℝ) / 20) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hstep_nn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 20) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  constructor
  · have hcm : ‖toC ((t.logn * t.zr) / S) ((t.logn * t.zi) / S) - (toR t.logn : ℂ) * toC t.zr t.zi‖ ≤ 2 / SR := by
      have h1 := norm_toC_cmul_sub_le t.logn 0 t.zr t.zi
      have e1 : cmulR t.logn 0 t.zr t.zi = (t.logn * t.zr) / S := by unfold cmulR; simp
      have e2 : cmulI t.logn 0 t.zr t.zi = (t.logn * t.zi) / S := by unfold cmulI; simp
      have e3 : toC t.logn 0 = (toR t.logn : ℂ) := by simp [toC, toR]
      rwa [e1, e2, e3] at h1
    have hneg_eq : toC (-((t.logn * t.zr) / S)) (-((t.logn * t.zi) / S)) - (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-s)) =
        -(toC ((t.logn * t.zr) / S) ((t.logn * t.zi) / S) - (Real.log (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s))) := by
      rw [toC_neg]; ring
    rw [hneg_eq, norm_neg]
    have hsplit : toC ((t.logn * t.zr) / S) ((t.logn * t.zi) / S) - (Real.log (n : ℝ) : ℂ) * ((n : ℂ) ^ (-s)) =
        (toC ((t.logn * t.zr) / S) ((t.logn * t.zi) / S) - (toR t.logn : ℂ) * toC t.zr t.zi) +
        (toR t.logn : ℂ) * (toC t.zr t.zi - ((n : ℂ) ^ (-s))) +
        ((toR t.logn - Real.log (n : ℝ) : ℝ) : ℂ) * ((n : ℂ) ^ (-s)) := by push_cast; ring
    rw [hsplit]
    refine le_trans (norm_add3_le' _ _ _) ?_
    have hlog_le6 : |toR t.logn| ≤ 6 := by
      have hnn : 0 ≤ toR t.logn := div_nonneg (by exact_mod_cast hlog0) SR_pos.le
      rw [abs_of_nonneg hnn]; unfold toR; rw [div_le_iff₀ SR_pos]
      have : (t.logn : ℝ) ≤ ((6 * S : ℤ) : ℝ) := by exact_mod_cast hlog6
      push_cast at this; rw [show (S : ℝ) = SR by rfl] at this; linarith
    have h2 : ‖(toR t.logn : ℂ) * (toC t.zr t.zi - ((n : ℂ) ^ (-s)))‖ ≤ 6 * ez := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul hlog_le6 hz (norm_nonneg _) (by norm_num)
    have h3 : ‖((toR t.logn - Real.log (n : ℝ) : ℝ) : ℂ) * ((n : ℂ) ^ (-s))‖ ≤ 200 / SR := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      linarith [mul_le_mul hlog hns1 (norm_nonneg _) (div_nonneg (by norm_num) SR_pos.le)]
    have hSR0 : (0 : ℝ) ≤ 1 / SR := div_nonneg zero_le_one SR_pos.le
    linarith [hcm, h2, h3, show (2 : ℝ) / SR + 200 / SR ≤ 205 / SR by simp only [div_eq_mul_inv]; linarith [inv_pos.mpr SR_pos]]
  · have hmul_s : ((n : ℂ) ^ (-s)) * (((n : ℝ) ^ (-(1 : ℝ) / 20) : ℝ) : ℂ) = ((n : ℂ) ^ (-s')) := by
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ofReal_cpow_eq_cexp hnR, ofReal_cpow_eq_cexp hnR, Real.rpow_def_of_pos hnR,
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; dsimp [s, s']; push_cast; ring
    have hcm : ‖toC ((t.zr * t.ps) / S) ((t.zi * t.ps) / S) - toC t.zr t.zi * (toR t.ps : ℂ)‖ ≤ 2 / SR := by
      have h1 := norm_toC_cmul_sub_le t.zr t.zi t.ps 0
      have e1 : cmulR t.zr t.zi t.ps 0 = (t.zr * t.ps) / S := by unfold cmulR; simp
      have e2 : cmulI t.zr t.zi t.ps 0 = (t.zi * t.ps) / S := by unfold cmulI; simp
      have e3 : toC t.ps 0 = (toR t.ps : ℂ) := by simp [toC, toR]
      rwa [e1, e2, e3] at h1
    rw [← hmul_s]
    have hsplit : toC ((t.zr * t.ps) / S) ((t.zi * t.ps) / S) - ((n : ℂ) ^ (-s)) * (((n : ℝ) ^ (-(1 : ℝ) / 20) : ℝ) : ℂ) =
        (toC ((t.zr * t.ps) / S) ((t.zi * t.ps) / S) - toC t.zr t.zi * (toR t.ps : ℂ)) +
        (toC t.zr t.zi - ((n : ℂ) ^ (-s))) * (((n : ℝ) ^ (-(1 : ℝ) / 20) : ℝ) : ℂ) +
        ((n : ℂ) ^ (-s)) * ((toR t.ps - (n : ℝ) ^ (-(1 : ℝ) / 20) : ℝ) : ℂ) +
        (toC t.zr t.zi - ((n : ℂ) ^ (-s))) * ((toR t.ps - (n : ℝ) ^ (-(1 : ℝ) / 20) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit]
    refine le_trans (norm_add4_le' _ _ _ _) ?_
    have h2 : ‖(toC t.zr t.zi - ((n : ℂ) ^ (-s))) * (((n : ℝ) ^ (-(1 : ℝ) / 20) : ℝ) : ℂ)‖ ≤ ez := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hstep_nn]
      nlinarith [mul_le_mul hz hstep1 hstep_nn hez0]
    have h3 : ‖((n : ℂ) ^ (-s)) * ((toR t.ps - (n : ℝ) ^ (-(1 : ℝ) / 20) : ℝ) : ℂ)‖ ≤ mag * (1 / SR) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hns hps (abs_nonneg _) (le_trans (norm_nonneg _) hns)
    have h4 : ‖(toC t.zr t.zi - ((n : ℂ) ^ (-s))) * ((toR t.ps - (n : ℝ) ^ (-(1 : ℝ) / 20) : ℝ) : ℂ)‖ ≤ 1 / SR := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hprod := mul_le_mul (le_trans hz hez1) hps (abs_nonneg _) (by norm_num)
      linarith [show (1 / 1000 : ℝ) * (1 / SR) ≤ 1 / SR by simp only [div_eq_mul_inv]; linarith [inv_pos.mpr SR_pos]]
    linarith [show (3 : ℝ) / SR = 2 / SR + 1 / SR by ring]

private lemma marchTopList_aux (σ ez : ℝ) (hσ : 13 / 20 ≤ σ) (hez0 : 0 ≤ ez) (hez1 : ez ≤ 1 / 1000) :
    ∀ (xs : List TopCur) (ns : List ℕ) (r0 i0 dr0 di0 : ℤ) (out : List TopCur) (outN : List ℕ),
      xs.length = ns.length →
      (∀ p ∈ xs.zip ns, 0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
        |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
        0 ≤ p.1.ps ∧ |toR p.1.ps - (p.2 : ℝ) ^ (-(1 : ℝ) / 20)| ≤ 1 / SR ∧
        ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))‖ ≤ ez) →
      (∀ p ∈ out.zip outN, 0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
        |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
        0 ≤ p.1.ps ∧ |toR p.1.ps - (p.2 : ℝ) ^ (-(1 : ℝ) / 20)| ≤ 1 / SR ∧
        ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-(((σ + 1 / 20 : ℝ) : ℂ) + (40 : ℂ) * I)))‖ ≤ ez + 4 / SR) →
      out.length = outN.length →
      let res := marchTopList xs r0 i0 dr0 di0 out
      ‖toC res.1.r res.1.i - (toC r0 i0 + (ns.map fun n : ℕ => ((n : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))).sum)‖ ≤
        (xs.length : ℝ) * ez ∧
      ‖toC res.1.dr res.1.di - (toC dr0 di0 + (ns.map fun n : ℕ => (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))).sum)‖ ≤
        (xs.length : ℝ) * (6 * ez + 205 / SR) ∧
      ∃ ns' : List ℕ, ns'.Perm (ns ++ outN) ∧ res.2.length = ns'.length ∧
        (∀ p ∈ res.2.zip ns', 0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
          |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
          0 ≤ p.1.ps ∧ |toR p.1.ps - (p.2 : ℝ) ^ (-(1 : ℝ) / 20)| ≤ 1 / SR ∧
          ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-(((σ + 1 / 20 : ℝ) : ℂ) + (40 : ℂ) * I)))‖ ≤ ez + 4 / SR) := by
  intro xs
  induction xs with
  | nil =>
    intro ns r0 i0 dr0 di0 out outN hlen _ hout houtLen
    cases ns with
    | nil =>
      simp only [marchTopList, List.map_nil, List.sum_nil, add_zero, sub_self, norm_zero,
        List.length_nil, Nat.cast_zero, zero_mul, le_refl, true_and, List.nil_append]
      exact ⟨outN, List.Perm.refl _, houtLen, hout⟩
    | cons _ _ => simp at hlen
  | cons t rest ih =>
    intro ns r0 i0 dr0 di0 out outN hlen hxs hout houtLen
    cases ns with
    | nil => simp at hlen
    | cons n nrest =>
      have hlen' : rest.length = nrest.length := by simpa using hlen
      have ⟨hn, hl0, hl6, hlog, hps0, hps, hz⟩ := hxs (t, n) (by simp)
      have hmag1 : (n : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
      have ⟨hd_err, hstep_err⟩ := topCur_step_approx hn hσ hmag1 le_rfl hez0 hez1 hl0 hl6 hlog hps0 hps hz
      have hstep_err' : ‖toC ((t.zr * t.ps) / S) ((t.zi * t.ps) / S) -
          ((n : ℂ) ^ (-(((σ + 1 / 20 : ℝ) : ℂ) + (40 : ℂ) * I)))‖ ≤ ez + 4 / SR := by
        have h4 : ez + 1 * (1 / SR) + 3 / SR = ez + 4 / SR := by ring
        linarith
      let t' : TopCur := ⟨t.logn, t.ps, (t.zr * t.ps) / S, (t.zi * t.ps) / S⟩
      have hout' : ∀ p ∈ (t' :: out).zip (n :: outN), 0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
          |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
          0 ≤ p.1.ps ∧ |toR p.1.ps - (p.2 : ℝ) ^ (-(1 : ℝ) / 20)| ≤ 1 / SR ∧
          ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-(((σ + 1 / 20 : ℝ) : ℂ) + (40 : ℂ) * I)))‖ ≤ ez + 4 / SR := by
        intro p hp
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨hn, hl0, hl6, hlog, hps0, hps, hstep_err'⟩
        · exact hout p hp'
      have hrest := ih nrest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S)
        (t' :: out) (n :: outN) hlen' (fun p hp => hxs p (by simp [hp])) hout' (by simp [houtLen])
      rcases hrest with ⟨hr_ih, hdr_ih, ns', hperm, hns'len, hns'ok⟩
      simp only [marchTopList, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, ns', hperm.trans (by
        have h1 : nrest ++ n :: outN = nrest ++ [n] ++ outN := by simp
        have h2 : n :: nrest ++ outN = [n] ++ nrest ++ outN := by simp
        rw [h1, h2]; exact List.perm_append_comm.append_right outN), hns'len, hns'ok⟩
      · have hsplit : toC (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.r
            (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.i -
            (toC r0 i0 + ((n : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)) + (nrest.map fun k : ℕ => ((k : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))).sum)) =
            (toC (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.r
              (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.i -
              (toC (r0 + t.zr) (i0 + t.zi) + (nrest.map fun k : ℕ => ((k : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))).sum)) +
            (toC t.zr t.zi - ((n : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))) := by rw [toC_add]; ring
        rw [hsplit]
        linarith [norm_add_le
          (toC (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.r
            (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.i -
            (toC (r0 + t.zr) (i0 + t.zi) + (nrest.map fun k : ℕ => ((k : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))).sum))
          (toC t.zr t.zi - ((n : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I))))]
      · have hsplit : toC (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.dr
            (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.di -
            (toC dr0 di0 + ((-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I))) +
              (nrest.map fun k : ℕ => (-(Real.log (k : ℝ) : ℂ)) * ((k : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))).sum)) =
            (toC (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.dr
              (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.di -
              (toC (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) +
                (nrest.map fun k : ℕ => (-(Real.log (k : ℝ) : ℂ)) * ((k : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))).sum)) +
            (toC (-((t.logn * t.zr) / S)) (-((t.logn * t.zi) / S)) -
              (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))) := by rw [toC_sub, toC_neg]; ring
        rw [hsplit]
        linarith [norm_add_le
          (toC (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.dr
            (marchTopList rest (r0 + t.zr) (i0 + t.zi) (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) (t' :: out)).1.di -
            (toC (dr0 - (t.logn * t.zr) / S) (di0 - (t.logn * t.zi) / S) +
              (nrest.map fun k : ℕ => (-(Real.log (k : ℝ) : ℂ)) * ((k : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))).sum))
          (toC (-((t.logn * t.zr) / S)) (-((t.logn * t.zi) / S)) -
            (-(Real.log (n : ℝ) : ℂ)) * ((n : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I))))]

private def TopClassInv (c : ℕ) (σ ez ebd : ℝ) (xs : List TopCur) (bd : TopCur) : Prop :=
  (∃ ns : List ℕ, ns.Perm (nsList 16 c 16) ∧ xs.length = ns.length ∧
    ∀ p ∈ xs.zip ns, 0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
      |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
      0 ≤ p.1.ps ∧ |toR p.1.ps - (p.2 : ℝ) ^ (-(1 : ℝ) / 20)| ≤ 1 / SR ∧
      ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))‖ ≤ ez) ∧
  (0 ≤ bd.logn ∧ bd.logn ≤ 6 * S ∧
    |Real.log ((128 + (2 * c + 1) : ℕ) : ℝ) - toR bd.logn| ≤ 200 / SR ∧
    0 ≤ bd.ps ∧ |toR bd.ps - ((128 + (2 * c + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 20)| ≤ 1 / SR ∧
    ‖toC bd.zr bd.zi - (((128 + (2 * c + 1) : ℕ) : ℂ) ^ (-((σ : ℂ) + (40 : ℂ) * I)))‖ ≤ ebd)

private lemma initTopItem_sound {idx : ℕ} (hidx : idx < 68) {mag : ℝ}
    (hmag : (2 * idx + 1 : ℝ) ^ (-(27 : ℝ) / 40) ≤ mag) (_hmag1 : mag ≤ 1) :
    let n : ℕ := 2 * idx + 1
    let cur := initTopItem idx
    0 ≤ cur.logn ∧ cur.logn ≤ 6 * S ∧ |Real.log (n : ℝ) - toR cur.logn| ≤ 200 / SR ∧
    0 ≤ cur.ps ∧ |toR cur.ps - (n : ℝ) ^ (-(1 : ℝ) / 20)| ≤ 1 / SR ∧
    ‖toC cur.zr cur.zi - ((n : ℂ) ^ (-(((27 / 40 : ℝ) : ℂ) + (40 : ℂ) * I)))‖ ≤
      mag * (260000 / SR) + 8 / SR := by
  intro n cur
  have hSR : (0 : ℝ) < SR := SR_pos
  have hlog := logTbl_approx (n := n) (by dsimp [n]; omega) (by dsimp [n]; omega)
  have hpow := powTbls_sound hidx
  have hsr := mkStep128_approx hlog.1 hlog.2.1 hlog.2.2
  have hn_pos : 0 < n := by dsimp [n]; omega
  dsimp only [cur, initTopItem]
  rcases hsr_eq : mkStep128 (logTbl.getD (2 * idx + 1) 0) with ⟨sr, si⟩
  rcases hcp_eq : cpowFuel 13 5120 sr si S 0 with ⟨pr, pi⟩
  dsimp only
  have hcp_bd : ((201 / 100 : ℝ) ^ (13 : ℕ) - 1) * (25 / SR + 4 / SR) ≤ 260000 / SR := by
    have hnum : ((201 / 100 : ℝ) ^ (13 : ℕ) - 1) * 29 ≤ 260000 := by norm_num
    have hfac : ((201 / 100 : ℝ) ^ (13 : ℕ) - 1) * (25 / SR + 4 / SR) =
        (((201 / 100 : ℝ) ^ (13 : ℕ) - 1) * 29) * SR⁻¹ := by ring
    rw [hfac, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr SR_pos.le)
  have hsr' : ‖toC sr si - Complex.exp ((-(Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)‖ ≤ 25 / SR := by
    dsimp [n] at hsr ⊢; rw [hsr_eq] at hsr; exact hsr
  have hcp := cpowFuel_approx 13 5120 sr si S 0
    (Complex.exp ((-(Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I)) 1 (25 / SR) 0
    (by decide) (norm_exp_neg_real_I _) (by simp) (div_nonneg (by norm_num) SR_pos.le) le_rfl
    hsr' (by simp [toC_one]) (by linarith [hcp_bd, show (260000 : ℝ) / SR ≤ 1 / 100 by rw [SR_val]; norm_num])
  rw [hcp_eq] at hcp
  have hpow_exp : Complex.exp ((-(Real.log (n : ℝ) / 128 : ℝ) : ℂ) * I) ^ (5120 : ℕ) =
      Complex.exp ((-(40 * Real.log (n : ℝ) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  set w := Complex.exp ((-(40 * Real.log (n : ℝ) : ℝ) : ℂ) * I)
  have hcp2 : ‖toC pr pi - w‖ ≤ 260000 / SR := by
    rw [one_mul, zero_add, hpow_exp] at hcp
    exact le_trans hcp hcp_bd
  set a := powSig0Tbl.getD idx 0
  set b := powHalfTbl.getD idx 0
  set mag0 := (a * b) / S
  have ha_pow : (n : ℝ) ^ (-(13 : ℝ) / 20) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn_pos) (by norm_num)
  have hb_pow : (n : ℝ) ^ (-(1 : ℝ) / 40) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn_pos) (by norm_num)
  have hab_mul : (n : ℝ) ^ (-(13 : ℝ) / 20) * (n : ℝ) ^ (-(1 : ℝ) / 40) = (n : ℝ) ^ (-(27 : ℝ) / 40) := by
    rw [← Real.rpow_add (by exact_mod_cast hn_pos)]; congr 1; ring
  have hmag0_err : |toR mag0 - (n : ℝ) ^ (-(27 : ℝ) / 40)| ≤ 4 / SR := by
    have hd := ediv_bounds (a * b) S S_pos
    have hS : (S : ℝ) = SR := rfl
    have hdiv_err : |toR mag0 - toR a * toR b| ≤ 1 / SR := by
      rw [abs_le]; dsimp [mag0, toR]; push_cast at hd ⊢; rw [hS] at hd
      have heq : (a : ℝ) / SR * ((b : ℝ) / SR) = ((a : ℝ) * (b : ℝ) / SR) / SR := by ring
      rw [heq]
      constructor
      · rw [le_sub_iff_add_le, ← neg_div, ← add_div, div_le_div_iff_of_pos_right SR_pos]; linarith [hd.2]
      · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff_of_pos_right SR_pos]; linarith [hd.1]
    have hprod_err : |toR a * toR b - (n : ℝ) ^ (-(27 : ℝ) / 40)| ≤ 3 / SR := by
      rw [← hab_mul]
      have hsp : toR a * toR b - (n : ℝ) ^ (-(13 : ℝ) / 20) * (n : ℝ) ^ (-(1 : ℝ) / 40) =
          (toR a - (n : ℝ) ^ (-(13 : ℝ) / 20)) * (n : ℝ) ^ (-(1 : ℝ) / 40) +
          (n : ℝ) ^ (-(13 : ℝ) / 20) * (toR b - (n : ℝ) ^ (-(1 : ℝ) / 40)) +
          (toR a - (n : ℝ) ^ (-(13 : ℝ) / 20)) * (toR b - (n : ℝ) ^ (-(1 : ℝ) / 40)) := by ring
      rw [hsp]
      have ht := le_trans
        (abs_add_le ((toR a - (n : ℝ) ^ (-(13 : ℝ) / 20)) * (n : ℝ) ^ (-(1 : ℝ) / 40) +
          (n : ℝ) ^ (-(13 : ℝ) / 20) * (toR b - (n : ℝ) ^ (-(1 : ℝ) / 40)))
          ((toR a - (n : ℝ) ^ (-(13 : ℝ) / 20)) * (toR b - (n : ℝ) ^ (-(1 : ℝ) / 40))))
        (add_le_add (abs_add_le ((toR a - (n : ℝ) ^ (-(13 : ℝ) / 20)) * (n : ℝ) ^ (-(1 : ℝ) / 40))
          ((n : ℝ) ^ (-(13 : ℝ) / 20) * (toR b - (n : ℝ) ^ (-(1 : ℝ) / 40)))) le_rfl)
      simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at ht
      have h1 : |toR a - (n : ℝ) ^ (-(13 : ℝ) / 20)| * (n : ℝ) ^ (-(1 : ℝ) / 40) ≤ 1 / SR := by
        simpa only [mul_one] using mul_le_mul hpow.2.1 hb_pow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (div_nonneg zero_le_one SR_pos.le)
      have h2 : (n : ℝ) ^ (-(13 : ℝ) / 20) * |toR b - (n : ℝ) ^ (-(1 : ℝ) / 40)| ≤ 1 / SR := by
        simpa only [one_mul] using mul_le_mul ha_pow hpow.2.2.2.1 (abs_nonneg _) zero_le_one
      have h3 : |toR a - (n : ℝ) ^ (-(13 : ℝ) / 20)| * |toR b - (n : ℝ) ^ (-(1 : ℝ) / 40)| ≤ 1 / SR := by
        have hm := mul_le_mul hpow.2.1 hpow.2.2.2.1 (abs_nonneg _) (div_nonneg zero_le_one SR_pos.le)
        have : (1 / SR) * (1 / SR) ≤ 1 / SR := by rw [SR_val]; norm_num
        linarith
      exact le_trans ht (by linarith [h1, h2, h3, show (3 : ℝ) / SR = 1 / SR + 1 / SR + 1 / SR by ring])
    have := abs_add_le (toR mag0 - toR a * toR b) (toR a * toR b - (n : ℝ) ^ (-(27 : ℝ) / 40))
    have heq : (toR mag0 - toR a * toR b) + (toR a * toR b - (n : ℝ) ^ (-(27 : ℝ) / 40)) =
        toR mag0 - (n : ℝ) ^ (-(27 : ℝ) / 40) := by ring
    rw [heq] at this; linarith [show (4 : ℝ) / SR = 1 / SR + 3 / SR by ring]
  have hzr_err : ‖toC ((mag0 * pr) / S) ((mag0 * pi) / S) - (toR mag0 : ℂ) * toC pr pi‖ ≤ 2 / SR := by
    have h1 := norm_toC_cmul_sub_le mag0 0 pr pi
    have e1 : cmulR mag0 0 pr pi = (mag0 * pr) / S := by unfold cmulR; simp
    have e2 : cmulI mag0 0 pr pi = (mag0 * pi) / S := by unfold cmulI; simp
    have e3 : toC mag0 0 = (toR mag0 : ℂ) := by simp [toC, toR]
    rwa [e1, e2, e3] at h1
  have hn_eq : 2 * (idx : ℝ) + 1 = (n : ℝ) := by dsimp [n]; push_cast; rfl
  have hmag_n : (n : ℝ) ^ (-(27 : ℝ) / 40) ≤ mag := by rwa [← hn_eq]
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]; rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      Complex.neg_im, Complex.ofReal_im, neg_zero, sub_zero, Real.exp_zero]
  have hprod2 : ‖(toR mag0 : ℂ) * toC pr pi - (((n : ℝ) ^ (-(27 : ℝ) / 40) : ℝ) : ℂ) * w‖ ≤
      mag * (260000 / SR) + 6 / SR := by
    have hsplit : (toR mag0 : ℂ) * toC pr pi - (((n : ℝ) ^ (-(27 : ℝ) / 40) : ℝ) : ℂ) * w =
        (((n : ℝ) ^ (-(27 : ℝ) / 40) : ℝ) : ℂ) * (toC pr pi - w) +
        ((toR mag0 - (n : ℝ) ^ (-(27 : ℝ) / 40) : ℝ) : ℂ) * w +
        ((toR mag0 - (n : ℝ) ^ (-(27 : ℝ) / 40) : ℝ) : ℂ) * (toC pr pi - w) := by push_cast; ring
    rw [hsplit]
    refine le_trans (norm_add3_le' _ _ _) ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm, mul_one,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have h1 : (n : ℝ) ^ (-(27 : ℝ) / 40) * ‖toC pr pi - w‖ ≤ mag * (260000 / SR) :=
      mul_le_mul hmag_n hcp2 (norm_nonneg _) (le_trans (Real.rpow_nonneg (Nat.cast_nonneg n) _) hmag_n)
    have h2 : |toR mag0 - (n : ℝ) ^ (-(27 : ℝ) / 40)| * ‖toC pr pi - w‖ ≤ 2 / SR := by
      have hm := mul_le_mul hmag0_err hcp2 (norm_nonneg _) (by positivity)
      have : (4 / SR) * (260000 / SR) ≤ 2 / SR := by rw [SR_val]; norm_num
      linarith
    linarith [hmag0_err, h1, h2, show (6 : ℝ) / SR = 4 / SR + 2 / SR by ring]
  refine ⟨hlog.1, hlog.2.1, hlog.2.2, hpow.2.2.2.2.1, hpow.2.2.2.2.2, ?_⟩
  have hcpow := nat_cpow_neg_split n hn_pos (27 / 40) 40
  have h40 : ((40 : ℝ) : ℂ) = (40 : ℂ) := by norm_num
  have h27 : -(27 / 40 : ℝ) = -(27 : ℝ) / 40 := by ring
  rw [h40, h27] at hcpow
  rw [hcpow]
  have hw_eq : Complex.exp (((-(40 * Real.log (n : ℝ)) : ℝ) : ℂ) * I) = w := by
    dsimp [w]; push_cast; rfl
  rw [hw_eq]
  change ‖toC ((mag0 * pr) / S) ((mag0 * pi) / S) - (((n : ℝ) ^ (-(27 : ℝ) / 40) : ℝ) : ℂ) * w‖ ≤ _
  have htri := norm_add_le
    (toC ((mag0 * pr) / S) ((mag0 * pi) / S) - (toR mag0 : ℂ) * toC pr pi)
    ((toR mag0 : ℂ) * toC pr pi - (((n : ℝ) ^ (-(27 : ℝ) / 40) : ℝ) : ℂ) * w)
  have heq : (toC ((mag0 * pr) / S) ((mag0 * pi) / S) - (toR mag0 : ℂ) * toC pr pi) +
      ((toR mag0 : ℂ) * toC pr pi - (((n : ℝ) ^ (-(27 : ℝ) / 40) : ℝ) : ℂ) * w) =
      toC ((mag0 * pr) / S) ((mag0 * pi) / S) - (((n : ℝ) ^ (-(27 : ℝ) / 40) : ℝ) : ℂ) * w := by ring
  rw [heq] at htri
  linarith [htri, hzr_err, hprod2, show (8 : ℝ) / SR = 2 / SR + 6 / SR by ring]

private lemma initTopClassInv {c : ℕ} (hc : c < 4) :
    TopClassInv c (27 / 40) (260008 / SR) (29000 / SR) (initTopList c 16) (initTopItem (64 + c)) := by
  have hlist : ∀ k : ℕ, k ≤ 16 →
      (initTopList c k).length = (nsList 16 c k).length ∧
      ∀ p ∈ (initTopList c k).zip (nsList 16 c k),
        0 < p.2 ∧ 0 ≤ p.1.logn ∧ p.1.logn ≤ 6 * S ∧
        |Real.log (p.2 : ℝ) - toR p.1.logn| ≤ 200 / SR ∧
        0 ≤ p.1.ps ∧ |toR p.1.ps - (p.2 : ℝ) ^ (-(1 : ℝ) / 20)| ≤ 1 / SR ∧
        ‖toC p.1.zr p.1.zi - ((p.2 : ℂ) ^ (-(((27 / 40 : ℝ) : ℂ) + (40 : ℂ) * I)))‖ ≤ 260008 / SR := by
    intro k
    induction k with
    | zero => intro _; simp [initTopList, nsList]
    | succ k ih =>
      intro hk
      have ⟨hlen, hrest⟩ := ih (by omega)
      simp only [initTopList, nsList, List.length_cons, List.zip_cons_cons, List.mem_cons]
      refine ⟨by omega, ?_⟩
      intro p hp
      rcases hp with rfl | hp'
      · set idx := 4 * (15 - k) + c
        have hidx : idx < 68 := by dsimp [idx]; omega
        have hn_eq : 2 * idx + 1 = 8 * (16 - 1 - k) + (2 * c + 1) := by dsimp [idx]; omega
        have hmag1 : (2 * (idx : ℝ) + 1) ^ (-(27 : ℝ) / 40) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [show (0 : ℝ) ≤ (idx : ℝ) from Nat.cast_nonneg idx]) (by norm_num)
        have hc := initTopItem_sound hidx hmag1 le_rfl
        generalize initTopItem idx = cur at hc ⊢
        dsimp only at hc; rw [hn_eq] at hc
        refine ⟨by omega, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, ?_⟩
        have hz := hc.2.2.2.2.2
        have : (1 : ℝ) * (260000 / SR) + 8 / SR = 260008 / SR := by ring
        linarith
      · exact hrest p hp'
  have ⟨hl, hxs⟩ := hlist 16 le_rfl
  constructor
  · exact ⟨nsList 16 c 16, List.Perm.refl _, hl, hxs⟩
  · set idx := 64 + c
    have hidx : idx < 68 := by dsimp [idx]; omega
    have hn_eq : 2 * idx + 1 = 128 + (2 * c + 1) := by dsimp [idx]; omega
    have hge33 : (33 : ℝ) ≤ 2 * (idx : ℝ) + 1 := by
      have : 33 ≤ 2 * idx + 1 := by omega
      exact_mod_cast this
    have hmag : (2 * (idx : ℝ) + 1) ^ (-(27 : ℝ) / 40) ≤ 1 / 9 := by
      have h1 : (2 * (idx : ℝ) + 1) ^ (-(27 : ℝ) / 40) ≤ (2 * (idx : ℝ) + 1) ^ (-(13 : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact le_trans h1 (le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) hge33 (by norm_num)) rpow33_neg13_20_le)
    have hc := initTopItem_sound hidx hmag (by norm_num)
    generalize initTopItem idx = cur at hc ⊢
    dsimp only at hc; rw [hn_eq] at hc
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, ?_⟩
    have hz := hc.2.2.2.2.2
    have : (1 / 9 : ℝ) * (260000 / SR) + 8 / SR ≤ 29000 / SR := by
      simp only [div_eq_mul_inv]; linarith [inv_pos.mpr SR_pos]
    linarith

private lemma stepTopClass_sound {c : ℕ} {σ ez ebd : ℝ} {xs : List TopCur} {bd : TopCur} {sig : ℤ}
    (hc : c < 4) (hσ1 : 13 / 20 ≤ σ) (hσ2 : σ ≤ 2) (hsig : toR sig = σ)
    (hez0 : 0 ≤ ez) (hez_hi : ez ≤ 270000 / SR)
    (hebd0 : 0 ≤ ebd) (hebd_hi : ebd ≤ 50000 / SR)
    (hinv : TopClassInv c σ ez ebd xs bd) :
    let res := stepTopClass (128 + (2 * (c : ℤ) + 1)) xs bd sig
    let s : ℂ := (σ : ℂ) + (40 : ℂ) * I
    ‖toC res.1.r res.1.i - H_em4_main (2 * c + 1) 16 s‖ ≤ 6 / 100000 ∧
    ‖toC res.1.dr res.1.di - H_em4_main_d1 (2 * c + 1) 16 s‖ ≤ 33 / 100000 ∧
    TopClassInv c (σ + 1 / 20) (ez + 4 / SR) (ebd + 4 / SR) res.2.1 res.2.2 := by
  intro res s
  rcases hinv with ⟨⟨ns, hperm, hlen, hxs⟩, ⟨hbl0, hbl6, hblog, hbps0, hbps, hbz⟩⟩
  have hez1 : ez ≤ 1 / 1000 := le_trans hez_hi (by rw [SR_val]; norm_num)
  have hebd1 : ebd ≤ 1 / 1000 := le_trans hebd_hi (by rw [SR_val]; norm_num)
  have hm := marchTopList_aux σ ez hσ1 hez0 hez1 xs ns 0 0 0 0 [] [] hlen hxs (by simp) rfl
  dsimp only at hm
  rcases hm with ⟨hm_r, hm_dr, ns', hperm', hns'len, hns'ok⟩
  rw [List.append_nil] at hperm'
  have hxs_len : xs.length = 16 := by rw [hlen, hperm.length_eq, nsList_length]
  rw [toC_zero, zero_add, hxs_len, nsList_sum_eq 16 c _ hperm] at hm_r
  rw [toC_zero, zero_add, hxs_len, nsList_sum_eq 16 c _ hperm] at hm_dr
  set B_nat : ℕ := 128 + (2 * c + 1)
  have hB33 : 33 ≤ B_nat := by dsimp [B_nat]; omega
  have hB135 : B_nat ≤ 135 := by dsimp [B_nat]; omega
  have hB_cast : (B_nat : ℤ) = 128 + (2 * (c : ℤ) + 1) := by dsimp [B_nat]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this
  have hq3 : ‖(s - 1)⁻¹‖ ≤ 3 := by
    rw [norm_inv, inv_eq_one_div]
    have him : 40 ≤ ‖s - 1‖ := by have := Complex.im_le_norm (s - 1); simp [s] at this; linarith
    exact le_trans (one_div_le_one_div_of_le (by norm_num) him) (by norm_num)
  have h40_toR : toR (40 * S) = 40 := by unfold toR; rw [SR_val]; unfold S; norm_num
  have heb := evalEm4Bdry_approx (B_nat := B_nat) (lB := bd.logn) (sig := sig) (t := 40 * S)
    (br := bd.zr) (bi := bd.zi) (s := s) (q_ub := 3) (ebd := ebd)
    hB33 hB135 (by simpa [s] using hsig) (by simpa [s] using h40_toR)
    (by simp [s]; exact hσ1) (by simp [s]; exact hσ2) (by simp [s]) (by simp [s])
    hs1 hq3 (by norm_num) le_rfl hbl0 hbl6 hblog hebd0 hebd_hi hbz
  dsimp only at heb
  have hbd_mag : (B_nat : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ B_nat by omega)) (by linarith)
  have hbd_step := (topCur_step_approx (t := bd) (n := B_nat) (σ := σ) (mag := 1) (ez := ebd)
    (by omega) hσ1 hbd_mag le_rfl hebd0 hebd1 hbl0 hbl6 hblog hbps0 hbps hbz).2
  have hbd_step' : ‖toC ((bd.zr * bd.ps) / S) ((bd.zi * bd.ps) / S) -
      ((B_nat : ℂ) ^ (-(((σ + 1 / 20 : ℝ) : ℂ) + (40 : ℂ) * I)))‖ ≤ ebd + 4 / SR := by
    have h4 : ebd + 1 * (1 / SR) + 3 / SR = ebd + 4 / SR := by ring
    linarith
  have hM_err0 : (16 : ℝ) * ez ≤ 1 / 100000 := by
    have h1 : (16 : ℝ) * ez ≤ 16 * (270000 / SR) := by linarith
    exact le_trans h1 (by rw [SR_val]; norm_num)
  have hM_err1 : (16 : ℝ) * (6 * ez + 205 / SR) ≤ 3 / 100000 := by
    have h1 : (16 : ℝ) * (6 * ez + 205 / SR) ≤ 16 * (6 * (270000 / SR) + 205 / SR) := by linarith
    exact le_trans h1 (by rw [SR_val]; norm_num)
  have hB16 : 8 * 16 + (2 * c + 1) = B_nat := by dsimp [B_nat]
  refine ⟨?_, ?_, ?_⟩
  · have hsplit : toC res.1.r res.1.i - H_em4_main (2 * c + 1) 16 s =
        (toC (marchTopList xs 0 0 0 0 []).1.r (marchTopList xs 0 0 0 0 []).1.i -
          ∑ j ∈ Finset.range 16, (((8 * j + (2 * c + 1) : ℕ) : ℂ) ^ (-s))) +
        (toC (evalEm4Bdry (B_nat : ℤ) bd.logn sig (40 * S) bd.zr bd.zi).r
          (evalEm4Bdry (B_nat : ℤ) bd.logn sig (40 * S) bd.zr bd.zi).i -
          (((B_nat : ℂ) ^ (1 - s)) / (8 * (s - 1)) + (1 / 2 : ℂ) * ((B_nat : ℂ) ^ (-s)) +
            ((8 : ℂ) * s / 12) * ((B_nat : ℂ) ^ (-s - 1)) -
            ((512 : ℂ) * s * (s + 1) * (s + 2) / 720) * ((B_nat : ℂ) ^ (-s - 3)))) := by
      dsimp [res, stepTopClass, H_em4_main]; rw [← hB_cast, hB16, toC_add]; ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    dsimp only [s] at heb ⊢
    rw [show ((16 : ℕ) : ℝ) = (16 : ℝ) by norm_num] at hm_r
    linarith [hm_r, heb.1, hM_err0]
  · have hsplit : toC res.1.dr res.1.di - H_em4_main_d1 (2 * c + 1) 16 s =
        (toC (marchTopList xs 0 0 0 0 []).1.dr (marchTopList xs 0 0 0 0 []).1.di -
          ∑ j ∈ Finset.range 16, (-(Real.log (8 * j + (2 * c + 1) : ℕ) : ℂ)) * (((8 * j + (2 * c + 1) : ℕ) : ℂ) ^ (-s))) +
        (toC (evalEm4Bdry (B_nat : ℤ) bd.logn sig (40 * S) bd.zr bd.zi).dr
          (evalEm4Bdry (B_nat : ℤ) bd.logn sig (40 * S) bd.zr bd.zi).di -
          ((((B_nat : ℂ) ^ (1 - s)) / 8) * (-(Real.log (B_nat : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) +
            (1 / 2 : ℂ) * (-(Real.log (B_nat : ℝ) : ℂ)) * ((B_nat : ℂ) ^ (-s)) +
            ((2 / 3 : ℂ) * (1 - s * (Real.log (B_nat : ℝ) : ℂ))) * ((B_nat : ℂ) ^ (-s - 1)) -
            ((32 / 45 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - (Real.log (B_nat : ℝ) : ℂ) * (s * (s + 1) * (s + 2)))) *
              ((B_nat : ℂ) ^ (-s - 3)))) := by
      dsimp [res, stepTopClass, H_em4_main_d1]; rw [← hB_cast, hB16, toC_add]; ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    dsimp only [s] at heb ⊢
    rw [show ((16 : ℕ) : ℝ) = (16 : ℝ) by norm_num] at hm_dr
    linarith [hm_dr, heb.2, hM_err1]
  · exact ⟨⟨ns', hperm'.trans hperm, hns'len, hns'ok⟩, ⟨hbl0, hbl6, hblog, hbps0, hbps, hbd_step'⟩⟩

private lemma adjDirNat_iff (a b : Fin 8) :
    adjDirNat a.val b.val = true ↔ adjDir a b := by
  fin_cases a <;> fin_cases b <;> (unfold adjDirNat adjDir; decide)

private lemma dirStepNat_eq (a b : Fin 8) :
    dirStepNat a.val b.val = dirStep a b := by
  fin_cases a <;> fin_cases b <;> (unfold dirStepNat dirStep; decide)

private lemma checkAdjBlkGo_sound : ∀ (k m : ℕ), checkAdjBlkGo k m = true →
    ∀ s < k, adjDirNat ((m >>> (3 * s)) &&& 7) ((m >>> (3 * (s + 1))) &&& 7) = true
  | 0, _, _, _, hs => absurd hs (Nat.not_lt_zero _)
  | k + 1, m, h, s, hs => by
    unfold checkAdjBlkGo at h
    rw [Bool.and_eq_true] at h
    cases s with
    | zero => simpa using h.1
    | succ s' =>
      have h1 := checkAdjBlkGo_sound k (m >>> 3) h.2 s' (by omega)
      have e1 : (m >>> 3) >>> (3 * s') = m >>> (3 * (s' + 1)) := by
        rw [← Nat.shiftRight_add]; congr 1; omega
      have e2 : (m >>> 3) >>> (3 * (s' + 1)) = m >>> (3 * (s' + 1 + 1)) := by
        rw [← Nat.shiftRight_add]; congr 1; omega
      rwa [e1, e2] at h1

private lemma sumStepBlkGo_eq : ∀ (k m : ℕ) (acc : ℤ),
    sumStepBlkGo k m acc = acc + ∑ s ∈ Finset.range k,
      dirStepNat ((m >>> (3 * s)) &&& 7) ((m >>> (3 * (s + 1))) &&& 7)
  | 0, _, acc => by simp [sumStepBlkGo]
  | k + 1, m, acc => by
    unfold sumStepBlkGo
    rw [sumStepBlkGo_eq k (m >>> 3), Finset.sum_range_succ']
    have hshift : ∀ s : ℕ, ((m >>> 3) >>> (3 * s)) = m >>> (3 * (s + 1)) := fun s => by
      rw [← Nat.shiftRight_add]; congr 1; omega
    have hsum : (∑ s ∈ Finset.range k, dirStepNat (((m >>> 3) >>> (3 * s)) &&& 7) (((m >>> 3) >>> (3 * (s + 1))) &&& 7)) =
        ∑ s ∈ Finset.range k, dirStepNat ((m >>> (3 * (s + 1))) &&& 7) ((m >>> (3 * (s + 1 + 1))) &&& 7) :=
      Finset.sum_congr rfl fun s _ => by rw [hshift s, hshift (s + 1)]
    rw [hsum]; simp only [Nat.mul_zero, Nat.shiftRight_zero]; ring

private lemma checkAdjLeftBlksGo_sound (kf : ℕ) : ∀ (B : ℕ), B ≤ 42 → checkAdjLeftBlksGo kf B = true →
    ∀ j : ℕ, j + 1 < 32 * B → adjDirNat (leftDirNat kf j) (leftDirNat kf (j + 1)) = true
  | 0, _, _, _, hj => by omega
  | b + 1, hb42, h, j, hj => by
    unfold checkAdjLeftBlksGo at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hblk, hcross⟩, hrest⟩
    by_cases hlt : j + 1 < 32 * b
    · exact checkAdjLeftBlksGo_sound kf b (by omega) hrest j hlt
    · by_cases heq : j + 1 = 32 * b
      · -- crossing between block b - 1 and block b
        have hbpos : 0 < b := by omega
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        unfold checkAdjLeftBlksGo at hrest
        dsimp only at hrest
        simp only [Bool.and_eq_true] at hrest
        have hc := hrest.1.2
        rw [if_pos (by omega)] at hc
        have hj_eq : j = 32 * b' + 31 := by omega
        have hj1_eq : j + 1 = 32 * b' + 32 := by omega
        rw [hj1_eq, hj_eq]
        exact hc
      · -- inside block b: 32 * b ≤ j and j + 1 < 32 * (b + 1)
        set s := j - 32 * b
        have hs31 : s < 31 := by dsimp [s]; omega
        have h1 := checkAdjBlkGo_sound 31 (leftMaskAt kf b) hblk s hs31
        have he1 : leftDirNat kf j = ((leftMaskAt kf b) >>> (3 * s)) &&& 7 := by
          unfold leftDirNat; rw [show j / 32 = b by omega, show j % 32 = s by dsimp [s]; omega]
        have he2 : leftDirNat kf (j + 1) = ((leftMaskAt kf b) >>> (3 * (s + 1))) &&& 7 := by
          unfold leftDirNat; rw [show (j + 1) / 32 = b by omega, show (j + 1) % 32 = s + 1 by dsimp [s]; omega]
        rwa [he1, he2]

private lemma sumStepLeftBlksGo_eq (kf : ℕ) : ∀ (B : ℕ), 0 < B → B ≤ 42 → ∀ acc : ℤ,
    sumStepLeftBlksGo kf B acc = acc +
      (∑ j ∈ Finset.range (32 * B - 1), dirStepNat (leftDirNat kf j) (leftDirNat kf (j + 1))) +
      (if B < 42 then dirStepNat (leftDirNat kf (32 * B - 1)) (leftDirNat kf (32 * B)) else 0)
  | 0, h0, _, _ => absurd h0 (Nat.lt_irrefl _)
  | 1, _, _, acc => by
    unfold sumStepLeftBlksGo; dsimp only
    rw [if_pos (by omega), sumStepBlkGo_eq]
    have hsum : (∑ s ∈ Finset.range 31, dirStepNat ((leftMaskAt kf 0 >>> (3 * s)) &&& 7) ((leftMaskAt kf 0 >>> (3 * (s + 1))) &&& 7)) =
        ∑ j ∈ Finset.range 31, dirStepNat (leftDirNat kf j) (leftDirNat kf (j + 1)) :=
      Finset.sum_congr rfl fun s hs => by
        have hs31 : s < 31 := Finset.mem_range.mp hs
        unfold leftDirNat
        rw [show s / 32 = 0 by omega, show s % 32 = s by omega,
            show (s + 1) / 32 = 0 by omega, show (s + 1) % 32 = s + 1 by omega]
    rw [hsum]; unfold sumStepLeftBlksGo; simp
  | b + 2, _, hb42, acc => by
    have hih := sumStepLeftBlksGo_eq kf (b + 1) (by omega) (by omega)
    unfold sumStepLeftBlksGo; dsimp only
    rw [hih, if_pos (by omega : b + 1 < 42)]
    rw [sumStepBlkGo_eq, zero_add]
    have hblk_sum : (∑ s ∈ Finset.range 31, dirStepNat ((leftMaskAt kf (b + 1) >>> (3 * s)) &&& 7) ((leftMaskAt kf (b + 1) >>> (3 * (s + 1))) &&& 7)) =
        ∑ s ∈ Finset.range 31, dirStepNat (leftDirNat kf (32 * (b + 1) + s)) (leftDirNat kf (32 * (b + 1) + s + 1)) :=
      Finset.sum_congr rfl fun s hs => by
        have hs31 : s < 31 := Finset.mem_range.mp hs
        unfold leftDirNat
        rw [show (32 * (b + 1) + s) / 32 = b + 1 by omega, show (32 * (b + 1) + s) % 32 = s by omega,
            show (32 * (b + 1) + s + 1) / 32 = b + 1 by omega, show (32 * (b + 1) + s + 1) % 32 = s + 1 by omega]
    rw [hblk_sum]
    have hrange : (∑ j ∈ Finset.range (32 * (b + 2) - 1), dirStepNat (leftDirNat kf j) (leftDirNat kf (j + 1))) =
        (∑ j ∈ Finset.range (32 * (b + 1) - 1), dirStepNat (leftDirNat kf j) (leftDirNat kf (j + 1))) +
        dirStepNat (leftDirNat kf (32 * (b + 1) - 1)) (leftDirNat kf (32 * (b + 1))) +
        (∑ s ∈ Finset.range 31, dirStepNat (leftDirNat kf (32 * (b + 1) + s)) (leftDirNat kf (32 * (b + 1) + s + 1))) := by
      have h1 : 32 * (b + 2) - 1 = 32 * (b + 1) + 31 := by omega
      have h2 : 32 * (b + 1) = (32 * (b + 1) - 1) + 1 := by omega
      rw [h1, Finset.sum_range_add]
      conv_lhs => arg 1; rw [h2, Finset.sum_range_succ, ← h2]
    have hcross_eq : (if b + 1 + 1 < 42 then dirStepNat (leftDirNat kf (32 * (b + 1) + 31)) (leftDirNat kf (32 * (b + 1) + 32)) else 0) =
        (if b + 2 < 42 then dirStepNat (leftDirNat kf (32 * (b + 2) - 1)) (leftDirNat kf (32 * (b + 2))) else 0) := by
      have e1 : 32 * (b + 1) + 31 = 32 * (b + 2) - 1 := by omega
      have e2 : 32 * (b + 1) + 32 = 32 * (b + 2) := by omega
      rw [e1, e2]
    rw [hrange, hcross_eq]; ring

private lemma checkAdjTopGo_sound (kf : ℕ) : ∀ (n : ℕ), checkAdjTopGo kf n = true →
    ∀ i < n, adjDirNat (topDirNat kf i) (topDirNat kf (i + 1)) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    unfold checkAdjTopGo at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact checkAdjTopGo_sound kf n h.2 i hlt
    · exact h.1

private lemma sumStepTopGo_eq (kf : ℕ) : ∀ (n : ℕ) (acc : ℤ),
    sumStepTopGo kf n acc = acc + ∑ i ∈ Finset.range n, dirStepNat (topDirNat kf i) (topDirNat kf (i + 1))
  | 0, acc => by simp [sumStepTopGo]
  | n + 1, acc => by
    unfold sumStepTopGo
    rw [sumStepTopGo_eq kf n, Finset.sum_range_succ]; ring

-- Stitch all 24 vertical chunks together across [0, 40] (blocks 0..41, steps 0..1343)

private noncomputable def m_em4 (k : Fin 4) (M : ℕ) (s : ℂ) : ℂ := match k with
  | 0 => H_em4_main 1 M s + H_em4_main 3 M s + H_em4_main 5 M s + H_em4_main 7 M s
  | 1 => H_em4_main 1 M s - H_em4_main 3 M s + H_em4_main 5 M s - H_em4_main 7 M s
  | 2 => H_em4_main 1 M s - H_em4_main 3 M s - H_em4_main 5 M s + H_em4_main 7 M s
  | 3 => H_em4_main 1 M s + H_em4_main 3 M s - H_em4_main 5 M s - H_em4_main 7 M s

private noncomputable def m_em4_d1 (k : Fin 4) (M : ℕ) (s : ℂ) : ℂ := match k with
  | 0 => H_em4_main_d1 1 M s + H_em4_main_d1 3 M s + H_em4_main_d1 5 M s + H_em4_main_d1 7 M s
  | 1 => H_em4_main_d1 1 M s - H_em4_main_d1 3 M s + H_em4_main_d1 5 M s - H_em4_main_d1 7 M s
  | 2 => H_em4_main_d1 1 M s - H_em4_main_d1 3 M s - H_em4_main_d1 5 M s + H_em4_main_d1 7 M s
  | 3 => H_em4_main_d1 1 M s + H_em4_main_d1 3 M s - H_em4_main_d1 5 M s - H_em4_main_d1 7 M s

private class SoundEnv where
  L_func : Fin 4 → ℂ → ℂ
  g0_func : ℂ → ℂ
  g0_func_differentiableAt : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ g0_func s
  L_func_differentiableAt : ∀ {k : Fin 4}, k ≠ 0 → ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ (L_func k) s
  L_func0_differentiableAt : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → DifferentiableAt ℂ (L_func 0) s
  g0_func_eq : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → g0_func s = ((s - 1) / (s + 1)) * L_func 0 s
  g0_func_conj : ∀ {s : ℂ}, 0 < s.re → g0_func (starRingEnd ℂ s) = starRingEnd ℂ (g0_func s)
  L_func_conj : ∀ (k : Fin 4), k ≠ 0 → ∀ {s : ℂ}, 0 < s.re → L_func k (starRingEnd ℂ s) = starRingEnd ℂ (L_func k s)
  g0_func_two_re_pos : ∀ y : ℝ, 0 < (g0_func ((2 : ℂ) + (y : ℂ) * I)).re
  L_func_two_re_pos : ∀ (k : Fin 4), k ≠ 0 → ∀ y : ℝ, 0 < (L_func k ((2 : ℂ) + (y : ℂ) * I)).re
  norm_deriv2_g0_le_z1 : ∀ {s : ℂ}, 13 / 20 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 12 → s ≠ 1 → ‖deriv (deriv g0_func) s‖ ≤ 65
  norm_deriv2_g0_le_z2 : ∀ {s : ℂ}, 13 / 20 ≤ s.re → s.re ≤ 2 → 12 ≤ |s.im| → |s.im| ≤ 40 → ‖deriv (deriv g0_func) s‖ ≤ 66
  norm_deriv2_L_le_z1 : ∀ {k : Fin 4}, k ≠ 0 → ∀ {s : ℂ}, 13 / 20 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 12 → s ≠ 1 → ‖deriv (deriv (L_func k)) s‖ ≤ 26
  norm_deriv2_L_le_z2 : ∀ {k : Fin 4}, k ≠ 0 → ∀ {s : ℂ}, 13 / 20 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 40 → s ≠ 1 → ‖deriv (deriv (L_func k)) s‖ ≤ 60
  L_func0_coarse_bounds : ∀ {s : ℂ}, 13 / 20 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 40 → s ≠ 1 → ‖(s - 1)⁻¹‖ ≤ 3 →
    ‖L_func 0 s‖ ≤ 200 ∧ ‖deriv (L_func 0) s‖ ≤ 2000
  deriv_L_func0_div_eq : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → g0_func s ≠ 0 →
    deriv (L_func 0) s / L_func 0 s = deriv g0_func s / g0_func s - 2 / (s ^ 2 - 1)
  sum_norm_H_em4_rem_4 : ∀ {s : ℂ}, 13 / 20 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 4 → s ≠ 1 →
    ∀ k : Fin 4, ‖L_func k s - m_em4 k 4 s‖ ≤ 19 / 10000 ∧ ‖deriv (L_func k) s - m_em4_d1 k 4 s‖ ≤ 90 / 10000
  sum_norm_H_em4_rem_8 : ∀ {s : ℂ}, 13 / 20 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 12 → s ≠ 1 →
    ∀ k : Fin 4, ‖L_func k s - m_em4 k 8 s‖ ≤ 48 / 10000 ∧ ‖deriv (L_func k) s - m_em4_d1 k 8 s‖ ≤ 231 / 10000
  sum_norm_H_em4_rem_12 : ∀ {s : ℂ}, 13 / 20 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 20 → s ≠ 1 →
    ∀ k : Fin 4, ‖L_func k s - m_em4 k 12 s‖ ≤ 76 / 10000 ∧ ‖deriv (L_func k) s - m_em4_d1 k 12 s‖ ≤ 390 / 10000
  sum_norm_H_em4_rem_16 : ∀ {s : ℂ}, 13 / 20 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 40 → s ≠ 1 →
    ∀ k : Fin 4, ‖L_func k s - m_em4 k 16 s‖ ≤ 405 / 10000 ∧ ‖deriv (L_func k) s - m_em4_d1 k 16 s‖ ≤ 2155 / 10000

section ParamSound

variable [hSoundEnv : SoundEnv]
include hSoundEnv
open SoundEnv

lemma toG0_approx {sig t lr li ldr ldi : ℤ} {s : ℂ} {e0 e1 : ℝ}
    (hsig : toR sig = s.re) (ht : toR t = s.im)
    (hre1 : 13 / 20 ≤ s.re) (hs1 : s ≠ 1)
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (he0_le1 : e0 ≤ 1) (he1_le1 : e1 ≤ 1)
    (hL : ‖toC lr li - L_func 0 s‖ ≤ e0)
    (hLd : ‖toC ldr ldi - deriv (L_func 0) s‖ ≤ e1)
    (hL_bd : ‖L_func 0 s‖ ≤ 200) (hLd_bd : ‖deriv (L_func 0) s‖ ≤ 2000) :
    let g := toG0 sig t lr li ldr ldi
    ‖toC g.r g.i - g0_func s‖ ≤ e0 + 1 / 100000 ∧
    ‖toC g.dr g.di - deriv g0_func s‖ ≤ e0 + e1 + 1 / 100000 := by
  intro g
  have hs_eq : toC sig t = s := by apply Complex.ext <;> simp [toC, hsig, ht]
  have hsp1_ne : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hsm1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsp1_toC : toC (sig + S) t = s + 1 := by
    have : toC (sig + S) t = toC sig t + toC S 0 := by rw [← toC_add]; simp
    rw [this, hs_eq, toC_one]
  have hsm1_toC : toC (sig - S) t = s - 1 := by
    have : toC (sig - S) t = toC sig t - toC S 0 := by rw [← toC_sub]; simp
    rw [this, hs_eq, toC_one]
  have hden_pos : 0 < (sig + S) * (sig + S) + t * t := by
    by_contra hle; push Not at hle
    have h0 : sig + S = 0 ∧ t = 0 := ⟨by nlinarith [mul_self_nonneg (sig + S), mul_self_nonneg t],
      by nlinarith [mul_self_nonneg (sig + S), mul_self_nonneg t]⟩
    have : s + 1 = 0 := by rw [← hsp1_toC, h0.1, h0.2, toC_zero]
    exact hsp1_ne this
  have hq_norm : ‖(s - 1) / (s + 1)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hsp1_ne)]
    have hsq : ‖s - 1‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      nlinarith
    nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
  have hp1_norm : ‖(s + 1)⁻¹‖ ≤ 20 / 33 := by
    rw [norm_inv, inv_eq_one_div]
    have hre_ge : 33 / 20 ≤ ‖s + 1‖ := by
      have := Complex.re_le_norm (s + 1); simp at this; linarith
    exact le_trans (one_div_le_one_div_of_le (by norm_num) hre_ge) (by norm_num)
  have hqp_norm : ‖(2 : ℂ) / (s + 1) ^ 2‖ ≤ 1 := by
    rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, div_eq_mul_inv, ← inv_pow, ← norm_inv]
    have : 2 * ‖(s + 1)⁻¹‖ ^ 2 ≤ 2 * (20 / 33 : ℝ) ^ 2 := by gcongr
    linarith [show (2 : ℝ) * (20 / 33 : ℝ) ^ 2 ≤ 1 by norm_num]
  set qr := cdivR (sig - S) t (sig + S) t; set qi := cdivI (sig - S) t (sig + S) t
  set p1r := cdivR S 0 (sig + S) t; set p1i := cdivI S 0 (sig + S) t
  set qpr := 2 * cmulR p1r p1i p1r p1i; set qpi := 2 * cmulI p1r p1i p1r p1i
  have hqr_err : ‖toC qr qi - (s - 1) / (s + 1)‖ ≤ 2 / SR := by
    have h1 := norm_toC_cdiv_sub_le (sig - S) t (sig + S) t hden_pos
    rwa [hsm1_toC, hsp1_toC] at h1
  have hp1_err : ‖toC p1r p1i - (s + 1)⁻¹‖ ≤ 2 / SR := by
    have h1 := norm_toC_cdiv_sub_le S 0 (sig + S) t hden_pos
    rwa [toC_one, hsp1_toC, one_div] at h1
  have hSR_pos : (0 : ℝ) < SR := SR_pos
  have hSR : (1 : ℝ) / SR = 1 / 1000000000000 := by rw [SR_val]
  have hqp_err : ‖toC qpr qpi - (2 : ℂ) / (s + 1) ^ 2‖ ≤ 10 / SR := by
    have h1 := norm_cmul_approx' hp1_err hp1_err
    have heq : toC qpr qpi = (2 : ℂ) * toC (cmulR p1r p1i p1r p1i) (cmulI p1r p1i p1r p1i) := by
      dsimp [qpr, qpi]; apply Complex.ext <;> simp [toC, toR, mul_div_assoc]
    have heq2 : (2 : ℂ) / (s + 1) ^ 2 = (2 : ℂ) * ((s + 1)⁻¹ * (s + 1)⁻¹) := by field_simp [hsp1_ne]
    rw [heq, heq2, ← mul_sub, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h2 : (2 / SR) * ‖(s + 1)⁻¹‖ + ‖(s + 1)⁻¹‖ * (2 / SR) + (2 / SR) * (2 / SR) + 2 / SR ≤ 5 / SR := by
      have : (2 / SR) * ‖(s + 1)⁻¹‖ ≤ (2 / SR) * (20 / 33) := by gcongr
      rw [SR_val] at this ⊢; linarith
    have h3 : ‖toC (cmulR p1r p1i p1r p1i) (cmulI p1r p1i p1r p1i) - (s + 1)⁻¹ * (s + 1)⁻¹‖ ≤ 5 / SR :=
      le_trans h1 h2
    have h10 : (2 : ℝ) * (5 / SR) = 10 / SR := by ring
    linarith
  have hg0_eq : g0_func s = ((s - 1) / (s + 1)) * L_func 0 s :=
    g0_func_eq (by linarith) hs1
  have hdg0_eq : deriv g0_func s = ((2 : ℂ) / (s + 1) ^ 2) * L_func 0 s + ((s - 1) / (s + 1)) * deriv (L_func 0) s := by
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
    have hev : g0_func =ᶠ[nhds s] fun z : ℂ => ((z - 1) / (z + 1)) * L_func 0 z := by
      filter_upwards [hopen.mem_nhds ⟨by linarith, hs1⟩] with z hz
      exact g0_func_eq hz.1 hz.2
    have hq_d : HasDerivAt (fun z : ℂ => (z - 1) / (z + 1)) ((2 : ℂ) / (s + 1) ^ 2) s :=
      (((hasDerivAt_id s).sub_const (1 : ℂ)).div ((hasDerivAt_id s).add_const (1 : ℂ)) hsp1_ne).congr_deriv
        (by dsimp only [id_eq]; field_simp [hsp1_ne]; ring)
    have hL_d : HasDerivAt (L_func 0) (deriv (L_func 0) s) s :=
      (L_func0_differentiableAt (by linarith) hs1).hasDerivAt
    exact ((hq_d.mul hL_d).congr_of_eventuallyEq hev).deriv
  constructor
  · rw [hg0_eq]
    have hm := norm_cmul_approx' hqr_err hL
    have h1 : ‖(s - 1) / (s + 1)‖ * e0 ≤ e0 := by nlinarith [hq_norm]
    have h2 : (2 / SR) * ‖L_func 0 s‖ ≤ (2 / SR) * 200 := by gcongr
    have h3 : (2 / SR) * e0 ≤ 2 / SR := by nlinarith [show (0 : ℝ) ≤ 2 / SR by positivity]
    dsimp [g, toG0]
    linarith [hm, h1, h2, h3, show (2 : ℝ) / SR * 200 + 2 / SR + 2 / SR ≤ 1 / 100000 by rw [SR_val]; norm_num]
  · rw [hdg0_eq]
    have hm1 := norm_cmul_approx' hqp_err hL
    have hm2 := norm_cmul_approx' hqr_err hLd
    have ha1 : ‖(2 : ℂ) / (s + 1) ^ 2‖ * e0 ≤ e0 := by nlinarith [hqp_norm]
    have ha2 : (10 / SR) * ‖L_func 0 s‖ ≤ (10 / SR) * 200 := by gcongr
    have ha3 : (10 / SR) * e0 ≤ 10 / SR := by nlinarith [show (0 : ℝ) ≤ 10 / SR by positivity]
    have hb1 : ‖(s - 1) / (s + 1)‖ * e1 ≤ e1 := by nlinarith [hq_norm]
    have hb2 : (2 / SR) * ‖deriv (L_func 0) s‖ ≤ (2 / SR) * 2000 := by gcongr
    have hb3 : (2 / SR) * e1 ≤ 2 / SR := by nlinarith [show (0 : ℝ) ≤ 2 / SR by positivity]
    have hsplit : toC g.dr g.di - (((2 : ℂ) / (s + 1) ^ 2) * L_func 0 s + ((s - 1) / (s + 1)) * deriv (L_func 0) s) =
        (toC (cmulR qpr qpi lr li) (cmulI qpr qpi lr li) - ((2 : ℂ) / (s + 1) ^ 2) * L_func 0 s) +
        (toC (cmulR qr qi ldr ldi) (cmulI qr qi ldr ldi) - ((s - 1) / (s + 1)) * deriv (L_func 0) s) := by
      dsimp [g, toG0]; rw [toC_add]; ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    linarith [hm1, hm2, ha1, ha2, ha3, hb1, hb2, hb3,
      show (10 : ℝ) / SR * 200 + 10 / SR + 2 / SR + (2 / SR) * 2000 + 2 / SR + 2 / SR ≤ 1 / 100000 by
        rw [SR_val]; norm_num]

-- ### 4. Direction Dot-Product, `checkVertFunc`, and `checkTopFunc` Soundness

private lemma combine_4classes_err {M : ℕ} {s : ℂ} {h0 h1 h2 h3 : H4} {r0 r1 : ℝ}
    (hh0 : ‖toC h0.r h0.i - H_em4_main 1 M s‖ ≤ 6 / 100000 ∧ ‖toC h0.dr h0.di - H_em4_main_d1 1 M s‖ ≤ 33 / 100000)
    (hh1 : ‖toC h1.r h1.i - H_em4_main 3 M s‖ ≤ 6 / 100000 ∧ ‖toC h1.dr h1.di - H_em4_main_d1 3 M s‖ ≤ 33 / 100000)
    (hh2 : ‖toC h2.r h2.i - H_em4_main 5 M s‖ ≤ 6 / 100000 ∧ ‖toC h2.dr h2.di - H_em4_main_d1 5 M s‖ ≤ 33 / 100000)
    (hh3 : ‖toC h3.r h3.i - H_em4_main 7 M s‖ ≤ 6 / 100000 ∧ ‖toC h3.dr h3.di - H_em4_main_d1 7 M s‖ ≤ 33 / 100000)
    (hrem0 : ∀ k : Fin 4, ‖L_func k s - m_em4 k M s‖ ≤ r0)
    (hrem1 : ∀ k : Fin 4, ‖deriv (L_func k) s - m_em4_d1 k M s‖ ≤ r1) :
    (‖toC (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i) - L_func 0 s‖ ≤ 24 / 100000 + r0 ∧
     ‖toC (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di) - deriv (L_func 0) s‖ ≤ 132 / 100000 + r1) ∧
    (‖toC (h0.r - h1.r + h2.r - h3.r) (h0.i - h1.i + h2.i - h3.i) - L_func 1 s‖ ≤ 24 / 100000 + r0 ∧
     ‖toC (h0.dr - h1.dr + h2.dr - h3.dr) (h0.di - h1.di + h2.di - h3.di) - deriv (L_func 1) s‖ ≤ 132 / 100000 + r1) ∧
    (‖toC (h0.r - h1.r - h2.r + h3.r) (h0.i - h1.i - h2.i + h3.i) - L_func 2 s‖ ≤ 24 / 100000 + r0 ∧
     ‖toC (h0.dr - h1.dr - h2.dr + h3.dr) (h0.di - h1.di - h2.di + h3.di) - deriv (L_func 2) s‖ ≤ 132 / 100000 + r1) ∧
    (‖toC (h0.r + h1.r - h2.r - h3.r) (h0.i + h1.i - h2.i - h3.i) - L_func 3 s‖ ≤ 24 / 100000 + r0 ∧
     ‖toC (h0.dr + h1.dr - h2.dr - h3.dr) (h0.di + h1.di - h2.di - h3.di) - deriv (L_func 3) s‖ ≤ 132 / 100000 + r1) := by
  have hcomb : ∀ (s1 s2 s3 : ℤ) (_ : s1 = 1 ∨ s1 = -1) (_ : s2 = 1 ∨ s2 = -1) (_ : s3 = 1 ∨ s3 = -1)
      (a0 a1 a2 a3 b0 b1 b2 b3 Lval : ℂ) (ea eb : ℝ),
      ‖a0 - b0‖ ≤ ea → ‖a1 - b1‖ ≤ ea → ‖a2 - b2‖ ≤ ea → ‖a3 - b3‖ ≤ ea →
      ‖Lval - (b0 + (s1 : ℂ) * b1 + (s2 : ℂ) * b2 + (s3 : ℂ) * b3)‖ ≤ eb →
      ‖(a0 + (s1 : ℂ) * a1 + (s2 : ℂ) * a2 + (s3 : ℂ) * a3) - Lval‖ ≤ 4 * ea + eb := by
    intro s1 s2 s3 hs1_a hs2_a hs3_a a0 a1 a2 a3 b0 b1 b2 b3 Lval ea eb ha0 ha1 ha2 ha3 hL
    have hns : ∀ u : ℤ, (u = 1 ∨ u = -1) → ‖(u : ℂ)‖ = 1 := fun u hu => by rcases hu with rfl | rfl <;> simp
    have hsp : (a0 + (s1 : ℂ) * a1 + (s2 : ℂ) * a2 + (s3 : ℂ) * a3) - Lval =
        ((a0 - b0) + (s1 : ℂ) * (a1 - b1) + (s2 : ℂ) * (a2 - b2) + (s3 : ℂ) * (a3 - b3)) -
        (Lval - (b0 + (s1 : ℂ) * b1 + (s2 : ℂ) * b2 + (s3 : ℂ) * b3)) := by ring
    rw [hsp]
    refine le_trans (norm_sub_le _ _) ?_
    have h1 := norm_add4_le' (a0 - b0) ((s1 : ℂ) * (a1 - b1)) ((s2 : ℂ) * (a2 - b2)) ((s3 : ℂ) * (a3 - b3))
    simp only [norm_mul, hns s1 hs1_a, hns s2 hs2_a, hns s3 hs3_a, one_mul] at h1
    linarith
  have h0_eq : ∀ a0 a1 a2 a3 : ℂ, a0 + a1 + a2 + a3 = a0 + (1 : ℤ) * a1 + (1 : ℤ) * a2 + (1 : ℤ) * a3 := by intros; push_cast; ring
  have h1_eq : ∀ a0 a1 a2 a3 : ℂ, a0 - a1 + a2 - a3 = a0 + (-1 : ℤ) * a1 + (1 : ℤ) * a2 + (-1 : ℤ) * a3 := by intros; push_cast; ring
  have h2_eq : ∀ a0 a1 a2 a3 : ℂ, a0 - a1 - a2 + a3 = a0 + (-1 : ℤ) * a1 + (-1 : ℤ) * a2 + (1 : ℤ) * a3 := by intros; push_cast; ring
  have h3_eq : ∀ a0 a1 a2 a3 : ℂ, a0 + a1 - a2 - a3 = a0 + (1 : ℤ) * a1 + (-1 : ℤ) * a2 + (-1 : ℤ) * a3 := by intros; push_cast; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [toC_add]; rw [h0_eq]; refine le_trans (hcomb 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) _ _ _ _ _ _ _ _ _ (6/100000) r0 hh0.1 hh1.1 hh2.1 hh3.1 (by simpa [m_em4, h0_eq] using hrem0 0)) (by norm_num)
  · simp only [toC_add]; rw [h0_eq]; refine le_trans (hcomb 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) _ _ _ _ _ _ _ _ _ (33/100000) r1 hh0.2 hh1.2 hh2.2 hh3.2 (by simpa [m_em4_d1, h0_eq] using hrem1 0)) (by norm_num)
  · simp only [toC_add, toC_sub]; rw [h1_eq]; refine le_trans (hcomb (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) _ _ _ _ _ _ _ _ _ (6/100000) r0 hh0.1 hh1.1 hh2.1 hh3.1 (by simpa [m_em4, h1_eq] using hrem0 1)) (by norm_num)
  · simp only [toC_add, toC_sub]; rw [h1_eq]; refine le_trans (hcomb (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) _ _ _ _ _ _ _ _ _ (33/100000) r1 hh0.2 hh1.2 hh2.2 hh3.2 (by simpa [m_em4_d1, h1_eq] using hrem1 1)) (by norm_num)
  · simp only [toC_add, toC_sub]; rw [h2_eq]; refine le_trans (hcomb (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) _ _ _ _ _ _ _ _ _ (6/100000) r0 hh0.1 hh1.1 hh2.1 hh3.1 (by simpa [m_em4, h2_eq] using hrem0 2)) (by norm_num)
  · simp only [toC_add, toC_sub]; rw [h2_eq]; refine le_trans (hcomb (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) _ _ _ _ _ _ _ _ _ (33/100000) r1 hh0.2 hh1.2 hh2.2 hh3.2 (by simpa [m_em4_d1, h2_eq] using hrem1 2)) (by norm_num)
  · simp only [toC_add, toC_sub]; rw [h3_eq]; refine le_trans (hcomb 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) _ _ _ _ _ _ _ _ _ (6/100000) r0 hh0.1 hh1.1 hh2.1 hh3.1 (by simpa [m_em4, h3_eq] using hrem0 3)) (by norm_num)
  · simp only [toC_add, toC_sub]; rw [h3_eq]; refine le_trans (hcomb 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) _ _ _ _ _ _ _ _ _ (33/100000) r1 hh0.2 hh1.2 hh2.2 hh3.2 (by simpa [m_em4_d1, h3_eq] using hrem1 3)) (by norm_num)

private noncomputable def vertIntegrand (t : ℝ) : ℝ :=
  ((39 / 50 : ℝ) ^ (13 / 20 : ℝ) *
    Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - t ^ 2)) /
    ‖((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I‖) *
  (∑ k : Fin 4, ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) /
    L_func k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖)

private lemma vertStep_integral_le {tm h : ℝ} {dt_den t_lo ih_m1 ih_p1 ih_0 c0r c1r c2r c3r : ℤ}
    {d0 d1 d2 d3 : Fin 8}
    (hdt_pos : 0 < dt_den)
    (hh_eq : h = 1 / (2 * (dt_den : ℝ)))
    (ha0_eq : tm - h = (t_lo : ℝ) / 128)
    (htloR_nn : 0 ≤ (t_lo : ℝ) / 128)
    (hok_m1 : checkInvHypot 7 20 t_lo 128 ih_m1 = true)
    (hok_p1 : checkInvHypot 33 20 t_lo 128 ih_p1 = true)
    (hok_0 : checkInvHypot 13 20 t_lo 128 ih_0 = true)
    (hsec0 : ∀ τ ∈ Set.Icc (tm - h) (tm + h), sectorPos d0 (g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)))
    (hsec1 : ∀ τ ∈ Set.Icc (tm - h) (tm + h), sectorPos d1 (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)))
    (hsec2 : ∀ τ ∈ Set.Icc (tm - h) (tm + h), sectorPos d2 (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)))
    (hsec3 : ∀ τ ∈ Set.Icc (tm - h) (tm + h), sectorPos d3 (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)))
    (hint0 : ∫ τ in (tm - h)..(tm + h), ‖deriv g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
        g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (1 / (dt_den : ℝ)) * toR c0r)
    (hint1 : ∫ τ in (tm - h)..(tm + h), ‖deriv (L_func 1) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
        L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (1 / (dt_den : ℝ)) * toR c1r)
    (hint2 : ∫ τ in (tm - h)..(tm + h), ‖deriv (L_func 2) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
        L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (1 / (dt_den : ℝ)) * toR c2r)
    (hint3 : ∫ τ in (tm - h)..(tm + h), ‖deriv (L_func 3) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
        L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (1 / (dt_den : ℝ)) * toR c3r) :
    let exp_u := expUbS t_lo 128
    let kmag_hi := (852 * ((exp_u * ih_0) / S)) / 1000 + 2
    let sum_ratio := c0r + c1r + c2r + c3r + 2 * ((ih_m1 * ih_p1) / S) + 2
    let vStep := (kmag_hi * sum_ratio) / (dt_den * S) + 1
    IntervalIntegrable vertIntegrand volume (tm - h) (tm + h) ∧
    (∫ τ in (tm - h)..(tm + h), vertIntegrand τ) ≤ toR vStep := by
  intro exp_u kmag_hi sum_ratio vStep
  have hdtR : (0 : ℝ) < (dt_den : ℝ) := by exact_mod_cast hdt_pos
  have hh0 : 0 ≤ h := by rw [hh_eq]; positivity
  have hle_ab : tm - h ≤ tm + h := by linarith
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let V : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1 ∧ g0_func z ≠ 0 ∧ L_func 1 z ≠ 0 ∧ L_func 2 z ≠ 0 ∧ L_func 3 z ≠ 0}
  have hV_open : IsOpen V := by
    have hopen_ne : ∀ {f : ℂ → ℂ}, ContinuousOn f {z : ℂ | 0 < z.re} → IsOpen {z : ℂ | 0 < z.re ∧ f z ≠ 0} := fun hf => by
      simpa [Set.inter_def, Set.mem_preimage] using hf.isOpen_inter_preimage hU_open (isOpen_ne (x := (0 : ℂ)))
    have h1 := ((((hopen_ne (f := g0_func) fun z hz => (g0_func_differentiableAt hz).continuousAt.continuousWithinAt).inter
      (hopen_ne (f := L_func 1) fun z hz => (L_func_differentiableAt (by decide) hz).continuousAt.continuousWithinAt)).inter
      (hopen_ne (f := L_func 2) fun z hz => (L_func_differentiableAt (by decide) hz).continuousAt.continuousWithinAt)).inter
      (hopen_ne (f := L_func 3) fun z hz => (L_func_differentiableAt (by decide) hz).continuousAt.continuousWithinAt)).inter
      (isOpen_ne (x := (1 : ℂ)))
    convert h1 using 1; ext z
    change (0 < z.re ∧ z ≠ 1 ∧ g0_func z ≠ 0 ∧ L_func 1 z ≠ 0 ∧ L_func 2 z ≠ 0 ∧ L_func 3 z ≠ 0) ↔
      ((((0 < z.re ∧ g0_func z ≠ 0) ∧ (0 < z.re ∧ L_func 1 z ≠ 0)) ∧
        (0 < z.re ∧ L_func 2 z ≠ 0)) ∧ (0 < z.re ∧ L_func 3 z ≠ 0)) ∧ z ≠ 1
    tauto
  have hmemV : ∀ τ ∈ Set.Icc (tm - h) (tm + h),
      ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I ∈ V := fun τ hτ =>
    ⟨by norm_num, fun hc => by have := congrArg Complex.re hc; norm_num at this,
     sectorPos_ne_zero (hsec0 τ hτ), sectorPos_ne_zero (hsec1 τ hτ),
     sectorPos_ne_zero (hsec2 τ hτ), sectorPos_ne_zero (hsec3 τ hτ)⟩
  have hg0_cont : ContinuousOn (fun τ : ℝ => ‖deriv g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
      g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖) (Set.Icc (tm - h) (tm + h)) := by
    have hd : DifferentiableOn ℂ g0_func V := fun z hz => (g0_func_differentiableAt hz.1).differentiableWithinAt
    exact (((hd.deriv hV_open).continuousOn.div hd.continuousOn fun z hz => hz.2.2.1).comp (by fun_prop) hmemV).norm
  have hLk_cont : ∀ k : Fin 4, ContinuousOn (fun τ : ℝ => ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
      L_func k (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖) (Set.Icc (tm - h) (tm + h)) := by
    intro k
    have hd : DifferentiableOn ℂ (L_func k) V := fun z hz => by
      fin_cases k
      · exact (L_func0_differentiableAt hz.1 hz.2.1).differentiableWithinAt
      · exact (L_func_differentiableAt (by decide) hz.1).differentiableWithinAt
      · exact (L_func_differentiableAt (by decide) hz.1).differentiableWithinAt
      · exact (L_func_differentiableAt (by decide) hz.1).differentiableWithinAt
    have hne : ∀ z ∈ V, L_func k z ≠ 0 := fun z hz => by
      fin_cases k
      · intro h0
        have hg := g0_func_eq hz.1 hz.2.1
        change L_func 0 z = 0 at h0
        rw [h0, mul_zero] at hg; exact hz.2.2.1 hg
      · exact hz.2.2.2.1
      · exact hz.2.2.2.2.1
      · exact hz.2.2.2.2.2
    exact (((hd.deriv hV_open).continuousOn.div hd.continuousOn hne).comp (by fun_prop) hmemV).norm
  have hker_cont : ContinuousOn (fun τ : ℝ => (39 / 50 : ℝ) ^ (13 / 20 : ℝ) *
      Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - τ ^ 2)) /
      ‖((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I‖) (Set.Icc (tm - h) (tm + h)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun τ _ h => ?_
    have h1 := norm_eq_zero.mp h; have := congrArg Complex.re h1; norm_num at this
  have hvert_cont : ContinuousOn vertIntegrand (Set.Icc (tm - h) (tm + h)) := by
    unfold vertIntegrand
    exact hker_cont.mul (continuousOn_finsetSum _ fun k _ => hLk_cont k)
  have hvert_int : IntervalIntegrable vertIntegrand volume (tm - h) (tm + h) :=
    (hvert_cont.mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable
  refine ⟨hvert_int, ?_⟩
  have hih_m1 : ∀ τ ∈ Set.Icc (tm - h) (tm + h), 0 ≤ toR ih_m1 ∧ 1 / ‖(((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) - 1‖ ≤ toR ih_m1 := by
    intro τ hτ
    have h1 := checkInvHypot_sound (τ := τ) (by decide) (by decide) hok_m1
      (by push_cast; exact htloR_nn) (by push_cast; rw [← ha0_eq]; exact hτ.1)
      (σ := -(7 / 20 : ℝ)) (by norm_num)
    have heq : (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) - 1 = ((-(7 / 20 : ℝ) : ℝ) : ℂ) + (τ : ℂ) * I := by
      apply Complex.ext
      · simp; norm_num
      · simp
    rw [heq]; exact h1
  have hih_p1 : ∀ τ ∈ Set.Icc (tm - h) (tm + h), 0 ≤ toR ih_p1 ∧ 1 / ‖(((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) + 1‖ ≤ toR ih_p1 := by
    intro τ hτ
    have h1 := checkInvHypot_sound (τ := τ) (by decide) (by decide) hok_p1
      (by push_cast; exact htloR_nn) (by push_cast; rw [← ha0_eq]; exact hτ.1)
      (σ := (33 / 20 : ℝ)) (by norm_num)
    have heq : (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) + 1 = (((33 / 20 : ℝ) : ℝ) : ℂ) + (τ : ℂ) * I := by
      apply Complex.ext
      · simp; norm_num
      · simp
    rw [heq]; exact h1
  have hih_0 : ∀ τ ∈ Set.Icc (tm - h) (tm + h), 0 ≤ toR ih_0 ∧ 1 / ‖((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I‖ ≤ toR ih_0 := by
    intro τ hτ
    exact checkInvHypot_sound (by decide) (by decide) hok_0
      (by push_cast; exact htloR_nn) (by push_cast; rw [← ha0_eq]; exact hτ.1)
      (σ := (13 / 20 : ℝ)) (by norm_num)
  have hkmag_le : ∀ τ ∈ Set.Icc (tm - h) (tm + h),
      (39 / 50 : ℝ) ^ (13 / 20 : ℝ) * Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - τ ^ 2)) /
        ‖((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I‖ ≤ toR kmag_hi := by
    intro τ hτ
    have hexp_mono : Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - τ ^ 2)) ≤
        Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - ((t_lo : ℝ) / 128) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have hτ_ge : (t_lo : ℝ) / 128 ≤ τ := by rw [← ha0_eq]; exact hτ.1
      nlinarith
    have hexp_ub : Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - τ ^ 2)) ≤ toR exp_u :=
      le_trans hexp_mono (expUbS_sound t_lo 128 (by decide))
    have hexp_nn : 0 ≤ toR exp_u := le_trans (Real.exp_pos _).le hexp_ub
    have hih_bd := hih_0 τ hτ
    have hprod1 : Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - τ ^ 2)) *
        (1 / ‖((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I‖) ≤ toR ((exp_u * ih_0) / S) + 1 / SR := by
      have h1 : Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - τ ^ 2)) *
          (1 / ‖((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I‖) ≤ toR exp_u * toR ih_0 :=
        mul_le_mul hexp_ub hih_bd.2 (by positivity) hexp_nn
      have hd := (ediv_bounds (exp_u * ih_0) S S_pos).2
      have hS : (S : ℝ) = SR := rfl
      have h2 : toR exp_u * toR ih_0 ≤ toR ((exp_u * ih_0) / S) + 1 / SR := by
        unfold toR; push_cast at hd ⊢; rw [hS] at hd
        have h3 : (exp_u : ℝ) / SR * ((ih_0 : ℝ) / SR) = ((exp_u : ℝ) * (ih_0 : ℝ) / SR) / SR := by ring
        rw [h3, ← add_div, div_le_div_iff_of_pos_right SR_pos]; linarith
      linarith
    have hprod2 : (39 / 50 : ℝ) ^ (13 / 20 : ℝ) *
        (Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - τ ^ 2)) / ‖((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I‖) ≤
        (852 / 1000 : ℝ) * (toR ((exp_u * ih_0) / S) + 1 / SR) := by
      rw [show Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - τ ^ 2)) / ‖((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I‖ =
          Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - τ ^ 2)) * (1 / ‖((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I‖) by ring]
      exact mul_le_mul alpha_rpow_sig0_le hprod1 (by positivity) (by norm_num)
    have hd2 := (ediv_bounds (852 * ((exp_u * ih_0) / S)) 1000 (by decide)).2
    have hkm_eq : toR kmag_hi = toR ((852 * ((exp_u * ih_0) / S)) / 1000) + 2 / SR := by
      dsimp [kmag_hi, toR]; push_cast; ring
    have hfinal : (852 / 1000 : ℝ) * toR ((exp_u * ih_0) / S) ≤ toR ((852 * ((exp_u * ih_0) / S)) / 1000) + 1 / SR := by
      unfold toR; push_cast at hd2 ⊢
      have heq : (852 / 1000 : ℝ) * ((((exp_u * ih_0) / S : ℤ) : ℝ) / SR) =
          ((852 * (((exp_u * ih_0) / S : ℤ) : ℝ)) / 1000) / SR := by ring
      rw [heq, ← add_div, div_le_div_iff_of_pos_right SR_pos]; linarith
    have h852 : (852 / 1000 : ℝ) * (1 / SR) ≤ 1 / SR := by
      have : (0 : ℝ) ≤ 1 / SR := div_nonneg zero_le_one SR_pos.le; linarith
    rw [mul_div_assoc]
    linarith [show (2 : ℝ) / SR = 2 * (1 / SR) by ring]
  have hkm_nn : 0 ≤ toR kmag_hi := le_trans (by positivity) (hkmag_le tm ⟨by linarith, by linarith⟩)
  have hsum_int : IntervalIntegrable (fun τ : ℝ => ∑ k : Fin 4,
      ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
        L_func k (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖) volume (tm - h) (tm + h) :=
    ((continuousOn_finsetSum _ fun k _ => hLk_cont k).mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable
  have h1 : ∫ τ in (tm - h)..(tm + h), vertIntegrand τ ≤
      toR kmag_hi * ∫ τ in (tm - h)..(tm + h), ∑ k : Fin 4,
        ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
          L_func k (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle_ab hvert_int (hsum_int.const_mul _) fun τ hτ => ?_
    unfold vertIntegrand
    exact mul_le_mul_of_nonneg_right (hkmag_le τ hτ) (Finset.sum_nonneg fun k _ => norm_nonneg _)
  have hsum_split : ∫ τ in (tm - h)..(tm + h), ∑ k : Fin 4,
        ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
          L_func k (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ =
      (∫ τ in (tm - h)..(tm + h), ‖deriv (L_func 0) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) / L_func 0 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖) +
      (∫ τ in (tm - h)..(tm + h), ‖deriv (L_func 1) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) / L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖) +
      (∫ τ in (tm - h)..(tm + h), ‖deriv (L_func 2) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) / L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖) +
      (∫ τ in (tm - h)..(tm + h), ‖deriv (L_func 3) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) / L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖) := by
    rw [intervalIntegral.integral_finsetSum fun k _ => ((hLk_cont k).mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable,
      Fin.sum_univ_four]
  have hL0_int : ∫ τ in (tm - h)..(tm + h), ‖deriv (L_func 0) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
        L_func 0 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
      (∫ τ in (tm - h)..(tm + h), ‖deriv g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
        g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖) +
      (1 / (dt_den : ℝ)) * (2 * toR ih_m1 * toR ih_p1) := by
    have hlen_eq : (tm + h) - (tm - h) = 1 / (dt_den : ℝ) := by rw [hh_eq]; ring
    have hconst : (1 / (dt_den : ℝ)) * (2 * toR ih_m1 * toR ih_p1) =
        ∫ _ in (tm - h)..(tm + h), (2 * toR ih_m1 * toR ih_p1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen_eq]
    rw [hconst, ← intervalIntegral.integral_add ((hg0_cont.mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable)
      intervalIntegrable_const]
    refine intervalIntegral.integral_mono_on hle_ab (((hLk_cont 0).mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable)
      (((hg0_cont.mono (by rw [Set.uIcc_of_le hle_ab])).intervalIntegrable).add intervalIntegrable_const) fun τ hτ => ?_
    set z : ℂ := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I
    have hz_ne1 : z ≠ 1 := fun hc => by have := congrArg Complex.re hc; simp [z] at this; norm_num at this
    have hrel := deriv_L_func0_div_eq (s := z) (by simp [z]) hz_ne1 (sectorPos_ne_zero (hsec0 τ hτ))
    rw [hrel]
    have htri := norm_sub_le (deriv g0_func z / g0_func z) ((2 : ℂ) / (z ^ 2 - 1))
    have hsq : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
    have h2z : ‖(2 : ℂ) / (z ^ 2 - 1)‖ = 2 * (1 / ‖z - 1‖) * (1 / ‖z + 1‖) := by
      rw [hsq, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; ring
    have hm1 := hih_m1 τ hτ
    have hp1 := hih_p1 τ hτ
    have hprod : (1 / ‖z - 1‖) * (1 / ‖z + 1‖) ≤ toR ih_m1 * toR ih_p1 :=
      mul_le_mul hm1.2 hp1.2 (by positivity) hm1.1
    linarith
  have hih_prod : 2 * toR ih_m1 * toR ih_p1 ≤ toR (2 * ((ih_m1 * ih_p1) / S) + 2) := by
    have hd := (ediv_bounds (ih_m1 * ih_p1) S S_pos).2
    have hS : (S : ℝ) = SR := rfl
    have hprod_le : toR ih_m1 * toR ih_p1 ≤ toR ((ih_m1 * ih_p1) / S) + 1 / SR := by
      unfold toR; push_cast at hd ⊢; rw [hS] at hd
      have heq : (ih_m1 : ℝ) / SR * ((ih_p1 : ℝ) / SR) = ((ih_m1 : ℝ) * (ih_p1 : ℝ) / SR) / SR := by ring
      rw [heq, ← add_div, div_le_div_iff_of_pos_right SR_pos]; linarith
    have hrhs : toR (2 * ((ih_m1 * ih_p1) / S) + 2) = 2 * (toR ((ih_m1 * ih_p1) / S) + 1 / SR) := by
      unfold toR; push_cast; ring
    linarith
  have hsum_le : ∫ τ in (tm - h)..(tm + h), ∑ k : Fin 4,
        ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) /
          L_func k (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
      (1 / (dt_den : ℝ)) * toR sum_ratio := by
    rw [hsum_split]
    have hsr : toR sum_ratio = toR c0r + toR c1r + toR c2r + toR c3r + toR (2 * ((ih_m1 * ih_p1) / S) + 2) := by
      dsimp [sum_ratio, toR]; push_cast; ring
    rw [hsr]
    have hnn_dt : 0 ≤ 1 / (dt_den : ℝ) := by positivity
    nlinarith [hL0_int, hint0, hint1, hint2, hint3, hih_prod]
  have hprod_final : toR kmag_hi * ((1 / (dt_den : ℝ)) * toR sum_ratio) ≤ toR vStep := by
    have hden_pos : (0 : ℤ) < dt_den * S := mul_pos hdt_pos S_pos
    have hd := (ediv_bounds (kmag_hi * sum_ratio) (dt_den * S) hden_pos).2
    have hS : (S : ℝ) = SR := rfl
    dsimp [vStep, toR]; push_cast at hd ⊢; rw [hS] at hd
    have heq : (kmag_hi : ℝ) / SR * (1 / (dt_den : ℝ) * ((sum_ratio : ℝ) / SR)) =
        ((kmag_hi : ℝ) * (sum_ratio : ℝ) / ((dt_den : ℝ) * SR)) / SR := by field_simp [SR_pos.ne', hdtR.ne']
    rw [heq, div_le_div_iff_of_pos_right SR_pos]
    linarith
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hsum_le hkm_nn) hprod_final)

private lemma runVertBlockGo_one_step (M : ℕ) (hM4 : 4 ≤ M) (hM16 : M ≤ 16)
    (e_step dt_den E0 E1 M2_g0 M2_L : ℤ) (T_zone : ℝ)
    (_he_step_pos : 0 < e_step) (hdt_pos : 0 < dt_den)
    (hstep_rel : (e_step : ℝ) / 128 = 1 / (dt_den : ℝ))
    (he_even : 2 * (e_step / 2) = e_step)
    (hM2_g0_nn : 0 ≤ M2_g0) (hM2_L_nn : 0 ≤ M2_L)
    (hT40 : T_zone ≤ 40)
    (hZone_rem : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T_zone →
      let s : ℂ := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I
      ∀ k : Fin 4, ‖L_func k s - m_em4 k M s‖ ≤ toR E0 - 25 / 100000 ∧
        ‖deriv (L_func k) s - m_em4_d1 k M s‖ ≤ toR E1 - 133 / 100000)
    (hZone_E0 : 25 / 100000 ≤ toR E0 ∧ toR E0 ≤ 1)
    (hZone_E1 : 133 / 100000 ≤ toR E1 ∧ toR E1 ≤ 1)
    (hZone_M2 : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T_zone →
      ‖deriv (deriv g0_func) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (M2_g0 : ℝ) ∧
      ∀ k : Fin 4, k ≠ 0 → ‖deriv (deriv (L_func k)) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (M2_L : ℝ))
    (e_cur : ℤ) (m0 m1 m2 m3 : ℕ)
    (l0 : List TermCur) (b0 : TermCur) (l1 : List TermCur) (b1 : TermCur)
    (l2 : List TermCur) (b2 : TermCur) (l3 : List TermCur) (b3 : TermCur)
    (ez ebd : ℝ)
    (htlo_nn : 0 ≤ e_cur - e_step / 2)
    (hb0_le_T : ((e_cur + e_step - e_step / 2 : ℤ) : ℝ) / 128 ≤ T_zone)
    (hez0 : 0 ≤ ez) (hez_cur : ez ≤ 270000 / SR)
    (hebd0 : 0 ≤ ebd) (hebd_cur : ebd ≤ 50000 / SR)
    (hi0 : VertClassInv M 0 ((e_cur : ℝ) / 128) ((e_step : ℝ) / 128) ez ebd l0 b0)
    (hi1 : VertClassInv M 1 ((e_cur : ℝ) / 128) ((e_step : ℝ) / 128) ez ebd l1 b1)
    (hi2 : VertClassInv M 2 ((e_cur : ℝ) / 128) ((e_step : ℝ) / 128) ez ebd l2 b2)
    (hi3 : VertClassInv M 3 ((e_cur : ℝ) / 128) ((e_step : ℝ) / 128) ez ebd l3 b3) :
    let B0 : ℤ := 8 * (M : ℤ) + 1
    let t_m : ℤ := e_cur * step128S
    let s0 := stepVertClass B0 l0 b0 sig0S t_m
    let s1 := stepVertClass (B0 + 2) l1 b1 sig0S t_m
    let s2 := stepVertClass (B0 + 4) l2 b2 sig0S t_m
    let s3 := stepVertClass (B0 + 6) l3 b3 sig0S t_m
    let h0 := s0.1; let h1 := s1.1; let h2 := s2.1; let h3 := s3.1
    let l0r := h0.r + h1.r + h2.r + h3.r; let l0i := h0.i + h1.i + h2.i + h3.i
    let l0dr := h0.dr + h1.dr + h2.dr + h3.dr; let l0di := h0.di + h1.di + h2.di + h3.di
    let g0 := toG0 sig0S t_m l0r l0i l0dr l0di
    let l1r := h0.r - h1.r + h2.r - h3.r; let l1i := h0.i - h1.i + h2.i - h3.i
    let l1dr := h0.dr - h1.dr + h2.dr - h3.dr; let l1di := h0.di - h1.di + h2.di - h3.di
    let l2r := h0.r - h1.r - h2.r + h3.r; let l2i := h0.i - h1.i - h2.i + h3.i
    let l2dr := h0.dr - h1.dr - h2.dr + h3.dr; let l2di := h0.di - h1.di - h2.di + h3.di
    let l3r := h0.r + h1.r - h2.r - h3.r; let l3i := h0.i + h1.i - h2.i - h3.i
    let l3dr := h0.dr + h1.dr - h2.dr - h3.dr; let l3di := h0.di + h1.di - h2.di - h3.di
    let h_den : ℤ := 2 * dt_den
    let c0 := checkVertFunc (m0 &&& 7) g0.r g0.i g0.dr g0.di E0 (E1 + E0) M2_g0 h_den
    let c1 := checkVertFunc (m1 &&& 7) l1r l1i l1dr l1di E0 E1 M2_L h_den
    let c2 := checkVertFunc (m2 &&& 7) l2r l2i l2dr l2di E0 E1 M2_L h_den
    let c3 := checkVertFunc (m3 &&& 7) l3r l3i l3dr l3di E0 E1 M2_L h_den
    let t_lo : ℤ := e_cur - e_step / 2
    let ih_m1 := invHypotUb 7 20 t_lo 128
    let ih_p1 := invHypotUb 33 20 t_lo 128
    let ih_0 := invHypotUb 13 20 t_lo 128
    let okH := checkInvHypot 7 20 t_lo 128 ih_m1 &&
               checkInvHypot 33 20 t_lo 128 ih_p1 &&
               checkInvHypot 13 20 t_lo 128 ih_0
    let sum_ratio := c0.2 + c1.2 + c2.2 + c3.2 + 2 * ((ih_m1 * ih_p1) / S) + 2
    let exp_u := expUbS t_lo 128
    let kmag_hi := (852 * ((exp_u * ih_0) / S)) / 1000 + 2
    let vStep := (kmag_hi * sum_ratio) / (dt_den * S) + 1
    (c0.1 && c1.1 && c2.1 && c3.1 && okH) = true →
    let a0 : ℝ := ((e_cur - e_step / 2 : ℤ) : ℝ) / 128
    let b0r : ℝ := ((e_cur + e_step - e_step / 2 : ℤ) : ℝ) / 128
    (∀ τ ∈ Set.Icc a0 (a0 + 1 / (dt_den : ℝ)),
      sectorPos ⟨m0 &&& 7, and_seven_lt _⟩ (g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨m1 &&& 7, and_seven_lt _⟩ (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨m2 &&& 7, and_seven_lt _⟩ (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨m3 &&& 7, and_seven_lt _⟩ (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I))) ∧
    IntervalIntegrable vertIntegrand volume a0 b0r ∧
    (∫ τ in a0..b0r, vertIntegrand τ) ≤ toR vStep ∧
    VertClassInv M 0 (((e_cur + e_step : ℤ) : ℝ) / 128) ((e_step : ℝ) / 128) (ez + 243 / SR) (ebd + 30 / SR) s0.2.1 s0.2.2 ∧
    VertClassInv M 1 (((e_cur + e_step : ℤ) : ℝ) / 128) ((e_step : ℝ) / 128) (ez + 243 / SR) (ebd + 30 / SR) s1.2.1 s1.2.2 ∧
    VertClassInv M 2 (((e_cur + e_step : ℤ) : ℝ) / 128) ((e_step : ℝ) / 128) (ez + 243 / SR) (ebd + 30 / SR) s2.2.1 s2.2.2 ∧
    VertClassInv M 3 (((e_cur + e_step : ℤ) : ℝ) / 128) ((e_step : ℝ) / 128) (ez + 243 / SR) (ebd + 30 / SR) s3.2.1 s3.2.2 := by
  intro B0 t_m s0 s1 s2 s3 h0 h1 h2 h3 l0r l0i l0dr l0di g0 l1r l1i l1dr l1di l2r l2i l2dr l2di l3r l3i l3dr l3di
    h_den c0 c1 c2 c3 t_lo ih_m1 ih_p1 ih_0 okH sum_ratio exp_u kmag_hi vStep hcond a0 b0r
  have hSR : (0 : ℝ) < SR := SR_pos
  simp only [Bool.and_eq_true] at hcond
  rcases hcond with ⟨⟨⟨⟨hok0, hok1⟩, hok2⟩, hok3⟩, hokH⟩
  simp only [okH, Bool.and_eq_true] at hokH
  rcases hokH with ⟨⟨hok_m1, hok_p1⟩, hok_0⟩
  set tm : ℝ := (e_cur : ℝ) / 128
  set h : ℝ := 1 / (h_den : ℝ)
  have hdtR : (0 : ℝ) < (dt_den : ℝ) := by exact_mod_cast hdt_pos
  have hh_pos : (0 : ℤ) < h_den := by dsimp [h_den]; omega
  have hh_eq : h = ((e_step / 2 : ℤ) : ℝ) / 128 := by
    have he2 : 2 * ((e_step / 2 : ℤ) : ℝ) = (e_step : ℝ) := by exact_mod_cast he_even
    have hhalf : (1 : ℝ) / (2 * (dt_den : ℝ)) = (1 / (dt_den : ℝ)) / 2 := by ring
    dsimp [h, h_den]; push_cast; linarith [hstep_rel, hhalf]
  have ha0_eq : tm - h = (t_lo : ℝ) / 128 := by
    dsimp [tm, t_lo]; rw [hh_eq]; push_cast; ring
  have hb0_eq : tm + h = b0r := by
    have he2 : 2 * ((e_step / 2 : ℤ) : ℝ) = (e_step : ℝ) := by exact_mod_cast he_even
    dsimp [tm, b0r]; rw [hh_eq]; push_cast; linarith
  have hb0_add : tm + h = a0 + 1 / (dt_den : ℝ) := by
    have he2 : 2 * ((e_step / 2 : ℤ) : ℝ) = (e_step : ℝ) := by exact_mod_cast he_even
    dsimp [tm, a0]; rw [hh_eq]; push_cast; linarith [hstep_rel]
  have ha0_nn : 0 ≤ tm - h := by rw [ha0_eq]; exact div_nonneg (by exact_mod_cast htlo_nn) (by norm_num)
  have hb0_le_T' : tm + h ≤ T_zone := by rw [hb0_eq]; exact hb0_le_T
  have htm0 : 0 ≤ tm := by have : 0 ≤ h := (by dsimp [h]; positivity); linarith
  have htm_le_T : tm ≤ T_zone := by have : 0 ≤ h := (by dsimp [h]; positivity); linarith
  have hs0_ok := stepVertClass_sound hM4 hM16 (c := 0) (by omega) htm0 (le_trans htm_le_T hT40)
    toR_sig0S (toR_step128S e_cur) hez0 hez_cur hebd0 hebd_cur hi0
  have hs1_ok := stepVertClass_sound hM4 hM16 (c := 1) (by omega) htm0 (le_trans htm_le_T hT40)
    toR_sig0S (toR_step128S e_cur) hez0 hez_cur hebd0 hebd_cur hi1
  have hs2_ok := stepVertClass_sound hM4 hM16 (c := 2) (by omega) htm0 (le_trans htm_le_T hT40)
    toR_sig0S (toR_step128S e_cur) hez0 hez_cur hebd0 hebd_cur hi2
  have hs3_ok := stepVertClass_sound hM4 hM16 (c := 3) (by omega) htm0 (le_trans htm_le_T hT40)
    toR_sig0S (toR_step128S e_cur) hez0 hez_cur hebd0 hebd_cur hi3
  have hB1_eq : 8 * (M : ℤ) + (2 * ((1 : ℕ) : ℤ) + 1) = B0 + 2 := by dsimp [B0]; omega
  have hB2_eq : 8 * (M : ℤ) + (2 * ((2 : ℕ) : ℤ) + 1) = B0 + 4 := by dsimp [B0]; omega
  have hB3_eq : 8 * (M : ℤ) + (2 * ((3 : ℕ) : ℤ) + 1) = B0 + 6 := by dsimp [B0]; omega
  have hB0_eq' : 8 * (M : ℤ) + (2 * ((0 : ℕ) : ℤ) + 1) = B0 := by dsimp [B0]
  dsimp only at hs0_ok hs1_ok hs2_ok hs3_ok
  rw [hB0_eq'] at hs0_ok; rw [hB1_eq] at hs1_ok; rw [hB2_eq] at hs2_ok; rw [hB3_eq] at hs3_ok
  set s_m : ℂ := ((13 / 20 : ℝ) : ℂ) + (tm : ℂ) * I
  have hsm1 : s_m ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s_m] at this; norm_num at this
  have hrem := hZone_rem tm htm0 htm_le_T
  have hcomb := combine_4classes_err (M := M) (s := s_m)
    ⟨hs0_ok.1, hs0_ok.2.1⟩ ⟨hs1_ok.1, hs1_ok.2.1⟩ ⟨hs2_ok.1, hs2_ok.2.1⟩ ⟨hs3_ok.1, hs3_ok.2.1⟩
    (fun k => (hrem k).1) (fun k => (hrem k).2)
  have hq3_m : ‖(s_m - 1)⁻¹‖ ≤ 3 := by
    rw [norm_inv, inv_eq_one_div]
    have hre : 7 / 20 ≤ ‖s_m - 1‖ := by
      have h1 := Complex.abs_re_le_norm (s_m - 1)
      have h2 : (s_m - 1).re = -(7 / 20 : ℝ) := by simp [s_m]; norm_num
      rw [h2, abs_neg, abs_of_pos (by norm_num)] at h1; exact h1
    exact le_trans (one_div_le_one_div_of_le (by norm_num) hre) (by norm_num)
  have hL0_coarse := L_func0_coarse_bounds (s := s_m) (by simp [s_m]) (by simp [s_m]; norm_num)
    (by simp [s_m, abs_of_nonneg htm0]; linarith) hsm1 hq3_m
  have hg0_err := toG0_approx (sig := sig0S) (t := t_m) (lr := l0r) (li := l0i) (ldr := l0dr) (ldi := l0di)
    (s := s_m) (e0 := toR E0 - 1 / 100000) (e1 := toR E1 - 1 / 100000)
    (by simpa [s_m] using toR_sig0S) (by simpa [s_m] using toR_step128S e_cur)
    (by simp [s_m]) hsm1 (by linarith [hZone_E0.1]) (by linarith [hZone_E1.1])
    (by linarith [hZone_E0.2]) (by linarith [hZone_E1.2])
    (by linarith [hcomb.1.1]) (by linarith [hcomb.1.2]) hL0_coarse.1 hL0_coarse.2
  dsimp only at hg0_err
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_mem : ∀ τ ∈ Set.Icc (tm - h) (tm + h), ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I ∈ {z : ℂ | 0 < z.re} := by
    intro τ _; simp
  have hcheck0 := checkVertFunc_sound hU_open (fun z hz => (g0_func_differentiableAt hz).differentiableWithinAt)
    (σ := 13 / 20) (tm := tm) (d := m0 &&& 7) (and_seven_lt m0) (e0 := E0) (e1 := E1 + E0) (M2 := M2_g0)
    (h_den := h_den) hh_pos hM2_g0_nn hU_mem
    (fun τ hτ => (hZone_M2 τ (le_trans ha0_nn hτ.1) (le_trans hτ.2 hb0_le_T')).1)
    (by linarith [hg0_err.1])
    (by have : toR (E1 + E0) = toR E1 + toR E0 := by unfold toR; push_cast; ring
        linarith [hg0_err.2]) hok0
  have hcheck1 := checkVertFunc_sound hU_open (fun z hz => (L_func_differentiableAt (by decide) hz).differentiableWithinAt)
    (σ := 13 / 20) (tm := tm) (d := m1 &&& 7) (and_seven_lt m1) (e0 := E0) (e1 := E1) (M2 := M2_L)
    (h_den := h_den) hh_pos hM2_L_nn hU_mem
    (fun τ hτ => (hZone_M2 τ (le_trans ha0_nn hτ.1) (le_trans hτ.2 hb0_le_T')).2 1 (by decide))
    (by linarith [hcomb.2.1.1]) (by linarith [hcomb.2.1.2]) hok1
  have hcheck2 := checkVertFunc_sound hU_open (fun z hz => (L_func_differentiableAt (by decide) hz).differentiableWithinAt)
    (σ := 13 / 20) (tm := tm) (d := m2 &&& 7) (and_seven_lt m2) (e0 := E0) (e1 := E1) (M2 := M2_L)
    (h_den := h_den) hh_pos hM2_L_nn hU_mem
    (fun τ hτ => (hZone_M2 τ (le_trans ha0_nn hτ.1) (le_trans hτ.2 hb0_le_T')).2 2 (by decide))
    (by linarith [hcomb.2.2.1.1]) (by linarith [hcomb.2.2.1.2]) hok2
  have hcheck3 := checkVertFunc_sound hU_open (fun z hz => (L_func_differentiableAt (by decide) hz).differentiableWithinAt)
    (σ := 13 / 20) (tm := tm) (d := m3 &&& 7) (and_seven_lt m3) (e0 := E0) (e1 := E1) (M2 := M2_L)
    (h_den := h_den) hh_pos hM2_L_nn hU_mem
    (fun τ hτ => (hZone_M2 τ (le_trans ha0_nn hτ.1) (le_trans hτ.2 hb0_le_T')).2 3 (by decide))
    (by linarith [hcomb.2.2.2.1]) (by linarith [hcomb.2.2.2.2]) hok3
  have h2h_eq : 2 / (h_den : ℝ) = 1 / (dt_den : ℝ) := by dsimp [h_den]; push_cast; ring
  have hh_half : h = 1 / (2 * (dt_den : ℝ)) := by dsimp [h, h_den]; push_cast; rfl
  have htloR_nn : 0 ≤ (t_lo : ℝ) / 128 := by rw [← ha0_eq]; exact ha0_nn
  have ⟨hvert_int, hstep_int_le⟩ := vertStep_integral_le (c0r := c0.2) (c1r := c1.2) (c2r := c2.2) (c3r := c3.2)
    hdt_pos hh_half ha0_eq htloR_nn
    hok_m1 hok_p1 hok_0 hcheck0.1 hcheck1.1 hcheck2.1 hcheck3.1
    (by rw [← h2h_eq]; exact hcheck0.2) (by rw [← h2h_eq]; exact hcheck1.2)
    (by rw [← h2h_eq]; exact hcheck2.2) (by rw [← h2h_eq]; exact hcheck3.2)
  have hcur_next : (e_cur : ℝ) / 128 + (e_step : ℝ) / 128 = ((e_cur + e_step : ℤ) : ℝ) / 128 := by push_cast; ring
  rw [hcur_next] at hs0_ok hs1_ok hs2_ok hs3_ok
  have ha0_eq' : a0 = tm - h := ha0_eq.symm
  rw [ha0_eq', ← hb0_eq]
  refine ⟨?_, hvert_int, hstep_int_le, hs0_ok.2.2, hs1_ok.2.2, hs2_ok.2.2, hs3_ok.2.2⟩
  intro τ hτ
  have hb0_add' : (tm - h) + 1 / (dt_den : ℝ) = tm + h := by rw [← ha0_eq']; exact hb0_add.symm
  rw [hb0_add'] at hτ
  exact ⟨hcheck0.1 τ hτ, hcheck1.1 τ hτ, hcheck2.1 τ hτ, hcheck3.1 τ hτ⟩

private lemma runVertBlockGo_sound (M : ℕ) (hM4 : 4 ≤ M) (hM16 : M ≤ 16)
    (e_step dt_den E0 E1 M2_g0 M2_L : ℤ) (T_zone : ℝ)
    (he_step_pos : 0 < e_step) (hdt_pos : 0 < dt_den)
    (hstep_rel : (e_step : ℝ) / 128 = 1 / (dt_den : ℝ))
    (he_even : 2 * (e_step / 2) = e_step)
    (hM2_g0_nn : 0 ≤ M2_g0) (hM2_L_nn : 0 ≤ M2_L)
    (hT40 : T_zone ≤ 40)
    (hZone_rem : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T_zone →
      let s : ℂ := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I
      ∀ k : Fin 4, ‖L_func k s - m_em4 k M s‖ ≤ toR E0 - 25 / 100000 ∧
        ‖deriv (L_func k) s - m_em4_d1 k M s‖ ≤ toR E1 - 133 / 100000)
    (hZone_E0 : 25 / 100000 ≤ toR E0 ∧ toR E0 ≤ 1)
    (hZone_E1 : 133 / 100000 ≤ toR E1 ∧ toR E1 ≤ 1)
    (hZone_M2 : ∀ τ : ℝ, 0 ≤ τ → τ ≤ T_zone →
      ‖deriv (deriv g0_func) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (M2_g0 : ℝ) ∧
      ∀ k : Fin 4, k ≠ 0 → ‖deriv (deriv (L_func k)) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (M2_L : ℝ)) :
    ∀ (rem : ℕ) (e_cur : ℤ) (m0 m1 m2 m3 : ℕ) (vAcc : ℤ)
      (l0 : List TermCur) (b0 : TermCur) (l1 : List TermCur) (b1 : TermCur)
      (l2 : List TermCur) (b2 : TermCur) (l3 : List TermCur) (b3 : TermCur)
      (ez ebd : ℝ),
      rem ≤ 32 →
      0 ≤ e_cur - e_step / 2 →
      ((e_cur + (rem : ℤ) * e_step - e_step / 2 : ℤ) : ℝ) / 128 ≤ T_zone →
      0 ≤ ez → ez + (rem : ℝ) * (243 / SR) ≤ 270000 / SR →
      0 ≤ ebd → ebd + (rem : ℝ) * (30 / SR) ≤ 50000 / SR →
      VertClassInv M 0 ((e_cur : ℝ) / 128) ((e_step : ℝ) / 128) ez ebd l0 b0 →
      VertClassInv M 1 ((e_cur : ℝ) / 128) ((e_step : ℝ) / 128) ez ebd l1 b1 →
      VertClassInv M 2 ((e_cur : ℝ) / 128) ((e_step : ℝ) / 128) ez ebd l2 b2 →
      VertClassInv M 3 ((e_cur : ℝ) / 128) ((e_step : ℝ) / 128) ez ebd l3 b3 →
      let res := runVertBlockGo (8 * (M : ℤ) + 1) e_step dt_den E0 E1 M2_g0 M2_L
        rem e_cur m0 m1 m2 m3 vAcc l0 b0 l1 b1 l2 b2 l3 b3
      res.1 = true →
      (∀ s < rem,
        let a_s : ℝ := ((e_cur - e_step / 2 + (s : ℤ) * e_step : ℤ) : ℝ) / 128
        let b_s : ℝ := a_s + 1 / (dt_den : ℝ)
        ∀ τ ∈ Set.Icc a_s b_s,
          sectorPos ⟨(m0 >>> (3 * s)) &&& 7, and_seven_lt _⟩ (g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
          sectorPos ⟨(m1 >>> (3 * s)) &&& 7, and_seven_lt _⟩ (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
          sectorPos ⟨(m2 >>> (3 * s)) &&& 7, and_seven_lt _⟩ (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
          sectorPos ⟨(m3 >>> (3 * s)) &&& 7, and_seven_lt _⟩ (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I))) ∧
      IntervalIntegrable vertIntegrand volume
        (((e_cur - e_step / 2 : ℤ) : ℝ) / 128)
        (((e_cur + (rem : ℤ) * e_step - e_step / 2 : ℤ) : ℝ) / 128) ∧
      (∫ τ in (((e_cur - e_step / 2 : ℤ) : ℝ) / 128)..(((e_cur + (rem : ℤ) * e_step - e_step / 2 : ℤ) : ℝ) / 128),
        vertIntegrand τ) ≤ toR res.2 - toR vAcc := by
  intro rem
  induction rem with
  | zero =>
    intro e_cur m0 m1 m2 m3 vAcc l0 b0 l1 b1 l2 b2 l3 b3 ez ebd _ _ _ _ _ _ _ _ _ _ _ res _
    dsimp only [res, runVertBlockGo]
    simp only [Nat.cast_zero, zero_mul, add_zero, intervalIntegral.integral_same, sub_self,
      le_refl, and_true, Nat.not_lt_zero, false_implies, implies_true, true_and]
    exact IntervalIntegrable.refl
  | succ rem ih =>
    intro e_cur m0 m1 m2 m3 vAcc l0 b0 l1 b1 l2 b2 l3 b3 ez ebd
      hrem32 htlo_nn hthi_le hez0 hez_hi hebd0 hebd_hi hi0 hi1 hi2 hi3 res hok
    dsimp only [res] at hok ⊢
    rw [runVertBlockGo] at hok
    dsimp only at hok
    let B0 : ℤ := 8 * (M : ℤ) + 1
    let t_m : ℤ := e_cur * step128S
    let s0 := stepVertClass B0 l0 b0 sig0S t_m
    let s1 := stepVertClass (B0 + 2) l1 b1 sig0S t_m
    let s2 := stepVertClass (B0 + 4) l2 b2 sig0S t_m
    let s3 := stepVertClass (B0 + 6) l3 b3 sig0S t_m
    let h0 := s0.1; let h1 := s1.1; let h2 := s2.1; let h3 := s3.1
    let l0r := h0.r + h1.r + h2.r + h3.r; let l0i := h0.i + h1.i + h2.i + h3.i
    let l0dr := h0.dr + h1.dr + h2.dr + h3.dr; let l0di := h0.di + h1.di + h2.di + h3.di
    let g0 := toG0 sig0S t_m l0r l0i l0dr l0di
    let l1r := h0.r - h1.r + h2.r - h3.r; let l1i := h0.i - h1.i + h2.i - h3.i
    let l1dr := h0.dr - h1.dr + h2.dr - h3.dr; let l1di := h0.di - h1.di + h2.di - h3.di
    let l2r := h0.r - h1.r - h2.r + h3.r; let l2i := h0.i - h1.i - h2.i + h3.i
    let l2dr := h0.dr - h1.dr - h2.dr + h3.dr; let l2di := h0.di - h1.di - h2.di + h3.di
    let l3r := h0.r + h1.r - h2.r - h3.r; let l3i := h0.i + h1.i - h2.i - h3.i
    let l3dr := h0.dr + h1.dr - h2.dr - h3.dr; let l3di := h0.di + h1.di - h2.di - h3.di
    let h_den : ℤ := 2 * dt_den
    let c0 := checkVertFunc (m0 &&& 7) g0.r g0.i g0.dr g0.di E0 (E1 + E0) M2_g0 h_den
    let c1 := checkVertFunc (m1 &&& 7) l1r l1i l1dr l1di E0 E1 M2_L h_den
    let c2 := checkVertFunc (m2 &&& 7) l2r l2i l2dr l2di E0 E1 M2_L h_den
    let c3 := checkVertFunc (m3 &&& 7) l3r l3i l3dr l3di E0 E1 M2_L h_den
    let t_lo : ℤ := e_cur - e_step / 2
    let ih_m1 := invHypotUb 7 20 t_lo 128
    let ih_p1 := invHypotUb 33 20 t_lo 128
    let ih_0 := invHypotUb 13 20 t_lo 128
    let okH := checkInvHypot 7 20 t_lo 128 ih_m1 &&
               checkInvHypot 33 20 t_lo 128 ih_p1 &&
               checkInvHypot 13 20 t_lo 128 ih_0
    let sum_ratio := c0.2 + c1.2 + c2.2 + c3.2 + 2 * ((ih_m1 * ih_p1) / S) + 2
    let exp_u := expUbS t_lo 128
    let kmag_hi := (852 * ((exp_u * ih_0) / S)) / 1000 + 2
    let vStep := (kmag_hi * sum_ratio) / (dt_den * S) + 1
    have hcond : (c0.1 && c1.1 && c2.1 && c3.1 && okH) = true := by
      rcases Bool.eq_false_or_eq_true (c0.1 && c1.1 && c2.1 && c3.1 && okH) with ht | hf
      · exact ht
      · rw [hf] at hok; simp at hok
    rw [hcond, if_pos rfl] at hok
    have hres_eq : runVertBlockGo B0 e_step dt_den E0 E1 M2_g0 M2_L (rem + 1) e_cur m0 m1 m2 m3 vAcc
        l0 b0 l1 b1 l2 b2 l3 b3 =
        runVertBlockGo B0 e_step dt_den E0 E1 M2_g0 M2_L rem (e_cur + e_step)
          (m0 >>> 3) (m1 >>> 3) (m2 >>> 3) (m3 >>> 3) (vAcc + vStep)
          s0.2.1 s0.2.2 s1.2.1 s1.2.2 s2.2.1 s2.2.2 s3.2.1 s3.2.2 := by
      conv_lhs => rw [runVertBlockGo]
      dsimp only; rw [hcond, if_pos rfl]
    have hb0_le_T : ((e_cur + e_step - e_step / 2 : ℤ) : ℝ) / 128 ≤ T_zone := by
      have hle : e_cur + e_step - e_step / 2 ≤ e_cur + ((rem + 1 : ℕ) : ℤ) * e_step - e_step / 2 := by
        have : (1 : ℤ) ≤ ((rem + 1 : ℕ) : ℤ) := by omega
        nlinarith
      have hleR : ((e_cur + e_step - e_step / 2 : ℤ) : ℝ) / 128 ≤
          ((e_cur + ((rem + 1 : ℕ) : ℤ) * e_step - e_step / 2 : ℤ) : ℝ) / 128 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)
      linarith
    have hrem1 : ((rem + 1 : ℕ) : ℝ) = (rem : ℝ) + 1 := by push_cast; ring
    have hez_cur : ez ≤ 270000 / SR := by
      have : (0 : ℝ) ≤ ((rem + 1 : ℕ) : ℝ) * (243 / SR) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) SR_pos.le)
      linarith
    have hebd_cur : ebd ≤ 50000 / SR := by
      have : (0 : ℝ) ≤ ((rem + 1 : ℕ) : ℝ) * (30 / SR) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) SR_pos.le)
      linarith
    have hstep := runVertBlockGo_one_step M hM4 hM16 e_step dt_den E0 E1 M2_g0 M2_L T_zone
      he_step_pos hdt_pos hstep_rel he_even hM2_g0_nn hM2_L_nn hT40 hZone_rem hZone_E0 hZone_E1 hZone_M2
      e_cur m0 m1 m2 m3 l0 b0 l1 b1 l2 b2 l3 b3 ez ebd htlo_nn hb0_le_T hez0 hez_cur hebd0 hebd_cur hi0 hi1 hi2 hi3 hcond
    rcases hstep with ⟨hsec0, hvert_int, hstep_int_le, hi0', hi1', hi2', hi3'⟩
    have hrec := ih (e_cur + e_step) (m0 >>> 3) (m1 >>> 3) (m2 >>> 3) (m3 >>> 3) (vAcc + vStep)
      s0.2.1 s0.2.2 s1.2.1 s1.2.2 s2.2.1 s2.2.2 s3.2.1 s3.2.2 (ez + 243 / SR) (ebd + 30 / SR)
      (by omega) (by omega)
      (by rw [show e_cur + e_step + (rem : ℤ) * e_step - e_step / 2 = e_cur + ((rem + 1 : ℕ) : ℤ) * e_step - e_step / 2 by push_cast; ring]; exact hthi_le)
      (add_nonneg hez0 (div_nonneg (by norm_num) SR_pos.le))
      (by have : (ez + 243 / SR) + (rem : ℝ) * (243 / SR) = ez + ((rem + 1 : ℕ) : ℝ) * (243 / SR) := by push_cast; ring
          linarith [hez_hi])
      (add_nonneg hebd0 (div_nonneg (by norm_num) SR_pos.le))
      (by have : (ebd + 30 / SR) + (rem : ℝ) * (30 / SR) = ebd + ((rem + 1 : ℕ) : ℝ) * (30 / SR) := by push_cast; ring
          linarith [hebd_hi])
      hi0' hi1' hi2' hi3' hok
    rcases hrec with ⟨hrec_sec, hrec_int, hrec_bd⟩
    have hend_eq : ((e_cur + e_step + (rem : ℤ) * e_step - e_step / 2 : ℤ) : ℝ) / 128 =
        ((e_cur + ((rem + 1 : ℕ) : ℤ) * e_step - e_step / 2 : ℤ) : ℝ) / 128 := by
      congr 1; push_cast; ring
    rw [hend_eq] at hrec_int hrec_bd
    rw [hres_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      cases s with
      | zero =>
        simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.cast_zero, zero_mul, add_zero]
        exact hsec0
      | succ s' =>
        have h1 := hrec_sec s' (by omega)
        simp only [shiftRight_three_add] at h1
        have ha_eq : ((e_cur - e_step / 2 + ((s' + 1 : ℕ) : ℤ) * e_step : ℤ) : ℝ) / 128 =
            ((e_cur + e_step - e_step / 2 + (s' : ℤ) * e_step : ℤ) : ℝ) / 128 := by
          congr 1; push_cast; ring
        intro τ hτ
        rw [ha_eq] at hτ
        exact h1 τ hτ
    · exact hvert_int.trans hrec_int
    · rw [← intervalIntegral.integral_add_adjacent_intervals hvert_int hrec_int]
      have hvAcc_add : toR (vAcc + vStep) = toR vAcc + toR vStep := by unfold toR; push_cast; ring
      linarith

-- Grid functions `ys : Fin 1345 → ℝ` (left edge [0, 40]) and `xs : Fin 28 → ℝ` (top edge [13/20, 2])

private lemma runVertBlockWith_sound (zid bLoc : ℕ)
    (hb : (zid = 0 ∧ bLoc < 8) ∨ (zid = 1 ∧ bLoc < 16) ∨ (zid = 2 ∧ bLoc < 8) ∨ (zid = 3 ∧ bLoc < 10))
    (hok : (runVertBlockWith
      (mkSpecList (zoneM zid) 0 (zoneM zid)) (mkSpecList (zoneM zid) 1 (zoneM zid))
      (mkSpecList (zoneM zid) 2 (zoneM zid)) (mkSpecList (zoneM zid) 3 (zoneM zid))
      (mkTermSpec (4 * zoneM zid)) (mkTermSpec (4 * zoneM zid + 1))
      (mkTermSpec (4 * zoneM zid + 2)) (mkTermSpec (4 * zoneM zid + 3)) zid bLoc).1 = true) :
    let bGlob := zoneBlkOff zid + bLoc
    (∀ s < 32, ∀ τ ∈ Set.Icc (ysLeft (32 * bGlob + s)) (ysLeft (32 * bGlob + s + 1)),
      sectorPos ⟨leftDirNat 0 (32 * bGlob + s), and_seven_lt _⟩ (g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨leftDirNat 1 (32 * bGlob + s), and_seven_lt _⟩ (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨leftDirNat 2 (32 * bGlob + s), and_seven_lt _⟩ (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨leftDirNat 3 (32 * bGlob + s), and_seven_lt _⟩ (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I))) ∧
    IntervalIntegrable vertIntegrand volume (ysLeft (32 * bGlob)) (ysLeft (32 * (bGlob + 1))) ∧
    (∫ τ in (ysLeft (32 * bGlob))..(ysLeft (32 * (bGlob + 1))), vertIntegrand τ) ≤
      toR (runVertBlockWith
        (mkSpecList (zoneM zid) 0 (zoneM zid)) (mkSpecList (zoneM zid) 1 (zoneM zid))
        (mkSpecList (zoneM zid) 2 (zoneM zid)) (mkSpecList (zoneM zid) 3 (zoneM zid))
        (mkTermSpec (4 * zoneM zid)) (mkTermSpec (4 * zoneM zid + 1))
        (mkTermSpec (4 * zoneM zid + 2)) (mkTermSpec (4 * zoneM zid + 3)) zid bLoc).2 := by
  intro bGlob
  have hdir_eq : ∀ kf s : ℕ, s < 32 →
      ((leftMaskAt kf bGlob) >>> (3 * s)) &&& 7 = leftDirNat kf (32 * bGlob + s) := fun kf s hs => by
    unfold leftDirNat
    have hdiv : (32 * bGlob + s) / 32 = bGlob := by omega
    have hmod : (32 * bGlob + s) % 32 = s := by omega
    rw [hdiv, hmod]
  have hys_start : ysLeft (32 * bGlob) =
      (((zoneEStart zid + bLoc * 32 * zoneEStep zid : ℕ) : ℤ) - (zoneEStep zid : ℤ) / 2 : ℤ) / 128 := by
    simpa [bGlob] using ysLeft_block_eq zid bLoc 0 (by rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hb (by omega)
  have hys_end : ysLeft (32 * (bGlob + 1)) =
      (((zoneEStart zid + bLoc * 32 * zoneEStep zid : ℕ) : ℤ) + (32 : ℤ) * (zoneEStep zid : ℤ) - (zoneEStep zid : ℤ) / 2 : ℤ) / 128 := by
    have h := ysLeft_block_eq zid bLoc 32 (by rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hb le_rfl
    have heq : 32 * (zoneBlkOff zid + bLoc) + 32 = 32 * (bGlob + 1) := by dsimp [bGlob]; omega
    rw [heq] at h; rw [h]; congr 1; push_cast; ring
  have hstep_match : ∀ (M : ℕ) (T_zone : ℝ),
      M = zoneM zid →
      4 ≤ M → M ≤ 16 → T_zone ≤ 40 →
      (zoneEStart zid + bLoc * 32 * zoneEStep zid) < 2 ^ (zoneFuel zid) →
      zoneFuel zid ≤ 13 →
      ((((zoneEStart zid + bLoc * 32 * zoneEStep zid : ℕ) : ℤ) + (32 : ℤ) * (zoneEStep zid : ℤ) - (zoneEStep zid : ℤ) / 2 : ℤ) : ℝ) / 128 ≤ T_zone →
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ T_zone →
        let s : ℂ := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I
        ∀ k : Fin 4, ‖L_func k s - m_em4 k M s‖ ≤ toR (zoneE0 zid) - 25 / 100000 ∧
          ‖deriv (L_func k) s - m_em4_d1 k M s‖ ≤ toR (zoneE1 zid) - 133 / 100000) →
      (25 / 100000 ≤ toR (zoneE0 zid) ∧ toR (zoneE0 zid) ≤ 1) →
      (133 / 100000 ≤ toR (zoneE1 zid) ∧ toR (zoneE1 zid) ≤ 1) →
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ T_zone →
        ‖deriv (deriv g0_func) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (zoneM2G0 zid : ℝ) ∧
        ∀ k : Fin 4, k ≠ 0 → ‖deriv (deriv (L_func k)) (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ (zoneM2L zid : ℝ)) →
      ((zoneEStep zid : ℝ) / 128 = 1 / (zoneDtDen zid : ℝ)) →
      (2 * ((zoneEStep zid : ℤ) / 2) = (zoneEStep zid : ℤ)) →
      (match zoneStepKind zid with | 0 => 2 | 1 => 4 | _ => 8) = zoneEStep zid →
      0 < (zoneEStep zid : ℤ) → 0 < zoneDtDen zid → 0 ≤ zoneM2G0 zid → 0 ≤ zoneM2L zid →
      0 ≤ ((zoneEStart zid + bLoc * 32 * zoneEStep zid : ℕ) : ℤ) - (zoneEStep zid : ℤ) / 2 →
      (∀ s < 32, ∀ τ ∈ Set.Icc (ysLeft (32 * bGlob + s)) (ysLeft (32 * bGlob + s + 1)),
        sectorPos ⟨leftDirNat 0 (32 * bGlob + s), and_seven_lt _⟩ (g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 1 (32 * bGlob + s), and_seven_lt _⟩ (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 2 (32 * bGlob + s), and_seven_lt _⟩ (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 3 (32 * bGlob + s), and_seven_lt _⟩ (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I))) ∧
      IntervalIntegrable vertIntegrand volume (ysLeft (32 * bGlob)) (ysLeft (32 * (bGlob + 1))) ∧
      (∫ τ in (ysLeft (32 * bGlob))..(ysLeft (32 * (bGlob + 1))), vertIntegrand τ) ≤
        toR (runVertBlockWith
          (mkSpecList (zoneM zid) 0 (zoneM zid)) (mkSpecList (zoneM zid) 1 (zoneM zid))
          (mkSpecList (zoneM zid) 2 (zoneM zid)) (mkSpecList (zoneM zid) 3 (zoneM zid))
          (mkTermSpec (4 * zoneM zid)) (mkTermSpec (4 * zoneM zid + 1))
          (mkTermSpec (4 * zoneM zid + 2)) (mkTermSpec (4 * zoneM zid + 3)) zid bLoc).2 := by
    intro M T_zone hMeq hM4 hM16 hT40 he0_lt hfuel13 hthi hrem hE0 hE1 hM2 hrel heven hsk hes_pos hdt_pos hmg0 hmL htlo
    have hSR : (0 : ℝ) < SR := SR_pos
    subst hMeq
    set e0 : ℕ := zoneEStart zid + bLoc * 32 * zoneEStep zid
    have hi0 := initVertClassInv (M := zoneM zid) (c := 0) (sk := zoneStepKind zid) (fuel := zoneFuel zid) (e0 := e0)
      hM4 hM16 (by omega) hfuel13 he0_lt
    have hi1 := initVertClassInv (M := zoneM zid) (c := 1) (sk := zoneStepKind zid) (fuel := zoneFuel zid) (e0 := e0)
      hM4 hM16 (by omega) hfuel13 he0_lt
    have hi2 := initVertClassInv (M := zoneM zid) (c := 2) (sk := zoneStepKind zid) (fuel := zoneFuel zid) (e0 := e0)
      hM4 hM16 (by omega) hfuel13 he0_lt
    have hi3 := initVertClassInv (M := zoneM zid) (c := 3) (sk := zoneStepKind zid) (fuel := zoneFuel zid) (e0 := e0)
      hM4 hM16 (by omega) hfuel13 he0_lt
    dsimp only at hi0 hi1 hi2 hi3
    rw [hsk] at hi0 hi1 hi2 hi3
    have hgo := runVertBlockGo_sound (zoneM zid) hM4 hM16 (zoneEStep zid : ℤ) (zoneDtDen zid)
      (zoneE0 zid) (zoneE1 zid) (zoneM2G0 zid) (zoneM2L zid) T_zone
      hes_pos hdt_pos hrel heven hmg0 hmL hT40 hrem hE0 hE1 hM2
      32 (e0 : ℤ) (leftMasks0.getD bGlob 0) (leftMasks1.getD bGlob 0) (leftMasks2.getD bGlob 0) (leftMasks3.getD bGlob 0) 0
      (initListFromSpec (zoneStepKind zid) (zoneFuel zid) e0 (mkSpecList (zoneM zid) 0 (zoneM zid)))
      (initCurFromSpec (zoneStepKind zid) (zoneFuel zid) e0 (mkTermSpec (4 * zoneM zid)))
      (initListFromSpec (zoneStepKind zid) (zoneFuel zid) e0 (mkSpecList (zoneM zid) 1 (zoneM zid)))
      (initCurFromSpec (zoneStepKind zid) (zoneFuel zid) e0 (mkTermSpec (4 * zoneM zid + 1)))
      (initListFromSpec (zoneStepKind zid) (zoneFuel zid) e0 (mkSpecList (zoneM zid) 2 (zoneM zid)))
      (initCurFromSpec (zoneStepKind zid) (zoneFuel zid) e0 (mkTermSpec (4 * zoneM zid + 2)))
      (initListFromSpec (zoneStepKind zid) (zoneFuel zid) e0 (mkSpecList (zoneM zid) 3 (zoneM zid)))
      (initCurFromSpec (zoneStepKind zid) (zoneFuel zid) e0 (mkTermSpec (4 * zoneM zid + 3)))
      (260004 / SR) (29000 / SR)
      le_rfl htlo (by simpa [e0] using hthi)
      (by positivity) (by rw [SR_val]; norm_num)
      (by positivity) (by rw [SR_val]; norm_num)
      (by simpa [e0] using hi0) (by simpa [e0] using hi1) (by simpa [e0] using hi2) (by simpa [e0] using hi3) hok
    rcases hgo with ⟨hsec, hint, hbd⟩
    have hv0 : toR 0 = 0 := by unfold toR; simp
    rw [hv0, sub_zero] at hbd
    refine ⟨?_, ?_, ?_⟩
    · intro s hs τ hτ
      have ha := ysLeft_block_eq zid bLoc s (by rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hb (by omega)
      have hb' := ysLeft_block_eq zid bLoc (s + 1) (by rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) hb (by omega)
      have hb_eq : ysLeft (32 * bGlob + s + 1) =
          (((e0 : ℤ) - (zoneEStep zid : ℤ) / 2 + (s : ℤ) * (zoneEStep zid : ℤ) : ℤ) : ℝ) / 128 + 1 / (zoneDtDen zid : ℝ) := by
        rw [show 32 * bGlob + s + 1 = 32 * (zoneBlkOff zid + bLoc) + (s + 1) by dsimp [bGlob]; omega, hb']
        have : (((e0 : ℤ) - (zoneEStep zid : ℤ) / 2 + ((s + 1 : ℕ) : ℤ) * (zoneEStep zid : ℤ) : ℤ) : ℝ) / 128 =
            (((e0 : ℤ) - (zoneEStep zid : ℤ) / 2 + (s : ℤ) * (zoneEStep zid : ℤ) : ℤ) : ℝ) / 128 + (zoneEStep zid : ℝ) / 128 := by
          push_cast; ring
        rw [this, hrel]
      rw [show 32 * bGlob + s = 32 * (zoneBlkOff zid + bLoc) + s by rfl, ha] at hτ
      rw [hb_eq] at hτ
      have hsec_s := hsec s hs τ hτ
      have h0 := hdir_eq 0 s hs; have h1 := hdir_eq 1 s hs; have h2 := hdir_eq 2 s hs; have h3 := hdir_eq 3 s hs
      simp only [leftMaskAt] at h0 h1 h2 h3
      exact ⟨by convert hsec_s.1 using 1; exact Fin.ext h0.symm,
             by convert hsec_s.2.1 using 1; exact Fin.ext h1.symm,
             by convert hsec_s.2.2.1 using 1; exact Fin.ext h2.symm,
             by convert hsec_s.2.2.2 using 1; exact Fin.ext h3.symm⟩
    · rw [hys_start, hys_end]; exact hint
    · rw [hys_start, hys_end]; exact hbd
  have hne1_vert : ∀ τ : ℝ, ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I ≠ 1 := fun τ h => by
    have := congrArg Complex.re h; simp at this; norm_num at this
  rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact hstep_match 4 4 rfl (by omega) (by omega) (by norm_num) (by simp only [zoneEStart, zoneEStep, zoneFuel]; omega)
      (by decide)
      (by simp only [zoneEStart, zoneEStep]; rw [show ((2 : ℕ) : ℤ) / 2 = 1 by decide]; have : (bLoc : ℝ) ≤ 7 := (by exact_mod_cast (show bLoc ≤ 7 by omega)); push_cast; linarith)
      (fun τ hτ0 hτ4 k => by
        have hr := sum_norm_H_em4_rem_4 (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
          (by simp [abs_of_nonneg hτ0]; exact hτ4) (hne1_vert τ) k
        simp only [zoneE0, zoneE1, toR]; rw [SR_val]; constructor <;> linarith [hr.1, hr.2])
      (by simp only [zoneE0, toR]; rw [SR_val]; norm_num) (by simp only [zoneE1, toR]; rw [SR_val]; norm_num)
      (fun τ hτ0 hτ4 => ⟨
        le_trans (norm_deriv2_g0_le_z1 (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
          (by simp [abs_of_nonneg hτ0]; linarith) (hne1_vert τ)) (by change (65 : ℝ) ≤ ((65 : ℤ) : ℝ); norm_num),
        fun k hk =>
        le_trans (norm_deriv2_L_le_z1 hk (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
          (by simp [abs_of_nonneg hτ0]; linarith) (hne1_vert τ)) (by change (26 : ℝ) ≤ ((26 : ℤ) : ℝ); norm_num)⟩)
      (by simp only [zoneEStep, zoneDtDen]; norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp only [zoneEStart, zoneEStep]; omega)
  · exact hstep_match 8 12 rfl (by omega) (by omega) (by norm_num) (by simp only [zoneEStart, zoneEStep, zoneFuel]; omega)
      (by decide)
      (by simp only [zoneEStart, zoneEStep]; rw [show ((2 : ℕ) : ℤ) / 2 = 1 by decide]; have : (bLoc : ℝ) ≤ 15 := (by exact_mod_cast (show bLoc ≤ 15 by omega)); push_cast; linarith)
      (fun τ hτ0 hτ12 k => by
        have hr := sum_norm_H_em4_rem_8 (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
          (by simp [abs_of_nonneg hτ0]; exact hτ12) (hne1_vert τ) k
        simp only [zoneE0, zoneE1, toR]; rw [SR_val]; constructor <;> linarith [hr.1, hr.2])
      (by simp only [zoneE0, toR]; rw [SR_val]; norm_num) (by simp only [zoneE1, toR]; rw [SR_val]; norm_num)
      (fun τ hτ0 hτ12 => ⟨
        le_trans (norm_deriv2_g0_le_z1 (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
          (by simp [abs_of_nonneg hτ0]; linarith) (hne1_vert τ)) (by change (65 : ℝ) ≤ ((65 : ℤ) : ℝ); norm_num),
        fun k hk =>
        le_trans (norm_deriv2_L_le_z1 hk (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
          (by simp [abs_of_nonneg hτ0]; linarith) (hne1_vert τ)) (by change (26 : ℝ) ≤ ((26 : ℤ) : ℝ); norm_num)⟩)
      (by simp only [zoneEStep, zoneDtDen]; norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp only [zoneEStart, zoneEStep]; omega)
  · exact hstep_match 12 20 rfl (by omega) (by omega) (by norm_num) (by simp only [zoneEStart, zoneEStep, zoneFuel]; omega)
      (by decide)
      (by simp only [zoneEStart, zoneEStep]; rw [show ((4 : ℕ) : ℤ) / 2 = 2 by decide]; have : (bLoc : ℝ) ≤ 7 := (by exact_mod_cast (show bLoc ≤ 7 by omega)); push_cast; linarith)
      (fun τ hτ0 hτ20 k => by
        have hr := sum_norm_H_em4_rem_12 (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
          (by simp [abs_of_nonneg hτ0]; exact hτ20) (hne1_vert τ) k
        simp only [zoneE0, zoneE1, toR]; rw [SR_val]; constructor <;> linarith [hr.1, hr.2])
      (by simp only [zoneE0, toR]; rw [SR_val]; norm_num) (by simp only [zoneE1, toR]; rw [SR_val]; norm_num)
      (fun τ hτ0 hτ20 => ⟨by
          by_cases h12 : τ ≤ 12
          · exact le_trans (norm_deriv2_g0_le_z1 (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
              (by simp [abs_of_nonneg hτ0]; exact h12) (hne1_vert τ)) (by change (65 : ℝ) ≤ ((66 : ℤ) : ℝ); norm_num)
          · exact le_trans (norm_deriv2_g0_le_z2 (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
              (by simp [abs_of_nonneg hτ0]; linarith) (by simp [abs_of_nonneg hτ0]; linarith))
              (by change (66 : ℝ) ≤ ((66 : ℤ) : ℝ); norm_num),
        fun k hk =>
        le_trans (norm_deriv2_L_le_z2 hk (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
          (by simp [abs_of_nonneg hτ0]; linarith) (hne1_vert τ)) (by change (60 : ℝ) ≤ ((60 : ℤ) : ℝ); norm_num)⟩)
      (by simp only [zoneEStep, zoneDtDen]; norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp only [zoneEStart, zoneEStep]; omega)
  · exact hstep_match 16 40 rfl (by omega) (by omega) le_rfl (by simp only [zoneEStart, zoneEStep, zoneFuel]; omega)
      (by decide)
      (by simp only [zoneEStart, zoneEStep]; rw [show ((8 : ℕ) : ℤ) / 2 = 4 by decide]; have : (bLoc : ℝ) ≤ 9 := (by exact_mod_cast (show bLoc ≤ 9 by omega)); push_cast; linarith)
      (fun τ hτ0 hτ40 k => by
        have hr := sum_norm_H_em4_rem_16 (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
          (by simp [abs_of_nonneg hτ0]; exact hτ40) (hne1_vert τ) k
        simp only [zoneE0, zoneE1, toR]; rw [SR_val]; constructor <;> linarith [hr.1, hr.2])
      (by simp only [zoneE0, toR]; rw [SR_val]; norm_num) (by simp only [zoneE1, toR]; rw [SR_val]; norm_num)
      (fun τ hτ0 hτ40 => ⟨by
          by_cases h12 : τ ≤ 12
          · exact le_trans (norm_deriv2_g0_le_z1 (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
              (by simp [abs_of_nonneg hτ0]; exact h12) (hne1_vert τ)) (by change (65 : ℝ) ≤ ((66 : ℤ) : ℝ); norm_num)
          · exact le_trans (norm_deriv2_g0_le_z2 (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
              (by simp [abs_of_nonneg hτ0]; linarith) (by simp [abs_of_nonneg hτ0]; linarith))
              (by change (66 : ℝ) ≤ ((66 : ℤ) : ℝ); norm_num),
        fun k hk =>
        le_trans (norm_deriv2_L_le_z2 hk (s := ((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) (by simp) (by simp; norm_num)
          (by simp [abs_of_nonneg hτ0]; linarith) (hne1_vert τ)) (by change (60 : ℝ) ≤ ((60 : ℤ) : ℝ); norm_num)⟩)
      (by simp only [zoneEStep, zoneDtDen]; norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp only [zoneEStart, zoneEStep]; omega)

private lemma runVertRangeGo_sound (s0 s1 s2 s3 : List TermSpec) (bs0 bs1 bs2 bs3 : TermSpec)
    (zid bStart : ℕ)
    (hblk_sound : ∀ bLoc : ℕ,
      ((zid = 0 ∧ bLoc < 8) ∨ (zid = 1 ∧ bLoc < 16) ∨ (zid = 2 ∧ bLoc < 8) ∨ (zid = 3 ∧ bLoc < 10)) →
      (runVertBlockWith s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bLoc).1 = true →
      let bGlob := zoneBlkOff zid + bLoc
      (∀ s < 32, ∀ τ ∈ Set.Icc (ysLeft (32 * bGlob + s)) (ysLeft (32 * bGlob + s + 1)),
        sectorPos ⟨leftDirNat 0 (32 * bGlob + s), and_seven_lt _⟩ (g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 1 (32 * bGlob + s), and_seven_lt _⟩ (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 2 (32 * bGlob + s), and_seven_lt _⟩ (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 3 (32 * bGlob + s), and_seven_lt _⟩ (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I))) ∧
      IntervalIntegrable vertIntegrand volume (ysLeft (32 * bGlob)) (ysLeft (32 * (bGlob + 1))) ∧
      (∫ τ in (ysLeft (32 * bGlob))..(ysLeft (32 * (bGlob + 1))), vertIntegrand τ) ≤
        toR (runVertBlockWith s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bLoc).2) :
    ∀ (c : ℕ) (acc : ℤ),
      ((zid = 0 ∧ bStart + c ≤ 8) ∨ (zid = 1 ∧ bStart + c ≤ 16) ∨
       (zid = 2 ∧ bStart + c ≤ 8) ∨ (zid = 3 ∧ bStart + c ≤ 10)) →
      (runVertRangeGo s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart c acc).1 = true →
      let g0 := zoneBlkOff zid + bStart
      (∀ k < c, ∀ s < 32, ∀ τ ∈ Set.Icc (ysLeft (32 * (g0 + k) + s)) (ysLeft (32 * (g0 + k) + s + 1)),
        sectorPos ⟨leftDirNat 0 (32 * (g0 + k) + s), and_seven_lt _⟩ (g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 1 (32 * (g0 + k) + s), and_seven_lt _⟩ (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 2 (32 * (g0 + k) + s), and_seven_lt _⟩ (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 3 (32 * (g0 + k) + s), and_seven_lt _⟩ (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I))) ∧
      IntervalIntegrable vertIntegrand volume (ysLeft (32 * g0)) (ysLeft (32 * (g0 + c))) ∧
      (∫ τ in (ysLeft (32 * g0))..(ysLeft (32 * (g0 + c))), vertIntegrand τ) ≤
        toR (runVertRangeGo s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart c acc).2 - toR acc := by
  intro c
  induction c with
  | zero =>
    intro acc _ _
    rw [runVertRangeGo_zero]
    simp only [add_zero, intervalIntegral.integral_same, sub_self, le_refl, and_true,
      Nat.not_lt_zero, false_implies, implies_true, true_and]
    exact IntervalIntegrable.refl
  | succ c ih =>
    intro acc hlim hok_c
    rcases hblk : runVertBlockWith s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid (bStart + c) with ⟨ok1, v1⟩
    rw [runVertRangeGo_succ s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart c acc ok1 v1 hblk] at hok_c
    have hok1 : ok1 = true := by
      rcases Bool.eq_false_or_eq_true ok1 with ht | hf
      · exact ht
      · rw [hf] at hok_c; simp at hok_c
    rw [hok1, if_pos rfl] at hok_c
    have hstep_eq : runVertRangeGo s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart (c + 1) acc =
        runVertRangeGo s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart c (acc + v1) := by
      rw [runVertRangeGo_succ s0 s1 s2 s3 bs0 bs1 bs2 bs3 zid bStart c acc ok1 v1 hblk, hok1, if_pos rfl]
    have hb_lim : (zid = 0 ∧ bStart + c < 8) ∨ (zid = 1 ∧ bStart + c < 16) ∨
        (zid = 2 ∧ bStart + c < 8) ∨ (zid = 3 ∧ bStart + c < 10) := by
      rcases hlim with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> [left; right; right; right]
      · exact ⟨rfl, by omega⟩
      · left; exact ⟨rfl, by omega⟩
      · right; left; exact ⟨rfl, by omega⟩
      · right; right; exact ⟨rfl, by omega⟩
    have hc_lim : (zid = 0 ∧ bStart + c ≤ 8) ∨ (zid = 1 ∧ bStart + c ≤ 16) ∨
        (zid = 2 ∧ bStart + c ≤ 8) ∨ (zid = 3 ∧ bStart + c ≤ 10) := by
      rcases hlim with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> [left; right; right; right]
      · exact ⟨rfl, by omega⟩
      · left; exact ⟨rfl, by omega⟩
      · right; left; exact ⟨rfl, by omega⟩
      · right; right; exact ⟨rfl, by omega⟩
    have hblk_s := hblk_sound (bStart + c) hb_lim (by rw [hblk]; exact hok1)
    rw [hblk] at hblk_s
    have hrec := ih (acc + v1) hc_lim hok_c
    have hg_eq : zoneBlkOff zid + (bStart + c) = zoneBlkOff zid + bStart + c := by omega
    dsimp only at hblk_s hrec ⊢
    rw [hg_eq] at hblk_s
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hrec.1 k hlt
      · exact hblk_s.1
    · exact hrec.2.1.trans (by simpa [show zoneBlkOff zid + bStart + (c + 1) = zoneBlkOff zid + bStart + c + 1 by omega] using hblk_s.2.1)
    · rw [show zoneBlkOff zid + bStart + (c + 1) = zoneBlkOff zid + bStart + c + 1 by omega,
        ← intervalIntegral.integral_add_adjacent_intervals hrec.2.1 hblk_s.2.1]
      have hadd : toR (acc + v1) = toR acc + toR v1 := by unfold toR; push_cast; ring
      linarith [hrec.2.2, hblk_s.2.2]

private lemma checkVertChunk_sound (zid bStart count : ℕ) (vCap : ℤ)
    (hlim : (zid = 0 ∧ bStart + count ≤ 8) ∨ (zid = 1 ∧ bStart + count ≤ 16) ∨
            (zid = 2 ∧ bStart + count ≤ 8) ∨ (zid = 3 ∧ bStart + count ≤ 10))
    (hok : checkVertChunk zid bStart count vCap = true) :
    let g0 := zoneBlkOff zid + bStart
    (∀ k < count, ∀ s < 32, ∀ τ ∈ Set.Icc (ysLeft (32 * (g0 + k) + s)) (ysLeft (32 * (g0 + k) + s + 1)),
      sectorPos ⟨leftDirNat 0 (32 * (g0 + k) + s), and_seven_lt _⟩ (g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨leftDirNat 1 (32 * (g0 + k) + s), and_seven_lt _⟩ (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨leftDirNat 2 (32 * (g0 + k) + s), and_seven_lt _⟩ (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨leftDirNat 3 (32 * (g0 + k) + s), and_seven_lt _⟩ (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I))) ∧
    IntervalIntegrable vertIntegrand volume (ysLeft (32 * g0)) (ysLeft (32 * (g0 + count))) ∧
    (∫ τ in (ysLeft (32 * g0))..(ysLeft (32 * (g0 + count))), vertIntegrand τ) ≤ toR vCap := by
  intro g0
  unfold checkVertChunk at hok
  dsimp only at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hr_ok, hr_le⟩
  have ⟨hsec, hint, hbd⟩ := runVertRangeGo_sound
    (mkSpecList (zoneM zid) 0 (zoneM zid)) (mkSpecList (zoneM zid) 1 (zoneM zid))
    (mkSpecList (zoneM zid) 2 (zoneM zid)) (mkSpecList (zoneM zid) 3 (zoneM zid))
    (mkTermSpec (4 * zoneM zid)) (mkTermSpec (4 * zoneM zid + 1))
    (mkTermSpec (4 * zoneM zid + 2)) (mkTermSpec (4 * zoneM zid + 3))
    zid bStart (fun bLoc hb hokb => runVertBlockWith_sound zid bLoc hb hokb)
    count 0 hlim hr_ok
  have hv0 : toR 0 = 0 := by unfold toR; simp
  have hleR : toR (runVertRangeGo
    (mkSpecList (zoneM zid) 0 (zoneM zid)) (mkSpecList (zoneM zid) 1 (zoneM zid))
    (mkSpecList (zoneM zid) 2 (zoneM zid)) (mkSpecList (zoneM zid) 3 (zoneM zid))
    (mkTermSpec (4 * zoneM zid)) (mkTermSpec (4 * zoneM zid + 1))
    (mkTermSpec (4 * zoneM zid + 2)) (mkTermSpec (4 * zoneM zid + 3))
    zid bStart count 0).2 ≤ toR vCap :=
    div_le_div_of_nonneg_right (by exact_mod_cast hr_le) SR_pos.le
  exact ⟨hsec, hint, by linarith⟩

-- Top edge marching soundness (27 steps along σ ∈ [13/20, 2], t = 40)

private lemma runTopGo_one_step (sig_num : ℤ) (m0 m1 m2 m3 : ℕ)
    (l0 : List TopCur) (b0 : TopCur) (l1 : List TopCur) (b1 : TopCur)
    (l2 : List TopCur) (b2 : TopCur) (l3 : List TopCur) (b3 : TopCur)
    (h0 h1 h2 h3 : H4)
    (l0' l1' l2' l3' : List TopCur) (b0' b1' b2' b3' : TopCur)
    (ez ebd : ℝ)
    (hsn27 : 27 ≤ sig_num) (hsn79 : sig_num ≤ 79)
    (hez0 : 0 ≤ ez) (hez_cur : ez ≤ 270000 / SR)
    (hebd0 : 0 ≤ ebd) (hebd_cur : ebd ≤ 50000 / SR)
    (hi0 : TopClassInv 0 ((sig_num : ℝ) / 40) ez ebd l0 b0)
    (hi1 : TopClassInv 1 ((sig_num : ℝ) / 40) ez ebd l1 b1)
    (hi2 : TopClassInv 2 ((sig_num : ℝ) / 40) ez ebd l2 b2)
    (hi3 : TopClassInv 3 ((sig_num : ℝ) / 40) ez ebd l3 b3)
    (hs0_def : stepTopClass 129 l0 b0 (sig_num * step40S) = (h0, l0', b0'))
    (hs1_def : stepTopClass 131 l1 b1 (sig_num * step40S) = (h1, l1', b1'))
    (hs2_def : stepTopClass 133 l2 b2 (sig_num * step40S) = (h2, l2', b2'))
    (hs3_def : stepTopClass 135 l3 b3 (sig_num * step40S) = (h3, l3', b3'))
    (hok0 : checkTopFunc true (m0 &&& 7)
      (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
        (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).r
      (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
        (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).i
      (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
        (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).dr
      (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
        (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).di = true)
    (hok1 : checkTopFunc false (m1 &&& 7)
      (h0.r - h1.r + h2.r - h3.r) (h0.i - h1.i + h2.i - h3.i)
      (h0.dr - h1.dr + h2.dr - h3.dr) (h0.di - h1.di + h2.di - h3.di) = true)
    (hok2 : checkTopFunc false (m2 &&& 7)
      (h0.r - h1.r - h2.r + h3.r) (h0.i - h1.i - h2.i + h3.i)
      (h0.dr - h1.dr - h2.dr + h3.dr) (h0.di - h1.di - h2.di + h3.di) = true)
    (hok3 : checkTopFunc false (m3 &&& 7)
      (h0.r + h1.r - h2.r - h3.r) (h0.i + h1.i - h2.i - h3.i)
      (h0.dr + h1.dr - h2.dr - h3.dr) (h0.di + h1.di - h2.di - h3.di) = true) :
    (∀ σ ∈ Set.Icc (((sig_num - 1 : ℤ) : ℝ) / 40) (((sig_num - 1 : ℤ) : ℝ) / 40 + 1 / 20),
      (sectorPos ⟨m0 &&& 7, and_seven_lt _⟩ (g0_func ((σ : ℂ) + (40 : ℂ) * I)) ∧
       sectorPos ⟨m1 &&& 7, and_seven_lt _⟩ (L_func 1 ((σ : ℂ) + (40 : ℂ) * I)) ∧
       sectorPos ⟨m2 &&& 7, and_seven_lt _⟩ (L_func 2 ((σ : ℂ) + (40 : ℂ) * I)) ∧
       sectorPos ⟨m3 &&& 7, and_seven_lt _⟩ (L_func 3 ((σ : ℂ) + (40 : ℂ) * I))) ∧
      ∀ k : Fin 4, ‖deriv (L_func k) ((σ : ℂ) + (40 : ℂ) * I) / L_func k ((σ : ℂ) + (40 : ℂ) * I)‖ ≤ 10) ∧
    TopClassInv 0 (((sig_num + 2 : ℤ) : ℝ) / 40) (ez + 4 / SR) (ebd + 4 / SR) l0' b0' ∧
    TopClassInv 1 (((sig_num + 2 : ℤ) : ℝ) / 40) (ez + 4 / SR) (ebd + 4 / SR) l1' b1' ∧
    TopClassInv 2 (((sig_num + 2 : ℤ) : ℝ) / 40) (ez + 4 / SR) (ebd + 4 / SR) l2' b2' ∧
    TopClassInv 3 (((sig_num + 2 : ℤ) : ℝ) / 40) (ez + 4 / SR) (ebd + 4 / SR) l3' b3' := by
  set sig : ℤ := sig_num * step40S
  set l0r := h0.r + h1.r + h2.r + h3.r; set l0i := h0.i + h1.i + h2.i + h3.i
  set l0dr := h0.dr + h1.dr + h2.dr + h3.dr; set l0di := h0.di + h1.di + h2.di + h3.di
  set g0 := toG0 sig (40 * S) l0r l0i l0dr l0di
  set l1r := h0.r - h1.r + h2.r - h3.r; set l1i := h0.i - h1.i + h2.i - h3.i
  set l1dr := h0.dr - h1.dr + h2.dr - h3.dr; set l1di := h0.di - h1.di + h2.di - h3.di
  set l2r := h0.r - h1.r - h2.r + h3.r; set l2i := h0.i - h1.i - h2.i + h3.i
  set l2dr := h0.dr - h1.dr - h2.dr + h3.dr; set l2di := h0.di - h1.di - h2.di + h3.di
  set l3r := h0.r + h1.r - h2.r - h3.r; set l3i := h0.i + h1.i - h2.i - h3.i
  set l3dr := h0.dr + h1.dr - h2.dr - h3.dr; set l3di := h0.di + h1.di - h2.di - h3.di
  set σm : ℝ := (sig_num : ℝ) / 40
  have hσm_lo : 13 / 20 ≤ σm - 1 / 40 := by
    dsimp [σm]; have : (27 : ℝ) ≤ (sig_num : ℝ) := by exact_mod_cast hsn27
    linarith
  have hσm_hi : σm + 1 / 40 ≤ 2 := by
    dsimp [σm]
    have : (sig_num : ℝ) ≤ 79 := by exact_mod_cast hsn79
    linarith
  have hσ1 : 13 / 20 ≤ σm := by linarith
  have hσ2 : σm ≤ 2 := by linarith
  have hs0_ok := stepTopClass_sound (c := 0) (by omega) hσ1 hσ2 (toR_step40S sig_num) hez0 hez_cur hebd0 hebd_cur hi0
  have hs1_ok := stepTopClass_sound (c := 1) (by omega) hσ1 hσ2 (toR_step40S sig_num) hez0 hez_cur hebd0 hebd_cur hi1
  have hs2_ok := stepTopClass_sound (c := 2) (by omega) hσ1 hσ2 (toR_step40S sig_num) hez0 hez_cur hebd0 hebd_cur hi2
  have hs3_ok := stepTopClass_sound (c := 3) (by omega) hσ1 hσ2 (toR_step40S sig_num) hez0 hez_cur hebd0 hebd_cur hi3
  dsimp only at hs0_ok hs1_ok hs2_ok hs3_ok
  rw [show (128 + (2 * ((0 : ℕ) : ℤ) + 1) : ℤ) = 129 by norm_num] at hs0_ok
  rw [show (128 + (2 * ((1 : ℕ) : ℤ) + 1) : ℤ) = 131 by norm_num] at hs1_ok
  rw [show (128 + (2 * ((2 : ℕ) : ℤ) + 1) : ℤ) = 133 by norm_num] at hs2_ok
  rw [show (128 + (2 * ((3 : ℕ) : ℤ) + 1) : ℤ) = 135 by norm_num] at hs3_ok
  dsimp only [sig] at hs0_def hs1_def hs2_def hs3_def
  rw [hs0_def] at hs0_ok; rw [hs1_def] at hs1_ok; rw [hs2_def] at hs2_ok; rw [hs3_def] at hs3_ok
  dsimp only at hs0_ok hs1_ok hs2_ok hs3_ok
  set s_m : ℂ := (σm : ℂ) + (40 : ℂ) * I
  have hsm1 : s_m ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s_m] at this
  have hrem := sum_norm_H_em4_rem_16 (s := s_m) (by simp [s_m]; exact hσ1) (by simp [s_m]; exact hσ2) (by simp [s_m]) hsm1
  have hcomb := combine_4classes_err (M := 16) (s := s_m)
    ⟨hs0_ok.1, hs0_ok.2.1⟩ ⟨hs1_ok.1, hs1_ok.2.1⟩ ⟨hs2_ok.1, hs2_ok.2.1⟩ ⟨hs3_ok.1, hs3_ok.2.1⟩
    (fun k => (hrem k).1) (fun k => (hrem k).2)
  have hq3_m : ‖(s_m - 1)⁻¹‖ ≤ 3 := by
    rw [norm_inv, inv_eq_one_div]
    have him : 40 ≤ ‖s_m - 1‖ := by have := Complex.im_le_norm (s_m - 1); simp [s_m] at this; linarith
    exact le_trans (one_div_le_one_div_of_le (by norm_num) him) (by norm_num)
  have hL0_coarse := L_func0_coarse_bounds (s := s_m) (by simp [s_m]; exact hσ1) (by simp [s_m]; exact hσ2)
    (by simp [s_m]) hsm1 hq3_m
  have h40_toR : toR (40 * S) = 40 := by unfold toR; rw [SR_val]; unfold S; norm_num
  have hg0_err := toG0_approx (sig := sig) (t := 40 * S) (lr := l0r) (li := l0i) (ldr := l0dr) (ldi := l0di)
    (s := s_m) (e0 := 4149 / 100000) (e1 := 21799 / 100000)
    (by simpa [s_m] using toR_step40S sig_num) (by simpa [s_m] using h40_toR)
    (by simp [s_m]; exact hσ1) hsm1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [hcomb.1.1]) (by linarith [hcomb.1.2]) hL0_coarse.1 hL0_coarse.2
  dsimp only at hg0_err
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_mem : ∀ σ ∈ Set.Icc (σm - 1 / 40) (σm + 1 / 40), (σ : ℂ) + (40 : ℂ) * I ∈ {z : ℂ | 0 < z.re} := by
    intro σ hσ; simp; linarith [hσ.1]
  have hE0_eq : toR 41500000000 = 415 / 10000 := by unfold toR; rw [SR_val]; norm_num
  have hE1_eq : toR 218000000000 = 218 / 1000 := by unfold toR; rw [SR_val]; norm_num
  have hE1g_eq : toR 259500000000 = 2595 / 10000 := by unfold toR; rw [SR_val]; norm_num
  have hc0 := checkTopFunc_sound hU_open (fun z hz => (g0_func_differentiableAt hz).differentiableWithinAt)
    (isG0 := true) (σm := σm) (d := m0 &&& 7) (and_seven_lt m0) hU_mem
    (fun σ hσ => by
      simpa using norm_deriv2_g0_le_z2 (s := (σ : ℂ) + (40 : ℂ) * I)
        (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) (by simp; norm_num) (by simp))
    (by rw [hE0_eq]; linarith [hg0_err.1]) (by simp only [↓reduceIte, hE1g_eq]; linarith [hg0_err.2]) hok0
  have hc1 := checkTopFunc_sound hU_open (fun z hz => (L_func_differentiableAt (k := 1) (by decide) hz).differentiableWithinAt)
    (isG0 := false) (σm := σm) (d := m1 &&& 7) (and_seven_lt m1) hU_mem
    (fun σ hσ => by
      simpa using norm_deriv2_L_le_z2 (k := 1) (by decide) (s := (σ : ℂ) + (40 : ℂ) * I)
        (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) (by simp)
        (fun h => by have := congrArg Complex.im h; simp at this))
    (by rw [hE0_eq]; linarith [hcomb.2.1.1]) (by simp only [Bool.false_eq_true, ↓reduceIte, hE1_eq]; linarith [hcomb.2.1.2]) hok1
  have hc2 := checkTopFunc_sound hU_open (fun z hz => (L_func_differentiableAt (k := 2) (by decide) hz).differentiableWithinAt)
    (isG0 := false) (σm := σm) (d := m2 &&& 7) (and_seven_lt m2) hU_mem
    (fun σ hσ => by
      simpa using norm_deriv2_L_le_z2 (k := 2) (by decide) (s := (σ : ℂ) + (40 : ℂ) * I)
        (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) (by simp)
        (fun h => by have := congrArg Complex.im h; simp at this))
    (by rw [hE0_eq]; linarith [hcomb.2.2.1.1]) (by simp only [Bool.false_eq_true, ↓reduceIte, hE1_eq]; linarith [hcomb.2.2.1.2]) hok2
  have hc3 := checkTopFunc_sound hU_open (fun z hz => (L_func_differentiableAt (k := 3) (by decide) hz).differentiableWithinAt)
    (isG0 := false) (σm := σm) (d := m3 &&& 7) (and_seven_lt m3) hU_mem
    (fun σ hσ => by
      simpa using norm_deriv2_L_le_z2 (k := 3) (by decide) (s := (σ : ℂ) + (40 : ℂ) * I)
        (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) (by simp)
        (fun h => by have := congrArg Complex.im h; simp at this))
    (by rw [hE0_eq]; linarith [hcomb.2.2.2.1]) (by simp only [Bool.false_eq_true, ↓reduceIte, hE1_eq]; linarith [hcomb.2.2.2.2]) hok3
  have hnext : σm + 1 / 20 = ((sig_num + 2 : ℤ) : ℝ) / 40 := by dsimp [σm]; push_cast; ring
  rw [hnext] at hs0_ok hs1_ok hs2_ok hs3_ok
  refine ⟨?_, hs0_ok.2.2, hs1_ok.2.2, hs2_ok.2.2, hs3_ok.2.2⟩
  intro σ hσ
  have hlo : ((sig_num - 1 : ℤ) : ℝ) / 40 = σm - 1 / 40 := by dsimp [σm]; push_cast; ring
  have hhi : ((sig_num - 1 : ℤ) : ℝ) / 40 + 1 / 20 = σm + 1 / 40 := by dsimp [σm]; push_cast; ring
  rw [hhi, hlo] at hσ
  refine ⟨⟨(hc0 σ hσ).1, (hc1 σ hσ).1, (hc2 σ hσ).1, (hc3 σ hσ).1⟩, ?_⟩
  intro k
  fin_cases k
  · set z : ℂ := (σ : ℂ) + (40 : ℂ) * I
    change ‖deriv (L_func 0) z / L_func 0 z‖ ≤ 10
    have hz1 : z ≠ 1 := fun h => by have := congrArg Complex.im h; simp [z] at this
    have hrel := deriv_L_func0_div_eq (s := z) (by simp [z]; linarith [hσ.1]) hz1 (sectorPos_ne_zero (hc0 σ hσ).1)
    rw [hrel]
    have htri := norm_sub_le (deriv g0_func z / g0_func z) ((2 : ℂ) / (z ^ 2 - 1))
    have hsq : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
    have hm1 : 40 ≤ ‖z - 1‖ := by have := Complex.im_le_norm (z - 1); simp [z] at this; linarith
    have hp1 : 40 ≤ ‖z + 1‖ := by have := Complex.im_le_norm (z + 1); simp [z] at this; linarith
    have h2z : ‖(2 : ℂ) / (z ^ 2 - 1)‖ ≤ 2 / 1600 := by
      rw [hsq, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (le_trans (by norm_num : (1600 : ℝ) ≤ 40 * 40) (mul_le_mul hm1 hp1 (by norm_num) (by linarith)))
    have hg0_bd := (hc0 σ hσ).2
    simp only [↓reduceIte] at hg0_bd
    linarith
  · simpa using (hc1 σ hσ).2
  · simpa using (hc2 σ hσ).2
  · simpa using (hc3 σ hσ).2

private lemma runTopGo_sound :
    ∀ (rem : ℕ) (sig_num : ℤ) (m0 m1 m2 m3 : ℕ)
      (l0 : List TopCur) (b0 : TopCur) (l1 : List TopCur) (b1 : TopCur)
      (l2 : List TopCur) (b2 : TopCur) (l3 : List TopCur) (b3 : TopCur)
      (ez ebd : ℝ),
      27 ≤ sig_num →
      sig_num + 2 * (rem : ℤ) ≤ 81 →
      0 ≤ ez → ez + (rem : ℝ) * (4 / SR) ≤ 270000 / SR →
      0 ≤ ebd → ebd + (rem : ℝ) * (4 / SR) ≤ 50000 / SR →
      TopClassInv 0 ((sig_num : ℝ) / 40) ez ebd l0 b0 →
      TopClassInv 1 ((sig_num : ℝ) / 40) ez ebd l1 b1 →
      TopClassInv 2 ((sig_num : ℝ) / 40) ez ebd l2 b2 →
      TopClassInv 3 ((sig_num : ℝ) / 40) ez ebd l3 b3 →
      runTopGo rem sig_num m0 m1 m2 m3 l0 b0 l1 b1 l2 b2 l3 b3 = true →
      ∀ s < rem,
        let a_s : ℝ := ((sig_num - 1 + 2 * (s : ℤ) : ℤ) : ℝ) / 40
        let b_s : ℝ := a_s + 1 / 20
        ∀ σ ∈ Set.Icc a_s b_s,
          (sectorPos ⟨(m0 >>> (3 * s)) &&& 7, and_seven_lt _⟩ (g0_func ((σ : ℂ) + (40 : ℂ) * I)) ∧
           sectorPos ⟨(m1 >>> (3 * s)) &&& 7, and_seven_lt _⟩ (L_func 1 ((σ : ℂ) + (40 : ℂ) * I)) ∧
           sectorPos ⟨(m2 >>> (3 * s)) &&& 7, and_seven_lt _⟩ (L_func 2 ((σ : ℂ) + (40 : ℂ) * I)) ∧
           sectorPos ⟨(m3 >>> (3 * s)) &&& 7, and_seven_lt _⟩ (L_func 3 ((σ : ℂ) + (40 : ℂ) * I))) ∧
          ∀ k : Fin 4, ‖deriv (L_func k) ((σ : ℂ) + (40 : ℂ) * I) / L_func k ((σ : ℂ) + (40 : ℂ) * I)‖ ≤ 10 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s hs; exact absurd hs (Nat.not_lt_zero _)
  | succ rem ih =>
    intro sig_num m0 m1 m2 m3 l0 b0 l1 b1 l2 b2 l3 b3 ez ebd
      hsn27 hsn81 hez0 hez_hi hebd0 hebd_hi hi0 hi1 hi2 hi3 hok
    rw [runTopGo] at hok; dsimp only at hok
    rcases hs0 : stepTopClass 129 l0 b0 (sig_num * step40S) with ⟨h0, l0', b0'⟩
    rcases hs1 : stepTopClass 131 l1 b1 (sig_num * step40S) with ⟨h1, l1', b1'⟩
    rcases hs2 : stepTopClass 133 l2 b2 (sig_num * step40S) with ⟨h2, l2', b2'⟩
    rcases hs3 : stepTopClass 135 l3 b3 (sig_num * step40S) with ⟨h3, l3', b3'⟩
    rw [hs0, hs1, hs2, hs3] at hok; dsimp only at hok
    have hcond :
      (checkTopFunc true (m0 &&& 7)
        (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
          (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).r
        (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
          (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).i
        (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
          (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).dr
        (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
          (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).di &&
       checkTopFunc false (m1 &&& 7)
        (h0.r - h1.r + h2.r - h3.r) (h0.i - h1.i + h2.i - h3.i)
        (h0.dr - h1.dr + h2.dr - h3.dr) (h0.di - h1.di + h2.di - h3.di) &&
       checkTopFunc false (m2 &&& 7)
        (h0.r - h1.r - h2.r + h3.r) (h0.i - h1.i - h2.i + h3.i)
        (h0.dr - h1.dr - h2.dr + h3.dr) (h0.di - h1.di - h2.di + h3.di) &&
       checkTopFunc false (m3 &&& 7)
        (h0.r + h1.r - h2.r - h3.r) (h0.i + h1.i - h2.i - h3.i)
        (h0.dr + h1.dr - h2.dr - h3.dr) (h0.di + h1.di - h2.di - h3.di)) = true := by
      rcases Bool.eq_false_or_eq_true
        (checkTopFunc true (m0 &&& 7)
          (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
            (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).r
          (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
            (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).i
          (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
            (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).dr
          (toG0 (sig_num * step40S) (40 * S) (h0.r + h1.r + h2.r + h3.r) (h0.i + h1.i + h2.i + h3.i)
            (h0.dr + h1.dr + h2.dr + h3.dr) (h0.di + h1.di + h2.di + h3.di)).di &&
         checkTopFunc false (m1 &&& 7)
          (h0.r - h1.r + h2.r - h3.r) (h0.i - h1.i + h2.i - h3.i)
          (h0.dr - h1.dr + h2.dr - h3.dr) (h0.di - h1.di + h2.di - h3.di) &&
         checkTopFunc false (m2 &&& 7)
          (h0.r - h1.r - h2.r + h3.r) (h0.i - h1.i - h2.i + h3.i)
          (h0.dr - h1.dr - h2.dr + h3.dr) (h0.di - h1.di - h2.di + h3.di) &&
         checkTopFunc false (m3 &&& 7)
          (h0.r + h1.r - h2.r - h3.r) (h0.i + h1.i - h2.i - h3.i)
          (h0.dr + h1.dr - h2.dr - h3.dr) (h0.di + h1.di - h2.di - h3.di)) with ht | hf
      · exact ht
      · rw [hf] at hok; simp at hok
    rw [hcond, if_pos rfl] at hok
    simp only [Bool.and_eq_true] at hcond
    rcases hcond with ⟨⟨⟨hok0, hok1⟩, hok2⟩, hok3⟩
    have hez_cur : ez ≤ 270000 / SR := by
      have : (0 : ℝ) ≤ ((rem + 1 : ℕ) : ℝ) * (4 / SR) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) SR_pos.le)
      linarith
    have hebd_cur : ebd ≤ 50000 / SR := by
      have : (0 : ℝ) ≤ ((rem + 1 : ℕ) : ℝ) * (4 / SR) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) SR_pos.le)
      linarith
    have hstep := runTopGo_one_step sig_num m0 m1 m2 m3 l0 b0 l1 b1 l2 b2 l3 b3
      h0 h1 h2 h3 l0' l1' l2' l3' b0' b1' b2' b3' ez ebd
      hsn27 (by omega) hez0 hez_cur hebd0 hebd_cur hi0 hi1 hi2 hi3
      hs0 hs1 hs2 hs3 hok0 hok1 hok2 hok3
    have hrec := ih (sig_num + 2) (m0 >>> 3) (m1 >>> 3) (m2 >>> 3) (m3 >>> 3)
      l0' b0' l1' b1' l2' b2' l3' b3' (ez + 4 / SR) (ebd + 4 / SR)
      (by omega) (by omega)
      (add_nonneg hez0 (div_nonneg (by norm_num) SR_pos.le))
      (by have : (ez + 4 / SR) + (rem : ℝ) * (4 / SR) = ez + ((rem + 1 : ℕ) : ℝ) * (4 / SR) := by push_cast; ring
          linarith [hez_hi])
      (add_nonneg hebd0 (div_nonneg (by norm_num) SR_pos.le))
      (by have : (ebd + 4 / SR) + (rem : ℝ) * (4 / SR) = ebd + ((rem + 1 : ℕ) : ℝ) * (4 / SR) := by push_cast; ring
          linarith [hebd_hi])
      hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2 hok
    intro s hs
    cases s with
    | zero =>
      simp only [Nat.shiftRight_zero, Nat.cast_zero, mul_zero, add_zero]
      exact hstep.1
    | succ s' =>
      have h1 := hrec s' (by omega)
      simp only [shiftRight_three_add] at h1
      have ha_eq : ((sig_num - 1 + 2 * ((s' + 1 : ℕ) : ℤ) : ℤ) : ℝ) / 40 =
          ((sig_num + 2 - 1 + 2 * (s' : ℤ) : ℤ) : ℝ) / 40 := by congr 1; push_cast; ring
      intro a_s b_s σ hσ; dsimp only [a_s, b_s] at hσ; rw [ha_eq] at hσ; exact h1 σ hσ

-- ### 6. Winding Number Bridge and Exported Analytic Certificates

private lemma all_vert_chunks_sound :
    (∀ j : Fin 1344, ∀ τ ∈ Set.Icc (ysLeft j.val) (ysLeft (j.val + 1)),
      sectorPos ⟨leftDirNat 0 j.val, and_seven_lt _⟩ (g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨leftDirNat 1 j.val, and_seven_lt _⟩ (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨leftDirNat 2 j.val, and_seven_lt _⟩ (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
      sectorPos ⟨leftDirNat 3 j.val, and_seven_lt _⟩ (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I))) ∧
    (∫ τ in (0 : ℝ)..40, vertIntegrand τ) ≤ (147 / 100 : ℝ) * (4 * Real.pi) := by
  have c0a := checkVertChunk_sound 0 0 4 8610000000000 (by left; omega) cert_z0a_ok
  have c0b := checkVertChunk_sound 0 4 4 2334000000000 (by left; omega) cert_z0b_ok
  have c1a := checkVertChunk_sound 1 0 2 1022000000000 (by right; left; omega) cert_z1a_ok
  have c1b := checkVertChunk_sound 1 2 2 852000000000 (by right; left; omega) cert_z1b_ok
  have c1c := checkVertChunk_sound 1 4 2 677000000000 (by right; left; omega) cert_z1c_ok
  have c1d := checkVertChunk_sound 1 6 2 813000000000 (by right; left; omega) cert_z1d_ok
  have c1e := checkVertChunk_sound 1 8 2 363000000000 (by right; left; omega) cert_z1e_ok
  have c1f := checkVertChunk_sound 1 10 2 496000000000 (by right; left; omega) cert_z1f_ok
  have c1g := checkVertChunk_sound 1 12 2 493000000000 (by right; left; omega) cert_z1g_ok
  have c1h := checkVertChunk_sound 1 14 2 212000000000 (by right; left; omega) cert_z1h_ok
  have c2a := checkVertChunk_sound 2 0 2 782000000000 (by right; right; left; omega) cert_z2a_ok
  have c2b := checkVertChunk_sound 2 2 2 534000000000 (by right; right; left; omega) cert_z2b_ok
  have c2c := checkVertChunk_sound 2 4 2 338000000000 (by right; right; left; omega) cert_z2c_ok
  have c2d := checkVertChunk_sound 2 6 2 238000000000 (by right; right; left; omega) cert_z2d_ok
  have c30 := checkVertChunk_sound 3 0 1 289000000000 (by right; right; right; omega) cert_z3_0_ok
  have c31 := checkVertChunk_sound 3 1 1 148000000000 (by right; right; right; omega) cert_z3_1_ok
  have c32 := checkVertChunk_sound 3 2 1 118000000000 (by right; right; right; omega) cert_z3_2_ok
  have c33 := checkVertChunk_sound 3 3 1 55000000000 (by right; right; right; omega) cert_z3_3_ok
  have c34 := checkVertChunk_sound 3 4 1 40000000000 (by right; right; right; omega) cert_z3_4_ok
  have c35 := checkVertChunk_sound 3 5 1 23000000000 (by right; right; right; omega) cert_z3_5_ok
  have c36 := checkVertChunk_sound 3 6 1 15000000000 (by right; right; right; omega) cert_z3_6_ok
  have c37 := checkVertChunk_sound 3 7 1 8000000000 (by right; right; right; omega) cert_z3_7_ok
  have c38 := checkVertChunk_sound 3 8 1 5000000000 (by right; right; right; omega) cert_z3_8_ok
  have c39 := checkVertChunk_sound 3 9 1 3000000000 (by right; right; right; omega) cert_z3_9_ok
  dsimp only [zoneBlkOff] at c0a c0b c1a c1b c1c c1d c1e c1f c1g c1h c2a c2b c2c c2d c30 c31 c32 c33 c34 c35 c36 c37 c38 c39
  have hstitch : ∀ {a b c : ℝ} {B1 B2 : ℝ},
      IntervalIntegrable vertIntegrand volume a b → (∫ τ in a..b, vertIntegrand τ) ≤ B1 →
      IntervalIntegrable vertIntegrand volume b c → (∫ τ in b..c, vertIntegrand τ) ≤ B2 →
      IntervalIntegrable vertIntegrand volume a c ∧ (∫ τ in a..c, vertIntegrand τ) ≤ B1 + B2 := fun h1 b1 h2 b2 =>
    ⟨h1.trans h2, by rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; linarith⟩
  constructor
  · intro j τ hτ
    set b := j.val / 32
    set s := j.val % 32
    have hb42 : b < 42 := by dsimp [b]; omega
    have hs32 : s < 32 := by dsimp [s]; omega
    have hj_eq : j.val = 32 * b + s := by dsimp [b, s]; omega
    have huse : ∀ (g0 cnt : ℕ),
        (∀ k < cnt, ∀ s' < 32, ∀ τ' ∈ Set.Icc (ysLeft (32 * (g0 + k) + s')) (ysLeft (32 * (g0 + k) + s' + 1)),
          sectorPos ⟨leftDirNat 0 (32 * (g0 + k) + s'), and_seven_lt _⟩ (g0_func (((13 / 20 : ℝ) : ℂ) + (τ' : ℂ) * I)) ∧
          sectorPos ⟨leftDirNat 1 (32 * (g0 + k) + s'), and_seven_lt _⟩ (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ' : ℂ) * I)) ∧
          sectorPos ⟨leftDirNat 2 (32 * (g0 + k) + s'), and_seven_lt _⟩ (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ' : ℂ) * I)) ∧
          sectorPos ⟨leftDirNat 3 (32 * (g0 + k) + s'), and_seven_lt _⟩ (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ' : ℂ) * I))) →
        g0 ≤ b → b < g0 + cnt →
        sectorPos ⟨leftDirNat 0 j.val, and_seven_lt _⟩ (g0_func (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 1 j.val, and_seven_lt _⟩ (L_func 1 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 2 j.val, and_seven_lt _⟩ (L_func 2 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) ∧
        sectorPos ⟨leftDirNat 3 j.val, and_seven_lt _⟩ (L_func 3 (((13 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) := by
      intro g0 cnt hchunk hlo hhi
      have h1 := hchunk (b - g0) (by omega) s hs32 τ
      have heq : 32 * (g0 + (b - g0)) + s = j.val := by omega
      simp only [heq] at h1
      exact h1 hτ
    by_cases h0a : b < 4; · exact huse 0 4 c0a.1 (by omega) h0a
    by_cases h0b : b < 8; · exact huse 4 4 c0b.1 (by omega) h0b
    by_cases h1a : b < 10; · exact huse 8 2 c1a.1 (by omega) h1a
    by_cases h1b : b < 12; · exact huse 10 2 c1b.1 (by omega) h1b
    by_cases h1c : b < 14; · exact huse 12 2 c1c.1 (by omega) h1c
    by_cases h1d : b < 16; · exact huse 14 2 c1d.1 (by omega) h1d
    by_cases h1e : b < 18; · exact huse 16 2 c1e.1 (by omega) h1e
    by_cases h1f : b < 20; · exact huse 18 2 c1f.1 (by omega) h1f
    by_cases h1g : b < 22; · exact huse 20 2 c1g.1 (by omega) h1g
    by_cases h1h : b < 24; · exact huse 22 2 c1h.1 (by omega) h1h
    by_cases h2a : b < 26; · exact huse 24 2 c2a.1 (by omega) h2a
    by_cases h2b : b < 28; · exact huse 26 2 c2b.1 (by omega) h2b
    by_cases h2c : b < 30; · exact huse 28 2 c2c.1 (by omega) h2c
    by_cases h2d : b < 32; · exact huse 30 2 c2d.1 (by omega) h2d
    by_cases h30 : b < 33; · exact huse 32 1 c30.1 (by omega) h30
    by_cases h31 : b < 34; · exact huse 33 1 c31.1 (by omega) h31
    by_cases h32 : b < 35; · exact huse 34 1 c32.1 (by omega) h32
    by_cases h33 : b < 36; · exact huse 35 1 c33.1 (by omega) h33
    by_cases h34 : b < 37; · exact huse 36 1 c34.1 (by omega) h34
    by_cases h35 : b < 38; · exact huse 37 1 c35.1 (by omega) h35
    by_cases h36 : b < 39; · exact huse 38 1 c36.1 (by omega) h36
    by_cases h37 : b < 40; · exact huse 39 1 c37.1 (by omega) h37
    by_cases h38 : b < 41; · exact huse 40 1 c38.1 (by omega) h38
    exact huse 41 1 c39.1 (by omega) hb42
  · have s01 := hstitch c0a.2.1 c0a.2.2 c0b.2.1 c0b.2.2
    have s02 := hstitch s01.1 s01.2 c1a.2.1 c1a.2.2
    have s03 := hstitch s02.1 s02.2 c1b.2.1 c1b.2.2
    have s04 := hstitch s03.1 s03.2 c1c.2.1 c1c.2.2
    have s05 := hstitch s04.1 s04.2 c1d.2.1 c1d.2.2
    have s06 := hstitch s05.1 s05.2 c1e.2.1 c1e.2.2
    have s07 := hstitch s06.1 s06.2 c1f.2.1 c1f.2.2
    have s08 := hstitch s07.1 s07.2 c1g.2.1 c1g.2.2
    have s09 := hstitch s08.1 s08.2 c1h.2.1 c1h.2.2
    have s10 := hstitch s09.1 s09.2 c2a.2.1 c2a.2.2
    have s11 := hstitch s10.1 s10.2 c2b.2.1 c2b.2.2
    have s12 := hstitch s11.1 s11.2 c2c.2.1 c2c.2.2
    have s13 := hstitch s12.1 s12.2 c2d.2.1 c2d.2.2
    have s14 := hstitch s13.1 s13.2 c30.2.1 c30.2.2
    have s15 := hstitch s14.1 s14.2 c31.2.1 c31.2.2
    have s16 := hstitch s15.1 s15.2 c32.2.1 c32.2.2
    have s17 := hstitch s16.1 s16.2 c33.2.1 c33.2.2
    have s18 := hstitch s17.1 s17.2 c34.2.1 c34.2.2
    have s19 := hstitch s18.1 s18.2 c35.2.1 c35.2.2
    have s20 := hstitch s19.1 s19.2 c36.2.1 c36.2.2
    have s21 := hstitch s20.1 s20.2 c37.2.1 c37.2.2
    have s22 := hstitch s21.1 s21.2 c38.2.1 c38.2.2
    have s23 := hstitch s22.1 s22.2 c39.2.1 c39.2.2
    have hbd := s23.2
    change (∫ τ in (ysLeft 0)..(ysLeft 1344), vertIntegrand τ) ≤ _ at hbd
    rw [ysLeft_zero, ysLeft_end] at hbd
    unfold toR at hbd; rw [SR_val] at hbd; norm_num at hbd
    have hpi : (31415 / 10000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d4; linarith
    linarith

private lemma all_top_steps_sound :
    ∀ i : Fin 27, ∀ σ ∈ Set.Icc (13 / 20 + (i.val : ℝ) / 20) (13 / 20 + ((i.val + 1 : ℕ) : ℝ) / 20),
      (sectorPos ⟨topDirNat 0 i.val, and_seven_lt _⟩ (g0_func ((σ : ℂ) + (40 : ℂ) * I)) ∧
       sectorPos ⟨topDirNat 1 i.val, and_seven_lt _⟩ (L_func 1 ((σ : ℂ) + (40 : ℂ) * I)) ∧
       sectorPos ⟨topDirNat 2 i.val, and_seven_lt _⟩ (L_func 2 ((σ : ℂ) + (40 : ℂ) * I)) ∧
       sectorPos ⟨topDirNat 3 i.val, and_seven_lt _⟩ (L_func 3 ((σ : ℂ) + (40 : ℂ) * I))) ∧
      ∀ k : Fin 4, ‖deriv (L_func k) ((σ : ℂ) + (40 : ℂ) * I) / L_func k ((σ : ℂ) + (40 : ℂ) * I)‖ ≤ 10 := by
  have hgo := runTopGo_sound 27 27 (topMasks.getD 0 0) (topMasks.getD 1 0) (topMasks.getD 2 0) (topMasks.getD 3 0)
    (initTopList 0 16) (initTopItem 64) (initTopList 1 16) (initTopItem 65)
    (initTopList 2 16) (initTopItem 66) (initTopList 3 16) (initTopItem 67)
    (260008 / SR) (29000 / SR) (by omega) (by omega)
    (div_nonneg (by norm_num) SR_pos.le) (by rw [SR_val]; norm_num)
    (div_nonneg (by norm_num) SR_pos.le) (by rw [SR_val]; norm_num)
    (by push_cast; exact initTopClassInv (c := 0) (by omega))
    (by push_cast; exact initTopClassInv (c := 1) (by omega))
    (by push_cast; exact initTopClassInv (c := 2) (by omega))
    (by push_cast; exact initTopClassInv (c := 3) (by omega))
    cert_top_ok
  intro i σ hσ
  have ha_eq : 13 / 20 + (i.val : ℝ) / 20 = (((27 : ℤ) - 1 + 2 * (i.val : ℤ) : ℤ) : ℝ) / 40 := by push_cast; ring
  have hb_eq : 13 / 20 + ((i.val + 1 : ℕ) : ℝ) / 20 =
      (((27 : ℤ) - 1 + 2 * (i.val : ℤ) : ℤ) : ℝ) / 40 + 1 / 20 := by push_cast; ring
  rw [ha_eq, hb_eq] at hσ
  exact hgo i.val i.isLt σ hσ

-- Exported Certificate 1: Zero-freeness of `g0_func` and `L_func 1, 2, 3` on `[13/20, 2] × [-40, 40]`
theorem zero_free_rect :
    (∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-40 : ℝ) 40, g0_func z ≠ 0) ∧
    (∀ k : Fin 4, k ≠ 0 →
      ∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-40 : ℝ) 40, L_func k z ≠ 0) := by
  have hwind_all := cert_winding_ok
  unfold checkWindingAll at hwind_all
  simp only [Bool.and_eq_true] at hwind_all
  rcases hwind_all with ⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected {z : ℂ | 0 < z.re} := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : 0 < x.re := hx; have hy' : 0 < y.re := hy
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; nlinarith
    · nlinarith [mul_pos ha' hx', mul_nonneg hb hy'.le]
  have hsub : Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-40 : ℝ) 40 ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz; simp only [Complex.mem_reProdIm, Set.mem_Icc] at hz; simp; linarith [hz.1.1]
  let xs : Fin 28 → ℝ := fun i => 13 / 20 + (i.val : ℝ) / 20
  let ys : Fin 1345 → ℝ := fun j => ysLeft j.val
  have hxs0 : xs 0 = 13 / 20 := by simp [xs]
  have hxsM : xs (Fin.last 27) = 2 := by simp [xs]; norm_num
  have hxs_mono : ∀ i : Fin 27, xs i.castSucc ≤ xs i.succ := fun i => by
    simp only [xs, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; linarith
  have hys0 : ys 0 = 0 := ysLeft_zero
  have hysN : ys (Fin.last 1344) = 40 := ysLeft_end
  have hys_mono : ∀ j : Fin 1344, ys j.castSucc ≤ ys j.succ := fun j => ysLeft_mono j.val j.isLt
  have happly : ∀ (kf : ℕ) (f : ℂ → ℂ),
      DifferentiableOn ℂ f {z : ℂ | 0 < z.re} →
      (∀ z ∈ {z : ℂ | 0 < z.re}, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) →
      (∀ y ∈ Set.Icc (0 : ℝ) 40, sectorPos 0 (f ((2 : ℂ) + (y : ℂ) * I))) →
      (∀ i : Fin 27, ∀ x ∈ Set.Icc (xs i.castSucc) (xs i.succ),
        sectorPos ⟨topDirNat kf i.val, and_seven_lt _⟩ (f ((x : ℂ) + (40 : ℂ) * I))) →
      (∀ j : Fin 1344, ∀ y ∈ Set.Icc (ys j.castSucc) (ys j.succ),
        sectorPos ⟨leftDirNat kf j.val, and_seven_lt _⟩ (f (((13 / 20 : ℝ) : ℂ) + (y : ℂ) * I))) →
      checkWindingOne kf = true →
      ∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-40 : ℝ) 40, f z ≠ 0 := by
    intro kf f hf hconj hright htop hleft hwk
    unfold checkWindingOne at hwk
    simp only [Bool.and_eq_true, beq_iff_eq] at hwk
    rcases hwk with ⟨⟨⟨⟨⟨hbl0, hadjL⟩, hadjT⟩, htr⟩, htl⟩, hsum0⟩
    let dTop : Fin 27 → Fin 8 := fun i => ⟨topDirNat kf i.val, and_seven_lt _⟩
    let dLeft : Fin 1344 → Fin 8 := fun j => ⟨leftDirNat kf j.val, and_seven_lt _⟩
    refine upper_chain_zero_free hU_open hU_conn (a := 13 / 20) (b := 2) (T := 40)
      (by norm_num) (by norm_num) hsub hf hconj hright (M := 27) (N := 1344) (by omega) (by omega)
      xs dTop hxs0 hxsM hxs_mono htop ?_ ys dLeft hys0 hysN hys_mono hleft ?_ ?_ ?_ ?_ ?_
    · intro i hi
      exact (adjDirNat_iff ⟨topDirNat kf i, and_seven_lt _⟩ ⟨topDirNat kf (i + 1), and_seven_lt _⟩).mp
        (checkAdjTopGo_sound kf 26 hadjT i (by omega))
    · intro j hj
      exact (adjDirNat_iff ⟨leftDirNat kf j, and_seven_lt _⟩ ⟨leftDirNat kf (j + 1), and_seven_lt _⟩).mp
        (checkAdjLeftBlksGo_sound kf 42 le_rfl hadjL j (by omega))
    · exact (adjDirNat_iff 0 ⟨topDirNat kf 26, and_seven_lt _⟩).mp htr
    · exact (adjDirNat_iff ⟨topDirNat kf 0, and_seven_lt _⟩ ⟨leftDirNat kf 1343, and_seven_lt _⟩).mp htl
    · exact Fin.ext hbl0
    · have hT_sum : (∑ i ∈ Finset.range 26,
          if hi : i + 1 < 27 then dirStep (dTop ⟨i, by omega⟩) (dTop ⟨i + 1, hi⟩) else 0) =
          sumStepTopGo kf 26 0 := by
        rw [sumStepTopGo_eq, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi26 : i < 26 := Finset.mem_range.mp hi
        rw [dif_pos (by omega)]
        exact (dirStepNat_eq ⟨topDirNat kf i, and_seven_lt _⟩ ⟨topDirNat kf (i + 1), and_seven_lt _⟩).symm
      have hL_sum : (∑ j ∈ Finset.range 1343,
          if hj : j + 1 < 1344 then dirStep (dLeft ⟨j, by omega⟩) (dLeft ⟨j + 1, hj⟩) else 0) =
          sumStepLeftBlksGo kf 42 0 := by
        rw [sumStepLeftBlksGo_eq kf 42 (by omega) le_rfl 0, zero_add, if_neg (by omega), add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1343 : j < 1343 := Finset.mem_range.mp hj
        rw [dif_pos (by omega)]
        exact (dirStepNat_eq ⟨leftDirNat kf j, and_seven_lt _⟩ ⟨leftDirNat kf (j + 1), and_seven_lt _⟩).symm
      have h1 : dirStep 0 (dTop ⟨26, by omega⟩) = dirStepNat 0 (topDirNat kf 26) :=
        (dirStepNat_eq 0 ⟨topDirNat kf 26, and_seven_lt _⟩).symm
      have h2 : dirStep (dTop ⟨0, by omega⟩) (dLeft ⟨1343, by omega⟩) = dirStepNat (topDirNat kf 0) (leftDirNat kf 1343) :=
        (dirStepNat_eq ⟨topDirNat kf 0, and_seven_lt _⟩ ⟨leftDirNat kf 1343, and_seven_lt _⟩).symm
      change dirStep 0 (dTop ⟨26, by omega⟩) -
        (∑ i ∈ Finset.range 26, if hi : i + 1 < 27 then dirStep (dTop ⟨i, by omega⟩) (dTop ⟨i + 1, hi⟩) else 0) +
        dirStep (dTop ⟨0, by omega⟩) (dLeft ⟨1343, by omega⟩) -
        (∑ j ∈ Finset.range 1343, if hj : j + 1 < 1344 then dirStep (dLeft ⟨j, by omega⟩) (dLeft ⟨j + 1, hj⟩) else 0) = 0
      rw [hT_sum, hL_sum, h1, h2]
      exact hsum0
  have hleft_all := all_vert_chunks_sound.1
  have htop_all := all_top_steps_sound
  have hsec0_re : ∀ w : ℂ, 0 < w.re → sectorPos 0 w := fun w hw => by simpa [sectorPos, dirVec] using hw
  have hg0_conj_all : ∀ z ∈ {z : ℂ | 0 < z.re}, g0_func (starRingEnd ℂ z) = starRingEnd ℂ (g0_func z) :=
    fun z hz => g0_func_conj hz
  have hLk_conj_all : ∀ k : Fin 4, k ≠ 0 → ∀ z ∈ {z : ℂ | 0 < z.re}, L_func k (starRingEnd ℂ z) = starRingEnd ℂ (L_func k z) :=
    fun k hk z hz => L_func_conj k hk hz
  constructor
  · exact happly 0 g0_func
      (fun z hz => (g0_func_differentiableAt hz).differentiableWithinAt)
      hg0_conj_all
      (fun y _ => hsec0_re _ (g0_func_two_re_pos y))
      (fun i x hx => (htop_all i x hx).1.1)
      (fun j y hy => (hleft_all j y hy).1) hw0
  · intro k hk
    fin_cases k
    · exact absurd rfl hk
    · exact happly 1 (L_func 1)
        (fun z hz => (L_func_differentiableAt (by decide) hz).differentiableWithinAt)
        (hLk_conj_all 1 (by decide))
        (fun y _ => hsec0_re _ (L_func_two_re_pos 1 (by decide) y))
        (fun i x hx => (htop_all i x hx).1.2.1)
        (fun j y hy => (hleft_all j y hy).2.1) hw1
    · exact happly 2 (L_func 2)
        (fun z hz => (L_func_differentiableAt (by decide) hz).differentiableWithinAt)
        (hLk_conj_all 2 (by decide))
        (fun y _ => hsec0_re _ (L_func_two_re_pos 2 (by decide) y))
        (fun i x hx => (htop_all i x hx).1.2.2.1)
        (fun j y hy => (hleft_all j y hy).2.2.1) hw2
    · exact happly 3 (L_func 3)
        (fun z hz => (L_func_differentiableAt (by decide) hz).differentiableWithinAt)
        (hLk_conj_all 3 (by decide))
        (fun y _ => hsec0_re _ (L_func_two_re_pos 3 (by decide) y))
        (fun i x hx => (htop_all i x hx).1.2.2.2)
        (fun j y hy => (hleft_all j y hy).2.2.2) hw3

-- Exported Certificate 2: Vertical edge integral bound on `[0, 40]`
theorem vertical_integral_bound :
    ∫ t in (0 : ℝ)..40,
      ((39 / 50 : ℝ) ^ (13 / 20 : ℝ) *
        Real.exp ((1 / 250 : ℝ) * ((13 / 20 : ℝ) ^ 2 - t ^ 2)) /
        ‖((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I‖) *
      (∑ k : Fin 4, ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) /
        L_func k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖) ≤
      (147 / 100 : ℝ) * (4 * Real.pi) :=
  all_vert_chunks_sound.2

-- Exported Certificate 3: Top edge log-derivative bound `‖L'_k / L_k‖ ≤ 10` on `[13/20, 2] + 40i`
theorem top_edge_bound :
    ∀ k : Fin 4, ∀ σ ∈ Set.Icc (13 / 20 : ℝ) 2,
      ‖deriv (L_func k) ((σ : ℂ) + (40 : ℂ) * I) /
        L_func k ((σ : ℂ) + (40 : ℂ) * I)‖ ≤ 10 := by
  intro k σ hσ
  -- Find subinterval index i ∈ Fin 27 covering σ ∈ [13/20, 2]
  have hcover : ∃ i : Fin 27, σ ∈ Set.Icc (13 / 20 + (i.val : ℝ) / 20) (13 / 20 + ((i.val + 1 : ℕ) : ℝ) / 20) := by
    by_cases h2 : σ = 2
    · refine ⟨⟨26, by omega⟩, ?_⟩; subst h2; constructor <;> norm_num
    · have hlt2 : σ < 2 := lt_of_le_of_ne hσ.2 h2
      set n : ℕ := ⌊20 * (σ - 13 / 20)⌋₊
      have hn_lt : n < 27 := by
        dsimp [n]
        have hlt : 20 * (σ - 13 / 20) < 27 := by linarith
        exact (Nat.floor_lt (by linarith [hσ.1])).mpr (by push_cast; exact hlt)
      refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
      · have h1 := Nat.floor_le (show 0 ≤ 20 * (σ - 13 / 20) by linarith [hσ.1])
        linarith
      · have h1 := Nat.lt_floor_add_one (20 * (σ - 13 / 20))
        push_cast; linarith
  obtain ⟨i, hi⟩ := hcover
  exact (all_top_steps_sound i σ hi).2 k

end ParamSound

end B5Step4D4

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H2_R1.H3]
  intro L g hP
  rcases hP with ⟨hdiff, hg_eq, hright, hM2, hcoarse, hrem⟩
  have hg_d : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ g s := fun {s} hs => by simpa using (hdiff 0 s hs).1
  have hLk_d : ∀ {k : Fin 4}, k ≠ 0 → ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ (L k) s := fun {k} hk {s} hs => by
    simpa [hk] using (hdiff k s hs).1
  have hL0_eq : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → L 0 s = ((s + 1) / (s - 1)) * g s := fun {s} hs hs1 => by
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hsp1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    rw [hg_eq s hs hs1]; field_simp [hsm1, hsp1]
  have hL0_d : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → DifferentiableAt ℂ (L 0) s := fun {s} hs hs1 => by
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
    have hev : L 0 =ᶠ[nhds s] fun z : ℂ => ((z + 1) / (z - 1)) * g z := by
      filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with z hz; exact hL0_eq hz.1 hz.2
    exact ((((differentiableAt_id.add (differentiableAt_const (1 : ℂ))).div
      (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))) (sub_ne_zero.mpr hs1)).mul (hg_d hs))).congr_of_eventuallyEq hev
  have hdiv0 : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → g s ≠ 0 →
      deriv (L 0) s / L 0 s = deriv g s / g s - 2 / (s ^ 2 - 1) := by
    intro s hs hs1 hg0
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hsp1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
    have hev : L 0 =ᶠ[nhds s] fun z : ℂ => ((z + 1) / (z - 1)) * g z := by
      filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with z hz; exact hL0_eq hz.1 hz.2
    have hq : HasDerivAt (fun z : ℂ => (z + 1) / (z - 1)) (-(2 : ℂ) / (s - 1) ^ 2) s := by
      have h1 : HasDerivAt (fun z : ℂ => z + 1) 1 s := by simpa using (hasDerivAt_id s).add_const (1 : ℂ)
      have h2 : HasDerivAt (fun z : ℂ => z - 1) 1 s := by simpa using (hasDerivAt_id s).sub_const (1 : ℂ)
      exact (h1.div h2 hsm1).congr_deriv (by ring)
    have hd : HasDerivAt (L 0) ((-(2 : ℂ) / (s - 1) ^ 2) * g s + ((s + 1) / (s - 1)) * deriv g s) s :=
      (hq.mul (hg_d hs).hasDerivAt).congr_of_eventuallyEq hev
    rw [hd.deriv, hL0_eq hs hs1]
    have hsq : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
    rw [hsq]; field_simp [hsm1, hsp1, hg0]; ring
  have hm_bridge : ∀ (M : ℕ) (T e0 e1 : ℝ),
      (M, T, e0, e1) ∈ ([(4, 4, 19/10000, 90/10000), (8, 12, 48/10000, 231/10000),
          (12, 20, 76/10000, 390/10000), (16, 40, 405/10000, 2155/10000)] : List (ℕ × ℝ × ℝ × ℝ)) →
      ∀ {s : ℂ}, 13 / 20 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → s ≠ 1 →
      ∀ k : Fin 4, ‖L k s - B5Step4D4.m_em4 k M s‖ ≤ e0 ∧ ‖deriv (L k) s - B5Step4D4.m_em4_d1 k M s‖ ≤ e1 := by
    intro M T e0 e1 hmem s hre1 hre2 him hs1 k
    have hr := hrem (M, T, e0, e1) hmem k s hre1 hre2 him hs1
    let h_fn (r : ℕ) (z : ℂ) : ℂ := (∑ j ∈ Finset.range M, ((8 * j + r : ℕ) : ℂ) ^ (-z)) +
      let B : ℂ := ((8 * M + r : ℕ) : ℂ)
      B ^ (1 - z) / (8 * (z - 1)) + B ^ (-z) / 2 + (8 * z / 12) * B ^ (-z - 1) -
        (512 * z * (z + 1) * (z + 2) / 720) * B ^ (-z - 3)
    have hh_eq : ∀ r : ℕ, h_fn r = B5H3Mini.H_em4_main r M := fun r => by
      ext z; dsimp only [h_fn, B5H3Mini.H_em4_main]; ring
    have hdm : deriv (B5Step4D4.m_em4 k M) s = B5Step4D4.m_em4_d1 k M s := by
      fin_cases k
      · exact ((((B5H3Mini.hasDerivAt_H_em4_main 1 M (by omega) hs1).add
          (B5H3Mini.hasDerivAt_H_em4_main 3 M (by omega) hs1)).add
          (B5H3Mini.hasDerivAt_H_em4_main 5 M (by omega) hs1)).add
          (B5H3Mini.hasDerivAt_H_em4_main 7 M (by omega) hs1)).deriv
      · exact ((((B5H3Mini.hasDerivAt_H_em4_main 1 M (by omega) hs1).sub
          (B5H3Mini.hasDerivAt_H_em4_main 3 M (by omega) hs1)).add
          (B5H3Mini.hasDerivAt_H_em4_main 5 M (by omega) hs1)).sub
          (B5H3Mini.hasDerivAt_H_em4_main 7 M (by omega) hs1)).deriv
      · exact ((((B5H3Mini.hasDerivAt_H_em4_main 1 M (by omega) hs1).sub
          (B5H3Mini.hasDerivAt_H_em4_main 3 M (by omega) hs1)).sub
          (B5H3Mini.hasDerivAt_H_em4_main 5 M (by omega) hs1)).add
          (B5H3Mini.hasDerivAt_H_em4_main 7 M (by omega) hs1)).deriv
      · exact ((((B5H3Mini.hasDerivAt_H_em4_main 1 M (by omega) hs1).add
          (B5H3Mini.hasDerivAt_H_em4_main 3 M (by omega) hs1)).sub
          (B5H3Mini.hasDerivAt_H_em4_main 5 M (by omega) hs1)).sub
          (B5H3Mini.hasDerivAt_H_em4_main 7 M (by omega) hs1)).deriv
    dsimp only at hr
    fin_cases k
    · change ‖L 0 s - B5Step4D4.m_em4 0 M s‖ ≤ e0 ∧ ‖deriv (L 0) s - B5Step4D4.m_em4_d1 0 M s‖ ≤ e1
      change deriv (B5Step4D4.m_em4 0 M) s = B5Step4D4.m_em4_d1 0 M s at hdm
      have hf : (fun z => h_fn 1 z + h_fn 3 z + h_fn 5 z + h_fn 7 z) = B5Step4D4.m_em4 0 M := by
        ext z; simp [B5Step4D4.m_em4, hh_eq]
      exact ⟨by rw [← congrFun hf s]; exact hr.1, by rw [← hdm, ← hf]; exact hr.2⟩
    · change ‖L 1 s - B5Step4D4.m_em4 1 M s‖ ≤ e0 ∧ ‖deriv (L 1) s - B5Step4D4.m_em4_d1 1 M s‖ ≤ e1
      change deriv (B5Step4D4.m_em4 1 M) s = B5Step4D4.m_em4_d1 1 M s at hdm
      have hf : (fun z => h_fn 1 z - h_fn 3 z + h_fn 5 z - h_fn 7 z) = B5Step4D4.m_em4 1 M := by
        ext z; simp [B5Step4D4.m_em4, hh_eq]
      exact ⟨by rw [← congrFun hf s]; exact hr.1, by rw [← hdm, ← hf]; exact hr.2⟩
    · change ‖L 2 s - B5Step4D4.m_em4 2 M s‖ ≤ e0 ∧ ‖deriv (L 2) s - B5Step4D4.m_em4_d1 2 M s‖ ≤ e1
      change deriv (B5Step4D4.m_em4 2 M) s = B5Step4D4.m_em4_d1 2 M s at hdm
      have hf : (fun z => h_fn 1 z - h_fn 3 z - h_fn 5 z + h_fn 7 z) = B5Step4D4.m_em4 2 M := by
        ext z; simp [B5Step4D4.m_em4, hh_eq]
      exact ⟨by rw [← congrFun hf s]; exact hr.1, by rw [← hdm, ← hf]; exact hr.2⟩
    · change ‖L 3 s - B5Step4D4.m_em4 3 M s‖ ≤ e0 ∧ ‖deriv (L 3) s - B5Step4D4.m_em4_d1 3 M s‖ ≤ e1
      change deriv (B5Step4D4.m_em4 3 M) s = B5Step4D4.m_em4_d1 3 M s at hdm
      have hf : (fun z => h_fn 1 z + h_fn 3 z - h_fn 5 z - h_fn 7 z) = B5Step4D4.m_em4 3 M := by
        ext z; simp [B5Step4D4.m_em4, hh_eq]
      exact ⟨by rw [← congrFun hf s]; exact hr.1, by rw [← hdm, ← hf]; exact hr.2⟩
  let _inst : B5Step4D4.SoundEnv :=
    { L_func := L,
       g0_func := g,
       g0_func_differentiableAt := fun {s} hs => hg_d hs,
       L_func_differentiableAt := fun {k} hk {s} hs => hLk_d hk hs,
       L_func0_differentiableAt := fun {s} hs hs1 => hL0_d hs hs1,
       g0_func_eq := fun {s} hs hs1 => hg_eq s hs hs1,
       g0_func_conj := fun {s} hs => by simpa using (hdiff 0 s hs).2,
       L_func_conj := fun k hk {s} hs => by simpa [hk] using (hdiff k s hs).2,
       g0_func_two_re_pos := fun y => by simpa using hright 0 y,
       L_func_two_re_pos := fun k hk y => by simpa [hk] using hright k y,
       norm_deriv2_g0_le_z1 := fun {s} h1 h2 him hs1 => by simpa using (hM2 0 s h1 h2 hs1).1 him,
       norm_deriv2_g0_le_z2 := fun {s} h1 h2 h12 him => by
         have hs1 : s ≠ 1 := fun hc => by rw [hc] at h12; simp at h12; linarith
         simpa using (hM2 0 s h1 h2 hs1).2 him,
       norm_deriv2_L_le_z1 := fun {k} hk {s} h1 h2 him hs1 => by simpa [hk] using (hM2 k s h1 h2 hs1).1 him,
       norm_deriv2_L_le_z2 := fun {k} hk {s} h1 h2 him hs1 => by simpa [hk] using (hM2 k s h1 h2 hs1).2 him,
       L_func0_coarse_bounds := fun {s} h1 h2 him hs1 hq => hcoarse s h1 h2 him hs1 hq,
       deriv_L_func0_div_eq := hdiv0,
       sum_norm_H_em4_rem_4 := hm_bridge 4 4 (19/10000) (90/10000) (by simp),
       sum_norm_H_em4_rem_8 := hm_bridge 8 12 (48/10000) (231/10000) (by simp),
       sum_norm_H_em4_rem_12 := hm_bridge 12 20 (76/10000) (390/10000) (by simp),
       sum_norm_H_em4_rem_16 := hm_bridge 16 40 (405/10000) (2155/10000) (by simp) }
  have hzf := B5Step4D4.zero_free_rect
  have hv := B5Step4D4.vertical_integral_bound
  have ht := B5Step4D4.top_edge_bound
  refine ⟨?_, hv, ht⟩
  intro k z hz
  by_cases hk : k = 0
  · subst hk; change g z ≠ 0; exact hzf.1 z hz
  · rw [if_neg hk]; exact hzf.2 k hk z hz
