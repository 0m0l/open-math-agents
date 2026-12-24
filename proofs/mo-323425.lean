import OMAStatements.S_mo_323425
import Mathlib

namespace OMA_Helpers
open Real

lemma prim_hasDeriv (g : ℝ → ℝ) (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..x, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

lemma prim_periodic (g : ℝ → ℝ) (T : ℝ) (hg : Continuous g) (hp : Function.Periodic g T)
    (h0 : ∫ t in (0:ℝ)..T, g t = 0) (x : ℝ) :
    (∫ t in (0:ℝ)..(x + T), g t) = ∫ t in (0:ℝ)..x, g t := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := MeasureTheory.volume) 0 x) (hg.intervalIntegrable x (x + T))
  have h2 := hp.intervalIntegral_add_eq x 0
  rw [zero_add, h0] at h2
  linarith

lemma sub_mean (g : ℝ → ℝ) (T : ℝ) (hT : T ≠ 0) (hg : Continuous g) :
    ∫ t in (0:ℝ)..T, (g t - (∫ s in (0:ℝ)..T, g s) / T) = 0 := by
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (by simp)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

lemma exists_f (K : ℝ → ℝ) (T : ℝ) (hT : T ≠ 0) (hK : Continuous K)
    (hp : Function.Periodic K T) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ (∀ x, f (x + T) = f x) ∧
      ∀ x, deriv (deriv f) x = K x - (∫ s in (0:ℝ)..T, K s) / T := by
  set m := (∫ s in (0:ℝ)..T, K s) / T with hm
  have hgc : Continuous (fun x => K x - m) := hK.sub continuous_const
  set G : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, (K t - m) with hG
  have hGd : ∀ x, HasDerivAt G (K x - m) x := prim_hasDeriv _ hgc
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hGd x).continuousAt
  have hGp : ∀ x, G (x + T) = G x :=
    prim_periodic _ T hgc (fun x => by simp only [hp x]) (sub_mean K T hT hK)
  set a := (∫ s in (0:ℝ)..T, G s) / T with ha
  have hHc : Continuous (fun x => G x - a) := hGc.sub continuous_const
  have hfd : ∀ x, HasDerivAt (fun x => ∫ t in (0:ℝ)..x, (G t - a)) (G x - a) x :=
    prim_hasDeriv _ hHc
  have e1 : deriv (fun x => ∫ t in (0:ℝ)..x, (G t - a)) = fun x => G x - a :=
    funext fun x => (hfd x).deriv
  have e2 : deriv (fun x => G x - a) = fun x => K x - m :=
    funext fun x => ((hGd x).sub_const a).deriv
  refine ⟨fun x => ∫ t in (0:ℝ)..x, (G t - a), ?_,
    prim_periodic _ T hHc (fun x => by simp only [hGp x]) (sub_mean G T hT hGc), ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hfd x).differentiableAt, by simp, ?_⟩
    rw [e1, contDiff_one_iff_deriv, e2]
    exact ⟨fun x => ((hGd x).sub_const a).differentiableAt, hgc⟩
  · intro x
    rw [e1, e2]

lemma quad_dd (b : ℝ) (x : ℝ) : deriv (deriv (fun x : ℝ => -x ^ 2 + b * x)) x = -2 := by
  have h : deriv (fun x : ℝ => -x ^ 2 + b * x) = fun x => -(2 * x) + b := by
    funext y
    have := ((hasDerivAt_pow 2 y).neg).add ((hasDerivAt_id y).const_mul b)
    refine (this.congr_deriv ?_).deriv
    simp
  rw [h]
  have := (((hasDerivAt_id x).const_mul 2).neg).add_const b
  refine (this.congr_deriv ?_).deriv
  simp

lemma blend_dd : deriv (deriv (fun x : ℝ => (1 - (1 + sin x) / 2) * (-x ^ 2 + 0 * x)
    + (1 + sin x) / 2 * (-x ^ 2 + 4 * x))) 0 = 2 := by
  have h0 : (fun x : ℝ => (1 - (1 + sin x) / 2) * (-x ^ 2 + 0 * x)
    + (1 + sin x) / 2 * (-x ^ 2 + 4 * x)) = fun x => -x ^ 2 + 2 * x * (1 + sin x) := by
    funext x; ring
  have h : deriv (fun x : ℝ => -x ^ 2 + 2 * x * (1 + sin x))
      = fun x => -(2 * x) + (2 * (1 + sin x) + 2 * x * cos x) := by
    funext y
    have := ((hasDerivAt_pow 2 y).neg).add
      (((hasDerivAt_id y).const_mul 2).mul ((hasDerivAt_sin y).const_add 1))
    refine (this.congr_deriv ?_).deriv
    simp
  rw [h0, h]
  have := (((hasDerivAt_id (0:ℝ)).const_mul 2).neg).add
    ((((hasDerivAt_sin (0:ℝ)).const_add 1).const_mul 2).add
      (((hasDerivAt_id (0:ℝ)).const_mul 2).mul (hasDerivAt_cos 0)))
  refine (this.congr_deriv ?_).deriv
  simp

lemma nonneg_at (K : ℝ → ℝ) (x0 : ℝ) (hK : Continuous K)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ x0 → 0 < K x) (hx : x0 ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ K x0 := by
  by_contra hn
  push Not at hn
  obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff.1 (hK.continuousAt.eventually_lt_const hn)
  obtain ⟨h0, h1⟩ := hx
  rcases lt_or_ge x0 1 with hl | hl
  · have hm : 0 < min (d / 2) (1 - x0) := lt_min (by linarith) (by linarith)
    have a1 := min_le_left (d / 2) (1 - x0)
    have a2 := min_le_right (d / 2) (1 - x0)
    have := h (x0 + min (d / 2) (1 - x0)) ⟨by linarith, by linarith⟩ (by linarith)
    have := @hb (x0 + min (d / 2) (1 - x0))
      (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hm]; linarith)
    linarith
  · have hm : 0 < min (d / 2) 1 := lt_min (by linarith) (by linarith)
    have a1 := min_le_left (d / 2) 1
    have a2 := min_le_right (d / 2) 1
    have := h (x0 - min (d / 2) 1) ⟨by linarith, by linarith⟩ (by linarith)
    have := @hb (x0 - min (d / 2) 1)
      (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hm]; linarith)
    linarith

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_323425.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n A B t hA hB h0 h1
    rcases h0.eq_or_lt with rfl | h
    · simpa using hA
    · exact Matrix.PosDef.posSemidef_add (hA.posSemidef.smul (by linarith)) (hB.smul h)
  · refine ⟨fun x => -x ^ 2 + 0 * x, fun x => -x ^ 2 + 4 * x,
      fun x => (1 + Real.sin x) / 2, 0, by fun_prop, by fun_prop, ?_, ?_, ?_, ?_, ?_⟩
    · exact (contDiff_const.add Real.contDiff_sin).div_const 2
    · intro x
      have := Real.neg_one_le_sin x
      have := Real.sin_le_one x
      constructor <;> dsimp only <;> linarith
    · intro x
      rw [quad_dd]
      have := Real.exp_pos (-(2 * (-x ^ 2 + 0 * x)))
      linarith
    · intro x
      rw [quad_dd]
      have := Real.exp_pos (-(2 * (-x ^ 2 + 4 * x)))
      linarith
    · intro u
      have : deriv (deriv u) 0 = 2 := blend_dd
      rw [this]
      have := Real.exp_pos (-(2 * u 0))
      linarith
  · intro K x0 hK h
    refine intervalIntegral.integral_pos one_pos hK.continuousOn ?_ ?_
    · intro x hx
      by_cases e : x = x0
      · subst e
        exact nonneg_at K x hK h ⟨hx.1.le, hx.2⟩
      · exact (h x ⟨hx.1.le, hx.2⟩ e).le
    · by_cases e : (0:ℝ) = x0
      · exact ⟨1, by simp, h 1 (by simp) (by rw [← e]; norm_num)⟩
      · exact ⟨0, by simp, h 0 (by simp) e⟩
  · intro K hK Ric
    refine ⟨?_, ?_, ![0, 0, 1], ?_, ?_⟩
    · refine Matrix.PosSemidef.diagonal ?_
      intro i
      fin_cases i <;> simp [hK.le]
    · simp [Ric, Matrix.trace, Fin.sum_univ_three]
      linarith
    · intro h
      have := congrFun h 2
      simp at this
    · simp [Ric, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  · intro K x0 hK hp hn h0
    have hT : (0:ℝ) < 2 * Real.pi := by positivity
    obtain ⟨f, hf, hfp, hdd⟩ := exists_f K _ hT.ne' hK hp
    refine ⟨f, 1, hf, hfp, one_pos, ?_⟩
    have hI : 0 < ∫ s in (0:ℝ)..(2 * Real.pi), K s := by
      have e := Function.Periodic.intervalIntegral_add_eq (f := K) hp 0 x0
      rw [zero_add] at e
      rw [e]
      exact intervalIntegral.integral_pos (by linarith) hK.continuousOn (fun x _ => hn x)
        ⟨x0, ⟨le_refl _, by linarith⟩, h0⟩
    intro e he he1 x
    rw [hdd]
    have h1 := mul_pos he (div_pos hI hT)
    have h2 := mul_nonneg (sub_nonneg.2 he1.le) (hn x)
    linarith
