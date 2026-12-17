import OMAStatements.S_mo_70185
import Mathlib

namespace OMA.P70185
open Real Set

noncomputable def Uc (a t : ℝ) : ℝ :=
  3 / 4 * exp (-t) * sin a - 1 / 12 * exp (-(3 * t)) * sin (3 * a)

lemma hb1 (t b : ℝ) : HasDerivAt (fun b => Uc b t)
    (3 / 4 * exp (-t) * cos b - 1 / 12 * exp (-(3 * t)) * (cos (3 * b) * (3 * 1))) b := by
  unfold Uc
  exact ((Real.hasDerivAt_sin b).const_mul _).sub
    ((((hasDerivAt_id' b).const_mul 3).sin).const_mul _)

lemma hb2 (t a : ℝ) : HasDerivAt
    (fun b => 3 / 4 * exp (-t) * cos b - 1 / 12 * exp (-(3 * t)) * (cos (3 * b) * (3 * 1)))
    (3 / 4 * exp (-t) * (-sin a) - 1 / 12 * exp (-(3 * t)) * ((-sin (3 * a) * (3 * 1)) * (3 * 1)))
    a := by
  exact ((Real.hasDerivAt_cos a).const_mul _).sub
    (((((hasDerivAt_id' a).const_mul 3).cos).mul_const _).const_mul _)

lemma ht1 (a t : ℝ) : HasDerivAt (fun t => Uc a t)
    (3 / 4 * (exp (-t) * (-1)) * sin a - 1 / 12 * (exp (-(3 * t)) * (-(3 * 1))) * sin (3 * a)) t := by
  unfold Uc
  exact ((((hasDerivAt_id' t).neg.exp).const_mul _).mul_const _).sub
    (((((hasDerivAt_id' t).const_mul 3).neg.exp).const_mul _).mul_const _)

lemma ht2 (a t : ℝ) : HasDerivAt
    (fun t => 3 / 4 * (exp (-t) * (-1)) * sin a - 1 / 12 * (exp (-(3 * t)) * (-(3 * 1))) * sin (3 * a))
    (3 / 4 * ((exp (-t) * (-1)) * (-1)) * sin a
      - 1 / 12 * ((exp (-(3 * t)) * (-(3 * 1))) * (-(3 * 1))) * sin (3 * a)) t := by
  exact (((((hasDerivAt_id' t).neg.exp).mul_const _).const_mul _).mul_const _).sub
    ((((((hasDerivAt_id' t).const_mul 3).neg.exp).mul_const _).const_mul _).mul_const _)

lemma sin_sq_of_cos (a : ℝ) (h : ¬ cos a ∈ Ioo (-1 : ℝ) 1) : sin a = 0 := by
  have h1 := neg_one_le_cos a
  have h2 := cos_le_one a
  have hc : cos a ^ 2 = 1 := by
    simp only [mem_Ioo, not_and_or, not_lt] at h
    rcases h with h | h
    · have : cos a = -1 := le_antisymm h h1
      rw [this]; norm_num
    · have : cos a = 1 := le_antisymm h2 h
      rw [this]; norm_num
  have := sin_sq_add_cos_sq a
  have hs : sin a ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hs

end OMA.P70185

open Real Set OMA.P70185 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70185.main) := by
  intro h
  let f : ℝ → ℝ := fun x => 1 - x ^ 2
  let u : ℝ → ℝ := fun x => if x ∈ Ioo (-1 : ℝ) 1 then Uc (arccos x) 0 else 0
  have hext : OMA.S_mo_70185.Extension Uc f := by
    refine ⟨?_, ⟨1, ?_⟩, ?_, ?_, ?_⟩
    · show ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Uc p.1 p.2)
      unfold Uc
      fun_prop
    · intro a _ t ht
      unfold Uc
      have e1 : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have e2 : exp (-(3 * t)) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have e3 := exp_pos (-t)
      have e4 := exp_pos (-(3 * t))
      have s1 := abs_sin_le_one a
      have s2 := abs_sin_le_one (3 * a)
      calc |3 / 4 * exp (-t) * sin a - 1 / 12 * exp (-(3 * t)) * sin (3 * a)|
          ≤ |3 / 4 * exp (-t) * sin a| + |1 / 12 * exp (-(3 * t)) * sin (3 * a)| := abs_sub _ _
        _ = 3 / 4 * exp (-t) * |sin a| + 1 / 12 * exp (-(3 * t)) * |sin (3 * a)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos e3, abs_of_pos e4]; norm_num
        _ ≤ 3 / 4 * 1 * 1 + 1 / 12 * 1 * 1 := by gcongr
        _ ≤ 1 := by norm_num
    · intro t _
      unfold Uc
      have : sin (3 * π) = 0 := by
        have := Real.sin_nat_mul_pi 3; exact_mod_cast this
      simp [this]
    · intro a _ t _
      have e1 : deriv (fun b => Uc b t) = fun b =>
          3 / 4 * exp (-t) * cos b - 1 / 12 * exp (-(3 * t)) * (cos (3 * b) * (3 * 1)) :=
        funext fun b => (hb1 t b).deriv
      have e2 : deriv (Uc a) = fun t =>
          3 / 4 * (exp (-t) * (-1)) * sin a - 1 / 12 * (exp (-(3 * t)) * (-(3 * 1))) * sin (3 * a) :=
        funext fun t => (ht1 a t).deriv
      rw [e1, e2, (hb2 t a).deriv, (ht2 a t).deriv]
      ring
    · intro a _
      rw [(ht1 a 0).deriv]
      simp only [f, neg_zero, mul_zero, exp_zero]
      rw [sin_three_mul, cos_sq']
      ring
  have hf : ContDiff ℝ ⊤ f := by
    show ContDiff ℝ ⊤ (fun x : ℝ => 1 - x ^ 2)
    fun_prop
  have hu1 : ∀ x ∉ Ioo (-1 : ℝ) 1, u x = 0 := fun x hx => by simp only [u, if_neg hx]
  have hu2 : ∀ a ∈ Icc 0 π, u (cos a) = Uc a 0 := by
    intro a ha
    by_cases hc : cos a ∈ Ioo (-1 : ℝ) 1
    · simp only [u, hc, if_true]
      rw [arccos_cos ha.1 ha.2]
    · simp only [u, hc, if_false]
      have hs := sin_sq_of_cos a hc
      unfold Uc
      rw [sin_three_mul, hs]; ring
  have hd := h Uc f u hext hf (by norm_num [f]) (by norm_num [f]) hu1 hu2
  -- u is not differentiable at 1
  obtain ⟨d, hd⟩ := hd
  have hO := hd.isBigO_sub
  obtain ⟨c, hc⟩ := hO.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc
  obtain ⟨ε, hε, hball⟩ := hc
  set δ : ℝ := min (ε / 2) (min (1 / 2) (1 / (4 * (c ^ 2 + 1)))) with hδ
  have hδpos : 0 < δ := by positivity
  have hδε : δ < ε := by
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hδh : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ 1 / (4 * (c ^ 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  set x : ℝ := 1 - δ with hx
  have hxI : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbx := hball (y := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    ⟨by linarith, by linarith⟩
  have hu1' : u 1 = 0 := hu1 1 (by simp)
  rw [hu1', sub_zero] at hbx
  have hux : u x = sin (arccos x) / 2 + sin (arccos x) ^ 3 / 3 := by
    simp only [u, hxI, if_true]
    unfold Uc
    rw [sin_three_mul]
    simp only [neg_zero, mul_zero, exp_zero]
    ring
  set s := sin (arccos x) with hs
  have hs0 : 0 ≤ s := by rw [hs, sin_arccos]; exact sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - x ^ 2 := by
    rw [hs, sin_arccos, sq_sqrt]; nlinarith
  rw [hux, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbx
  have hxm : |x - 1| = δ := by rw [hx, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδpos]
  rw [hxm] at hbx
  -- s/2 ≤ c δ, hence s^2/4 ≤ c^2 δ^2
  have h1 : s / 2 ≤ c * δ := by nlinarith [pow_nonneg hs0 3]
  have h2 : s ^ 2 / 4 ≤ c ^ 2 * δ ^ 2 := by
    have h0 : 0 ≤ s / 2 := by positivity
    have := mul_le_mul h1 h1 h0 (h0.trans h1)
    nlinarith
  rw [hs2, hx] at h2
  have h3 : δ * (2 - δ) / 4 ≤ c ^ 2 * δ ^ 2 := by nlinarith
  have h4 : (2 - δ) / 4 ≤ c ^ 2 * δ := by
    have : δ * ((2 - δ) / 4) ≤ δ * (c ^ 2 * δ) := by nlinarith
    exact le_of_mul_le_mul_left this hδpos
  have h5 : c ^ 2 * δ ≤ c ^ 2 * (1 / (4 * (c ^ 2 + 1))) :=
    mul_le_mul_of_nonneg_left hδc (sq_nonneg c)
  have h6 : c ^ 2 * (1 / (4 * (c ^ 2 + 1))) < 1 / 4 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith
