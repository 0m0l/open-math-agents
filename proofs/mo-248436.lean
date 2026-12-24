import OMAStatements.S_mo_248436
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Filter

namespace Resolvent

lemma energy (c : ℝ) (f u v : ℝ → ℝ) (hc : 0 < c)
    (hb : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hs : (∀ x, c ≤ f x) ∨ (∀ x, f x ≤ -c))
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v)
    (ht : Tendsto u atTop (nhds 0)) (hl : Tendsto u atBot (nhds 0))
    (hi : Integrable (fun x => u x ^ 2))
    (hg : Integrable (fun x => (v x + f x * u x) ^ 2)) :
    c ^ 2 * ∫ x, u x ^ 2 ≤ ∫ x, (v x + f x * u x) ^ 2 := by
  obtain ⟨M, hM⟩ := hb
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hprod : Integrable (fun x => 2 * u x * v x) := by
    refine (hg.add (hi.const_mul (1 + 2 * M))).mono' (by fun_prop) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    change |2 * u x * v x| ≤ (v x + f x * u x) ^ 2 + (1 + 2 * M) * u x ^ 2
    obtain ⟨hm, hp⟩ := abs_le.mp (hM x)
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (v x + f x * u x + u x),
        mul_le_mul_of_nonneg_right hp (sq_nonneg (u x))]
    · nlinarith [sq_nonneg (v x + f x * u x - u x),
        mul_le_mul_of_nonneg_right hm (sq_nonneg (u x))]
  have hz : (∫ x, 2 * u x * v x) = 0 := by
    have hd : ∀ x, HasDerivAt (fun y => u y ^ 2) (2 * u x * v x) x :=
      fun x => by simpa using! (hu x).pow 2
    simpa using integral_of_hasDerivAt_of_tendsto hd hprod (hl.pow 2) (ht.pow 2)
  obtain ⟨d, hd, hdf⟩ : ∃ d : ℝ, d ^ 2 = c ^ 2 ∧ ∀ x, c ^ 2 ≤ d * f x := by
    rcases hs with h | h
    · exact ⟨c, rfl, fun x => by nlinarith [h x]⟩
    · exact ⟨-c, neg_sq c, fun x => by nlinarith [h x]⟩
  have h := integral_mono ((hi.const_mul (c ^ 2)).add (hprod.const_mul d)) hg (by
    intro x
    change c ^ 2 * u x ^ 2 + d * (2 * u x * v x) ≤ (v x + f x * u x) ^ 2
    nlinarith [sq_nonneg (v x + f x * u x - d * u x),
      mul_le_mul_of_nonneg_right (hdf x) (sq_nonneg (u x)),
      congrArg (fun r => r * u x ^ 2) hd])
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.const_mul _) (hprod.const_mul _), integral_const_mul,
    integral_const_mul, hz, mul_zero, add_zero] at h
  exact h

lemma factor (f g u v : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hu : ∀ x, HasDerivAt u (v x) x) (he : ∀ x, v x + f x * u x = g x)
    (a b : ℝ) :
    u b = Real.exp (-(∫ t in (0 : ℝ)..b, f t)) *
      (Real.exp (∫ t in (0 : ℝ)..a, f t) * u a +
        ∫ t in a..b, Real.exp (∫ s in (0 : ℝ)..t, f s) * g t) := by
  let F := fun x => ∫ t in (0 : ℝ)..x, f t
  have hF : ∀ x, HasDerivAt F (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hd : ∀ x, HasDerivAt (fun t => Real.exp (F t) * u t) (Real.exp (F x) * g x) x := by
    intro x
    rw [← he x]
    rw [show Real.exp (F x) * (v x + f x * u x) =
      Real.exp (F x) * f x * u x + Real.exp (F x) * v x by ring]
    exact (hF x).exp.mul (hu x)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => hd x) ((hFc.rexp.mul hg).intervalIntegrable _ _)
  change u b = Real.exp (-F b) * (Real.exp (F a) * u a + ∫ t in a..b, Real.exp (F t) * g t)
  rw [H, add_sub_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma small (C a : ℝ) (ha : 0 < a) (hC : C < a ^ 2)
    (v w : ℝ → ℝ) (hv : Integrable v) (hp : 0 < ∫ x, v x)
    (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) (hb : ∀ x, a ^ 2 * w x ≤ v x) :
    Integrable w ∧ C * ∫ x, w x < ∫ x, v x := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hi : Integrable w := by
    refine (hv.const_mul (a ^ 2)⁻¹).mono_nonneg hw.aestronglyMeasurable
      (Eventually.of_forall hn) (Eventually.of_forall fun x => ?_)
    exact (le_inv_mul_iff₀ ha2).mpr (hb x)
  refine ⟨hi, ?_⟩
  have h := integral_mono (hi.const_mul (a ^ 2)) hv hb
  rw [integral_const_mul] at h
  rcases (integral_nonneg hn : 0 ≤ ∫ x, w x).eq_or_lt with he | he
  · rwa [← he, mul_zero]
  · exact (mul_lt_mul_of_pos_right hC he).trans_le h

lemma scale (C : ℝ) : ∃ a : ℝ, 1 < a ∧ C < a ^ 2 :=
  ⟨|C| + 2, by linarith [abs_nonneg C], by nlinarith [le_abs_self C, abs_nonneg C]⟩

lemma profile (a : ℝ) (ha : 1 < a) :
    ∃ f u v : ℝ → ℝ, Continuous f ∧ (∀ x, |f x| < 1) ∧
      (∀ x, HasDerivAt u (v x) x) ∧ Continuous v ∧
      Tendsto u atTop (nhds 0) ∧ Tendsto u atBot (nhds 0) ∧
      Integrable (fun x => u x ^ 2) ∧ 0 < (∫ x, u x ^ 2) ∧
      (∀ x, v x + f x * u x = 0) ∧ (∀ x, a ^ 2 * v x ^ 2 ≤ u x ^ 2) := by
  let D := fun x : ℝ => a ^ 2 + x ^ 2
  let f := fun x => 2 * x / D x
  let u := fun x => (D x)⁻¹
  let v := fun x => -(f x * u x)
  have ha0 : 0 < a := by linarith
  have hD (x : ℝ) : 0 < D x := by unfold D; positivity
  have hne (x : ℝ) := (hD x).ne'
  have hc : Continuous D := by unfold D; fun_prop
  have hf : Continuous f := (continuous_const.mul continuous_id).div hc hne
  have hu : Continuous u := hc.inv₀ hne
  have hf1 (x : ℝ) : a * |f x| ≤ 1 := by
    unfold f
    rw [abs_div, abs_of_pos (hD x), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ← mul_div_assoc, div_le_iff₀ (hD x)]
    unfold D
    nlinarith [sq_nonneg (a - |x|), sq_abs x]
  have ht : Tendsto u atTop (nhds 0) := by
    apply tendsto_inv_atTop_zero.comp (show Tendsto D atTop atTop from ?_)
    exact tendsto_atTop_mono (fun x => le_add_of_nonneg_left (sq_nonneg a))
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hi : Integrable (fun x => u x ^ 2) := by
    refine integrable_inv_one_add_sq.mono_nonneg (hu.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall fun x => ?_)
    change (D x)⁻¹ ^ 2 ≤ (1 + x ^ 2)⁻¹
    rw [inv_pow]
    apply (inv_le_inv₀ (by positivity : 0 < D x ^ 2) (by positivity : 0 < 1 + x ^ 2)).mpr
    have hx : 1 + x ^ 2 ≤ D x := by unfold D; nlinarith
    nlinarith [sq_nonneg x]
  refine ⟨f, u, v, hf, ?_, ?_, (hf.mul hu).neg, ht, ?_, hi, ?_, ?_, ?_⟩
  · intro x
    nlinarith [hf1 x]
  · intro x
    have hd : HasDerivAt D (2 * x) x := by
      simpa [D] using! (((hasDerivAt_id' x).pow 2).const_add (a ^ 2))
    have he : v x = -(2 * x) / D x ^ 2 := by
      unfold v f u
      simp only [div_eq_mul_inv, ← inv_pow]
      ring
    rw [he]
    exact hd.inv (hne x)
  · simpa [Function.comp_def, u, D] using ht.comp tendsto_neg_atBot_atTop
  · apply integral_pos_of_integrable_nonneg_nonzero (x := 0) (hu.pow 2) hi
      (fun x => sq_nonneg _)
    exact pow_ne_zero _ (inv_ne_zero (hne 0))
  · intro x
    exact neg_add_cancel _
  · intro x
    unfold v
    rw [neg_sq, mul_pow, ← mul_assoc]
    have h : a ^ 2 * f x ^ 2 ≤ 1 := by
      rw [← sq_abs (f x), ← mul_pow]
      exact pow_le_one₀ (by positivity) (hf1 x)
    exact mul_le_of_le_one_left (sq_nonneg _) h

lemma coercive (c : ℝ) (u : ℝ → ℂ) (hc : 0 < c)
    (hi : Integrable (fun x => ‖((|x| + c : ℝ) : ℂ) * u x‖ ^ 2)) :
    c ^ 2 * ∫ x, ‖u x‖ ^ 2 ≤ ∫ x, ‖((|x| + c : ℝ) : ℂ) * u x‖ ^ 2 := by
  by_cases hu : Integrable (fun x => ‖u x‖ ^ 2)
  · rw [← integral_const_mul]
    apply integral_mono (hu.const_mul _) hi
    intro x
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [sq_abs]
    exact pow_le_pow_left₀ hc.le (le_add_of_nonneg_left (abs_nonneg x)) _
  · rw [integral_undef hu, mul_zero]
    exact integral_nonneg fun x => sq_nonneg _

lemma tent (C : ℝ) : ∃ u : ℝ → ℂ,
    Continuous u ∧ Integrable (fun x => ‖u x‖ ^ 2) ∧
    Integrable (fun x => ‖((|x| : ℝ) : ℂ) * u x‖ ^ 2) ∧
    C * ∫ x, ‖((|x| : ℝ) : ℂ) * u x‖ ^ 2 < ∫ x, ‖u x‖ ^ 2 := by
  obtain ⟨a, ha, hC⟩ := scale C
  have ha0 : 0 < a := by linarith
  let u := fun x : ℝ => ((max (1 - a * |x|) 0 : ℝ) : ℂ)
  have hc : Continuous u := by unfold u; fun_prop
  have hz (x : ℝ) (h : 1 ≤ a * |x|) : u x = 0 := by
    simp [u, max_eq_right (sub_nonpos.mpr h)]
  have hs : HasCompactSupport (fun x => ‖u x‖ ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    intro x hx
    apply abs_le.mp
    by_contra! h
    exact hx (by simp [hz x (by nlinarith)])
  have hi := (hc.norm.pow 2).integrable_of_hasCompactSupport (μ := volume) hs
  have hp : 0 < ∫ x, ‖u x‖ ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero (x := 0) (hc.norm.pow 2)
      hi (fun x => sq_nonneg _) (by simp [u])
  refine ⟨u, hc, hi, small C a ha0 hC _ _ hi hp (by fun_prop) (fun x => sq_nonneg _) ?_⟩
  intro x
  rcases le_total 1 (a * |x|) with h | h
  · simp [hz x h]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, mul_pow,
      ← mul_assoc, ← mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) h)

end Resolvent

open Resolvent

theorem OMA.solution : type_of% @OMA.S_mo_248436.main := by
  refine ⟨fun c f u v hc _ => energy c f u v hc, factor, ?_, ?_, coercive, tent⟩
  · intro C
    obtain ⟨a, ha, hC⟩ := scale C
    obtain ⟨f, u, v, _, _, hd, hv, ht, hl, hi, hp, _, hb⟩ := profile a ha
    exact ⟨u, v, hd, hv, ht, hl, hi,
      small C a (by linarith) hC _ _ hi hp (hv.pow 2) (fun x => sq_nonneg _) hb⟩
  · obtain ⟨f, u, v, hf, hb, hd, hv, ht, hl, hi, hp, he, _⟩ := profile 2 (by norm_num)
    exact ⟨f, u, v, hf, hb, hd, hv, ht, hl, hi, hp, he⟩
