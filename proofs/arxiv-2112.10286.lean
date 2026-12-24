import OMAStatements.S_arxiv_2112_10286
import Mathlib

open MeasureTheory

namespace OMA_Helpers

lemma vol_half (a D s : ℝ) (ha : 0 < a) (U : Set ℝ)
    (hU : ∀ x ∈ U, |s - a * x ^ 2| ≤ D) (hs : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ x * y) :
    volume U ≤ ENNReal.ofReal (Real.sqrt (2 * D / a)) := by
  refine (Real.volume_le_diam U).trans (Metric.ediam_le ?_)
  intro x hx y hy
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  apply Real.abs_le_sqrt
  rw [le_div_iff₀ ha]
  have h1 := abs_le.1 (hU x hx)
  have h2 := abs_le.1 (hU y hy)
  have h3 := hs x hx y hy
  rcases le_total (x ^ 2) (y ^ 2) with h | h
  · have h4 : |x| ≤ |y| := sq_le_sq.1 h
    have h5 : x ^ 2 ≤ x * y := by
      rw [← abs_of_nonneg h3, abs_mul, ← sq_abs]
      nlinarith [abs_nonneg x]
    nlinarith
  · have h4 : |y| ≤ |x| := sq_le_sq.1 h
    have h5 : y ^ 2 ≤ x * y := by
      rw [← abs_of_nonneg h3, abs_mul, ← sq_abs]
      nlinarith [abs_nonneg y]
    nlinarith

lemma int_bound (a D C s : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (f : ℝ → ℝ)
    (hf0 : ∀ x, D < |s - a * x ^ 2| → f x = 0) (hfC : ∀ x, |f x| ≤ C) :
    |∫ x, f x| ≤ C * (2 * Real.sqrt (2 * D / a)) := by
  set S : Set ℝ := {x | |s - a * x ^ 2| ≤ D} with hS
  have hv : volume S ≤ ENNReal.ofReal (2 * Real.sqrt (2 * D / a)) := by
    have hsub : S ⊆ (S ∩ Set.Ici 0) ∪ (S ∩ Set.Iic 0) := by
      intro x hx
      rcases le_total 0 x with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [two_mul, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    refine add_le_add (vol_half a D s ha _ (fun x hx => hx.1) ?_)
      (vol_half a D s ha _ (fun x hx => hx.1) ?_)
    · intro x hx y hy
      exact mul_nonneg hx.2 hy.2
    · intro x hx y hy
      exact mul_nonneg_of_nonpos_of_nonpos hx.2 hy.2
  have hfin : volume S < ⊤ := hv.trans_lt ENNReal.ofReal_lt_top
  have h1 : ∫ x in S, f x = ∫ x, f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hf0 x (not_le.1 hx))
  rw [← h1, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hfin (fun x _ => hfC x)).trans ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hv) hC

lemma summ_base : Summable (fun k : ℤ => 3 / (1 + (k : ℝ) ^ 2)) := by
  have h1 : Summable (fun k : ℤ => 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.2 (by norm_num)
  have h2 : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) ((h1.add h2).mul_left 3)
  by_cases hk : k = 0
  · subst hk; norm_num
  · have : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    simp only [hk, if_false, add_zero]
    rw [div_eq_mul_one_div]
    gcongr
    linarith

lemma sum_bound (p C : ℝ) (hC : 0 ≤ C) (f : ℤ → ℝ)
    (hf : ∀ j : ℤ, |f j| ≤ C / (1 + (p - j) ^ 2)) :
    Summable f ∧ |∑' j, f j| ≤ C * ∑' k : ℤ, 3 / (1 + (k : ℝ) ^ 2) := by
  have h1 := summ_base.hasSum.mul_left C
  have h2 := (Equiv.subRight ⌊p⌋).hasSum_iff.2 h1
  have h3 : ∀ j : ℤ, ‖f j‖ ≤
      ((fun k : ℤ => C * (3 / (1 + (k : ℝ) ^ 2))) ∘ (Equiv.subRight ⌊p⌋)) j := by
    intro j
    refine (hf j).trans ?_
    simp only [Function.comp, Equiv.subRight_apply]
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h4 := Int.floor_le p
    have h5 := Int.lt_floor_add_one p
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = p - ⌊p⌋ := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k = j - ⌊p⌋ := ⟨_, rfl⟩
    have e1 : p - (j : ℝ) = u - k := by rw [hu, hk]; ring
    rw [e1, ← hk]
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    nlinarith [sq_nonneg (2 * k - 3 * u), mul_nonneg hu0 (sub_nonneg.2 hu1)]
  exact ⟨Summable.of_norm_bounded h2.summable h3, tsum_of_norm_bounded h2 h3⟩

section
variable (H0 w : ℝ → ℝ) (a M_H B M_w : ℝ)

lemma inner_zero (hHb : ∀ u, |H0 u| ≤ M_H) (hw0 : ∀ x, B < |x| → w x = 0)
    (α s x : ℝ) (h : B + M_H < |s - a * x ^ 2|) :
    ∫ t in (0 : ℝ)..H0 (α + x), w (s - a * x ^ 2 - t) = 0 := by
  apply intervalIntegral.integral_zero_ae
  refine Filter.Eventually.of_forall (fun t ht => hw0 _ ?_)
  have h1 : |t| ≤ |H0 (α + x)| := by
    have := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc ht)
    simpa using this
  have h2 := hHb (α + x)
  have h3 := abs_sub_abs_le_abs_sub (s - a * x ^ 2) t
  linarith

lemma inner_bound (hM : 0 ≤ M_w) (hHb : ∀ u, |H0 u| ≤ M_H) (hwb : ∀ x, |w x| ≤ M_w)
    (α s x : ℝ) :
    |∫ t in (0 : ℝ)..H0 (α + x), w (s - a * x ^ 2 - t)| ≤ M_w * M_H := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := H0 (α + x))
    (f := fun t => w (s - a * x ^ 2 - t)) (C := M_w) (fun t _ => hwb _)
  refine (Real.norm_eq_abs _ ▸ this).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (hHb _) hM

lemma inner_integrable (ha : 0 < a) (hHc : Continuous H0) (hwc : Continuous w)
    (hHb : ∀ u, |H0 u| ≤ M_H) (hw0 : ∀ x, B < |x| → w x = 0) (α s : ℝ) :
    Integrable (fun x : ℝ => ∫ t in (0 : ℝ)..H0 (α + x), w (s - a * x ^ 2 - t)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · unfold Function.uncurry
      fun_prop
    · fun_prop
  · set r := (|s| + |B + M_H|) / a + 1 with hr
    refine HasCompactSupport.intro (K := Set.Icc (-r) r) isCompact_Icc (fun x hx => ?_)
    apply inner_zero H0 w a M_H B hHb hw0
    have hx' : r < |x| := by
      by_contra hc
      exact hx (abs_le.1 (not_lt.1 hc))
    have hr1 : 1 ≤ r := by
      have : 0 ≤ (|s| + |B + M_H|) / a := by positivity
      linarith
    have h1 : r < x ^ 2 := by
      rw [← sq_abs]; nlinarith
    have h2 : a * r = |s| + |B + M_H| + a := by
      rw [hr]; field_simp
    have h3 : a * r < a * x ^ 2 := mul_lt_mul_of_pos_left h1 ha
    have h4 := le_abs_self s
    have h5 := le_abs_self (B + M_H)
    have h6 := neg_abs_le (s - a * x ^ 2)
    linarith
end

end OMA_Helpers

open OMA_Helpers OMA.S_arxiv_2112_10286 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10286.main := by
  intro K H0 w A0 R0 M_H L_H γ B M_w L_w C_K c₁ c₂ μ δ₀ hR hMH hLH hγ hγ1 hB hMw hLw hCK hc1 hc2
    hμ hμ1 hδ hδ1 hHc hHb hHh hw0 hwb hwL hKb hKh
  have ha : 0 < R0 / 2 := by positivity
  have hwc : Continuous w := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L_w, hLw⟩) (fun x y => ?_)).continuous
    rw [Real.dist_eq, Real.dist_eq]
    exact hwL x y
  set T := ∑' k : ℤ, 3 / (1 + (k : ℝ) ^ 2) with hT
  have hT0 : 0 ≤ T := tsum_nonneg (fun k => by positivity)
  set V := 2 * Real.sqrt (2 * (B + M_H + 1) / (R0 / 2)) with hV
  have hV0 : 0 ≤ V := by positivity
  have hint := fun α s => inner_integrable H0 w (R0 / 2) M_H B ha hHc hwc hHb hw0 α s
  have hzero := fun α s x h => inner_zero H0 w (R0 / 2) M_H B hHb hw0 α s x h
  have hG : ∀ α s, |gL A0 R0 H0 w α s| ≤ |A0| * (M_w * M_H * V) := by
    intro α s
    unfold gL
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact int_bound (R0 / 2) (B + M_H + 1) _ s ha (by positivity) _
      (fun x hx => hzero α s x (by linarith))
      (fun x => inner_bound H0 w (R0 / 2) M_H M_w hMw hHb hwb α s x)
  have hG1 : ∀ α s d, |gL A0 R0 H0 w (α + d) s - gL A0 R0 H0 w α s|
      ≤ |A0| * (M_w * (L_H * |d| ^ γ) * V) := by
    intro α s d
    unfold gL
    rw [← mul_sub, abs_mul, ← integral_sub (hint _ _) (hint _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine int_bound (R0 / 2) (B + M_H + 1) _ s ha (by positivity) _ (fun x hx => ?_) (fun x => ?_)
    · rw [hzero _ s x (by linarith), hzero _ s x (by linarith), sub_zero]
    · have hc : Continuous (fun t => w (s - R0 / 2 * x ^ 2 - t)) := by fun_prop
      rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_w)
        (fun t _ => hwb _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hMw
      have := hHh (α + x) d
      rwa [show α + x + d = α + d + x by ring] at this
  have hG3 : ∀ α s d, |d| ≤ 1 → |gL A0 R0 H0 w α (s - d) - gL A0 R0 H0 w α s|
      ≤ |A0| * (L_w * |d| * M_H * V) := by
    intro α s d hd
    unfold gL
    rw [← mul_sub, abs_mul, ← integral_sub (hint _ _) (hint _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine int_bound (R0 / 2) (B + M_H + 1) _ s ha (by positivity) _ (fun x hx => ?_) (fun x => ?_)
    · rw [hzero _ s x (by linarith), hzero _ (s - d) x ?_, sub_zero]
      have h1 := abs_sub_abs_le_abs_sub (s - R0 / 2 * x ^ 2) d
      rw [show s - d - R0 / 2 * x ^ 2 = s - R0 / 2 * x ^ 2 - d by ring]
      linarith
    · have hc : ∀ s, Continuous (fun t => w (s - R0 / 2 * x ^ 2 - t)) := by
        intro s; fun_prop
      rw [← intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _)
        ((hc _).intervalIntegrable _ _), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L_w * |d|)
        (fun t _ => ?_)).trans ?_
      · refine (hwL _ _).trans (le_of_eq ?_)
        rw [← abs_neg d]
        congr 2
        ring
      · rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (hHb _) (by positivity)
  set G := |A0| * (M_w * M_H * V) with hGdef
  have hG0 : 0 ≤ G := by positivity
  -- products are controlled termwise
  have key : ∀ (k g : ℤ → ℝ) (p c E : ℝ), 0 ≤ c → 0 ≤ E →
      (∀ j : ℤ, |k j| ≤ c / (1 + (p - j) ^ 2)) → (∀ j, |g j| ≤ E) →
      Summable (fun j => k j * g j) ∧ |∑' j, k j * g j| ≤ c * E * T := by
    intro k g p c E hc hE hk hg
    refine sum_bound p (c * E) (by positivity) _ (fun j => ?_)
    rw [abs_mul, mul_div_right_comm]
    exact mul_le_mul (hk j) (hg j) (abs_nonneg _) (by positivity)
  have hS : ∀ α p q, Summable (fun j : ℤ => K (p - j) * gL A0 R0 H0 w α (j - q)) :=
    fun α p q => (key _ _ p C_K G hCK hG0 (fun j => hKb _) (fun j => hG _ _)).1
  refine ⟨C_K * (|A0| * (M_w * L_H * V)) * T, c₁ * (1 + c₂ ^ 2) * G * T,
    C_K * (|A0| * (L_w * M_H * V)) * T, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro α p q d _
    unfold psiL
    rw [← (hS _ _ _).tsum_sub (hS _ _ _)]
    simp only [← mul_sub]
    refine (key _ _ p C_K _ hCK (by positivity) (fun j => hKb _)
      (fun j => hG1 α (j - q) d)).2.trans (le_of_eq ?_)
    ring
  · intro α p q d hd
    unfold psiL
    rw [← (hS _ _ _).tsum_sub (hS _ _ _)]
    simp only [← sub_mul]
    refine (key _ _ p (c₁ * (1 + c₂ ^ 2) * |d| ^ μ) G (by positivity) hG0 (fun j => ?_)
      (fun j => hG _ _)).2.trans (le_of_eq ?_)
    · have h := hKh (p - j) d hd
      rw [show p - (j : ℝ) + d = p + d - j by ring] at h
      refine h.trans ?_
      have hdμ : |d| ≤ |d| ^ μ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg d) (hd.trans hδ1) hμ.le hμ1.le
      have hdp : 0 ≤ |d| ^ μ := by positivity
      split_ifs with hc
      · gcongr
        nlinarith [mul_le_mul_of_nonneg_left hdμ hc1, mul_nonneg (mul_nonneg hc1 (sq_nonneg c₂)) hdp]
      · rw [le_div_iff₀ (by positivity)]
        have h7 : (p - (j : ℝ)) ^ 2 ≤ c₂ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 hc).le 2
        nlinarith [mul_le_mul_of_nonneg_left h7 (mul_nonneg hc1 hdp)]
    · ring
  · intro α p q d hd
    unfold psiL
    rw [← (hS _ _ _).tsum_sub (hS _ _ _)]
    simp only [← mul_sub]
    refine (key _ _ p C_K (|A0| * (L_w * |d| * M_H * V)) hCK (by positivity) (fun j => hKb _)
      (fun j => ?_)).2.trans (le_of_eq ?_)
    · have := hG3 α (j - q) d (hd.trans hδ1)
      rwa [show (j : ℝ) - q - d = j - (q + d) by ring] at this
    · ring
