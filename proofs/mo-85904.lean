import OMAStatements.S_mo_85904
import Mathlib

/-!
The statement is false. Take `atZero = 1`, `f = -1` (constant), `g = id` and zero initial data. Then
`v = deriv y` has derivative `-H(y 0) = -1` at `0`, so `v < 0` on some `(0, δ)`, hence (mean value
theorem) `y < 0` there, so `v' = -H(y) = 0` there and (mean value theorem again) `v = v 0 = 0` on
`(0, δ)`, a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by
  intro h
  obtain ⟨s, y, hs, h0s, hy0, hv0, hsol⟩ := h 1 zero_le_one le_rfl (fun _ => -1) id
    ⟨0, LipschitzWith.const _⟩ ⟨1, LipschitzWith.id⟩ 0 0 0
  have hderiv : ∀ t ∈ s, HasDerivAt (deriv y) (-OMA.S_mo_85904.heaviside 1 (y t)) t :=
    fun t ht => (hsol t ht).2.congr_deriv (by simp)
  have hH0 : OMA.S_mo_85904.heaviside 1 0 = 1 := by
    unfold OMA.S_mo_85904.heaviside
    simp
  have hHneg : ∀ x : ℝ, x < 0 → OMA.S_mo_85904.heaviside 1 x = 0 := by
    intro x hx
    unfold OMA.S_mo_85904.heaviside
    rw [if_pos hx]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs 0 h0s
  have hIn : ∀ t : ℝ, 0 ≤ t → t < ε → t ∈ s := fun t h1 h2 =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h1]; exact h2)
  have hd0 : HasDerivAt (deriv y) (-1) 0 := (hderiv 0 h0s).congr_deriv (by rw [hy0, hH0])
  have hlim := hasDerivAt_iff_tendsto_slope.1 hd0
  have hev1 : ∀ᶠ t in nhdsWithin (0:ℝ) {0}ᶜ, slope (deriv y) 0 t < 0 :=
    hlim.eventually (gt_mem_nhds (show (-1:ℝ) < 0 by norm_num))
  have hev : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), slope (deriv y) 0 t < 0 :=
    Filter.Eventually.filter_mono
      (nhdsWithin_mono _ fun t ht => Set.mem_compl_singleton_iff.2 (Set.mem_Ioi.1 ht).ne') hev1
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hδ0 : (0:ℝ) < δ := hδ
  have hvneg : ∀ t : ℝ, 0 < t → t < δ → deriv y t < 0 := by
    intro t h1 h2
    have hsl : slope (deriv y) 0 t < 0 := hδs ⟨h1, h2⟩
    rw [slope_def_field, hv0, sub_zero, sub_zero] at hsl
    by_contra hc
    exact absurd hsl (not_lt.2 (div_nonneg (not_lt.1 hc) h1.le))
  have hm0 : 0 < min δ ε := lt_min hδ0 hε
  have hyneg : ∀ t : ℝ, 0 < t → t < min δ ε → y t < 0 := by
    intro t h1 h2
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope y (deriv y) h1
      (fun x hx => (hsol x (hIn x hx.1
        (by linarith [hx.2, min_le_right δ ε]))).1.continuousAt.continuousWithinAt)
      (fun x hx => (hsol x (hIn x hx.1.le
        (by linarith [hx.2, min_le_right δ ε]))).1.hasDerivAt)
    have hvc := hvneg c hc.1 (by linarith [hc.2, min_le_left δ ε])
    rw [hceq, hy0, sub_zero, sub_zero] at hvc
    by_contra hcon
    exact absurd hvc (not_lt.2 (div_nonneg (not_lt.1 hcon) h1.le))
  have ht1 : 0 < min δ ε / 2 := by linarith
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (deriv y)
    (fun x => -OMA.S_mo_85904.heaviside 1 (y x)) ht1
    (fun x hx => (hderiv x (hIn x hx.1
      (by linarith [hx.2, min_le_right δ ε]))).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (hIn x hx.1.le (by linarith [hx.2, min_le_right δ ε])))
  have hyc := hyneg c hc.1 (by linarith [hc.2])
  have hceq' : -OMA.S_mo_85904.heaviside 1 (y c) =
      (deriv y (min δ ε / 2) - deriv y 0) / (min δ ε / 2 - 0) := hceq
  rw [hHneg _ hyc, hv0, sub_zero, sub_zero, neg_zero, eq_div_iff ht1.ne', zero_mul] at hceq'
  have hlt := hvneg (min δ ε / 2) ht1 (by linarith [min_le_left δ ε])
  linarith
