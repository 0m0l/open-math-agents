import OMAStatements.S_arxiv_2105_06985
import Mathlib

open Set
open scoped NNReal

private lemma gb {k d t : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d) : gronwallBound 0 k d t ≤ d * t * Real.exp (k*t) := by
  unfold gronwallBound
  split_ifs with h
  · simp [h]
  · simp only [zero_mul, zero_add]
    rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_le_of_ne hk (Ne.symm h))]
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(k*t))) (Real.exp_pos (k*t)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at H
    nlinarith [mul_nonneg hd (show 0 ≤ k*t*Real.exp (k*t) - (Real.exp (k*t)-1) by linarith)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06985.main := by
  intro r L δ T x y _ hL hδ hT hx hy hxd hyd
  let f := fun t => x t - y t
  let v := fun t => Real.sqrt (2*r t (x t)) - (Real.sqrt (2*r t (y t)) + δ)
  have D (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt f (v t) (Ici 0) t := (hxd t ht).sub (hyd t ht)
  have C : ContinuousOn f (Icc 0 T) := fun t ht => (D t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have B (t : ℝ) (ht : t ∈ Ico 0 T) : ‖v t‖ ≤ (L:ℝ)*‖f t‖ + δ := by
    have H := hL t ht.1 t ht.1 (x t) (y t)
    simp only [sub_self, abs_zero, zero_add] at H
    simp only [v, f, Real.norm_eq_abs, ← sub_sub]
    grind
  have H := norm_le_gronwallBound_of_norm_deriv_right_le C (fun t ht => (D t ht.1).mono (Ici_subset_Ici.mpr ht.1)) (show ‖f 0‖ ≤ 0 by simp [f,hx,hy]) B
  apply csSup_le ((nonempty_Icc.mpr hT.le).image _)
  rintro _ ⟨t, ht, rfl⟩
  have Q := H t ht
  simp only [f,Real.norm_eq_abs,sub_zero] at Q
  refine Q.trans ((gb L.coe_nonneg hδ.le).trans ?_)
  gcongr
  linarith [ht.2]
  grind
