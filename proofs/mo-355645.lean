import OMAStatements.S_mo_355645
import Mathlib
open OMA.S_mo_355645 MeasureTheory Set Filter
open scoped Topology ContDiff
private lemma rout (x v : E) : ∃ w : E, (w = v ∨ w = -v) ∧ ∀ t : ℝ, 0 ≤ t → radius x ≤ radius (x + t • w) := by
  have h (w : E) (hw : 0 ≤ x 0 * w 0 + x 1 * w 1) (t : ℝ) (ht : 0 ≤ t) : radius x ≤ radius (x + t • w) := by
    apply Real.sqrt_le_sqrt
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ht hw, sq_nonneg (t * w 0), sq_nonneg (t * w 1)]
  by_cases hv : 0 ≤ x 0 * v 0 + x 1 * v 1
  · exact ⟨v, Or.inl rfl, h v hv⟩
  · refine ⟨-v, Or.inr rfl, h _ ?_⟩
    simp only [PiLp.neg_apply]; linarith
private lemma grad (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (a : ℝ) (ha : 0 ≤ a)
    (h0 : ∀ x, |f x| ≤ 1 / wt a x) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 1 / wt a x) (x : E) : ‖fderiv ℝ f x‖ ≤ 3 / wt a x := by
  have hp : 0 < wt a x := Real.rpow_pos_of_pos (by unfold radius; positivity) _
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  obtain ⟨w,hw,hr⟩ := rout x v
  have hn : ‖w‖ = 1 := by rcases hw with rfl|rfl <;> simpa using hv
  let z := fun t : ℝ => x + t • w
  have hz (t : ℝ) : HasDerivAt z w t := by simpa [z] using (hasDerivAt_id t).smul_const w |>.const_add x
  have H (t : ℝ) (ht : 0 ≤ t) : 1 / wt a (z t) ≤ 1 / wt a x := by
    apply one_div_le_one_div_of_le hp
    exact Real.rpow_le_rpow (by unfold radius; positivity) (by linarith [hr t ht]) ha
  have df := hf.differentiable (by norm_num)
  have dg := (hf.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞) + 1 ≤ ⊤))).differentiable (by norm_num)
  let g := fun t => f (z t)
  let D := fun t => fderiv ℝ f (z t) w
  have hd (t : ℝ) : HasDerivAt g (D t) t := (df (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope g D (by norm_num : (0:ℝ)<1) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hcD : |D c| ≤ 2 / wt a x := by
    rw [he]; simp only [sub_zero, div_one]
    calc |g 1 - g 0| ≤ |g 1| + |g 0| := abs_sub _ _
         _ ≤ 1 / wt a x + 1 / wt a x := add_le_add ((h0 _).trans (H 1 (by norm_num))) ((h0 _).trans (H 0 le_rfl))
         _ = _ := by ring
  let F := fun t => fderiv ℝ f (z t)
  have hF (t : ℝ) : HasDerivAt F (fderiv ℝ (fderiv ℝ f) (z t) w) t := (dg (z t)).hasFDerivAt.comp_hasDerivAt t (hz t)
  have hb (t : ℝ) (ht : t ∈ Ico 0 c) : ‖fderiv ℝ (fderiv ℝ f) (z t) w‖ ≤ 1 / wt a x := by
    simpa [hn] using ((fderiv ℝ (fderiv ℝ f) (z t)).le_opNorm w).trans (mul_le_mul_of_nonneg_right ((h2 _).trans (H t ht.1)) (norm_nonneg w))
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hF t).hasDerivWithinAt) hb c ⟨hc.1.le,le_rfl⟩
  have hm' : ‖F c - F 0‖ ≤ 1 / wt a x := by
    apply hm.trans; simp only [sub_zero]; exact mul_le_of_le_one_right (by positivity) hc.2.le
  have hh := ((F c - F 0).le_opNorm w).trans (mul_le_mul_of_nonneg_right hm' (norm_nonneg w))
  change ‖D c - D 0‖ ≤ _ at hh
  rw [Real.norm_eq_abs,hn,mul_one] at hh
  have hl : |D 0| ≤ |D c| + |D c - D 0| := by
    simpa only [sub_sub_cancel] using (abs_sub (D c) (D c - D 0))
  have hend : |D 0| ≤ 3 / wt a x := by
    calc
      |D 0| ≤ |D c| + |D c - D 0| := hl
      _ ≤ 2 / wt a x + 1 / wt a x := add_le_add hcD hh
      _ = 3 / wt a x := by ring
  rcases hw with rfl|rfl <;> simpa [D,z] using hend
theorem OMA.solution : type_of% @OMA.S_mo_355645.main := by
  intro K f a b _ H hf hb hba ha h0 _ h2
  apply H f a a _ 1 3 hf (by linarith) ha (by linarith) ha (by rw [min_self]; linarith) h0
  exact grad f hf a (by linarith) h0 h2
