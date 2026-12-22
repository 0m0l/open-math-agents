import OMAStatements.S_mo_274992

-- Problem: mo-274992
-- Statement: statements/mo-274992.lean (declaration OMA.S_mo_274992.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

open Set MeasureTheory
open scoped ZeroAtInfty

lemma OMA_bnd (h : C₀(ℝ, ℝ)) (q : ℝ) : ‖h q‖ ≤ ‖h‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact h.toBCF.norm_coe_le_norm q

lemma OMA_intmul (u : ℝ → ℝ) (hu : IntegrableOn u (Ioi (0 : ℝ))) (h : C₀(ℝ, ℝ)) :
    IntegrableOn (fun p => u p * h p) (Ioi (0 : ℝ)) :=
  Integrable.mul_bdd (c := ‖h‖) hu h.continuous.aestronglyMeasurable
    (ae_of_all _ (OMA_bnd h))

lemma OMA_key (K : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : IntegrableOn b (Ioi (0 : ℝ)))
    (hK : ∀ q, IntegrableOn (K q) (Ioi (0 : ℝ)))
    (hE : ∀ q, (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) ≤ r)
    (h : C₀(ℝ, ℝ)) (hfix : OMA.S_mo_274992.fixed K h)
    (hb0 : ∫ p in Ioi (0 : ℝ), b p * h p = 0) : h = 0 := by
  have hq : ∀ q, ‖h q‖ ≤ r * ‖h‖ := by
    intro q
    have e : ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p = h q := by
      have : (fun p => (K q p - a q * b p) * h p) = fun p => K q p * h p - a q * (b p * h p) := by
        funext p; ring
      rw [this, integral_sub (OMA_intmul _ (hK q) h) ((OMA_intmul _ hb h).const_mul (a q)),
        integral_const_mul, hb0, mul_zero, sub_zero]
      exact hfix q
    have hEi : IntegrableOn (fun p => |K q p - a q * b p|) (Ioi (0 : ℝ)) :=
      ((hK q).sub (hb.const_mul (a q))).abs
    rw [← e]
    calc ‖∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p‖
        ≤ ∫ p in Ioi (0 : ℝ), |K q p - a q * b p| * ‖h‖ := by
          refine norm_integral_le_of_norm_le (hEi.mul_const ‖h‖) (ae_of_all _ fun p => ?_)
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (OMA_bnd h p) (abs_nonneg _)
      _ = (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) * ‖h‖ := integral_mul_const _ _
      _ ≤ r * ‖h‖ := mul_le_mul_of_nonneg_right (hE q) (norm_nonneg _)
  have hn : ‖h‖ ≤ r * ‖h‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hr0 (norm_nonneg _))).2 fun x => ?_
    exact hq x
  have h0 : ‖h‖ = 0 := by nlinarith [norm_nonneg h]
  exact norm_eq_zero.1 h0

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by
  intro K a b r hr0 hr1 hb hK hE f g hf hg hf0
  have hlamf : (∫ p in Ioi (0 : ℝ), b p * f p) ≠ 0 := fun h0 =>
    hf0 (OMA_key K a b r hr0 hr1 hb hK hE f hf h0)
  set c : ℝ := (∫ p in Ioi (0 : ℝ), b p * g p) / (∫ p in Ioi (0 : ℝ), b p * f p) with hc
  refine ⟨c, ?_⟩
  have hfixh : OMA.S_mo_274992.fixed K (g - c • f) := by
    intro q
    have h1 : ∀ p, (g - c • f) p = g p - c * f p := fun p => rfl
    simp_rw [h1]
    have : (fun p => K q p * (g p - c * f p)) = fun p => K q p * g p - c * (K q p * f p) := by
      funext p; ring
    rw [this, integral_sub (OMA_intmul _ (hK q) g) ((OMA_intmul _ (hK q) f).const_mul c),
      integral_const_mul]
    have := hg q
    have := hf q
    unfold OMA.S_mo_274992.fixed at hf hg
    rw [hg q, hf q]
  have hb0 : ∫ p in Ioi (0 : ℝ), b p * (g - c • f) p = 0 := by
    have h1 : ∀ p, (g - c • f) p = g p - c * f p := fun p => rfl
    simp_rw [h1]
    have : (fun p => b p * (g p - c * f p)) = fun p => b p * g p - c * (b p * f p) := by
      funext p; ring
    rw [this, integral_sub (OMA_intmul _ hb g) ((OMA_intmul _ hb f).const_mul c),
      integral_const_mul, hc]
    field_simp
    ring
  have := OMA_key K a b r hr0 hr1 hb hK hE (g - c • f) hfixh hb0
  exact sub_eq_zero.1 this
