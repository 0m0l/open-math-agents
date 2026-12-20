import OMAStatements.S_mo_201614

namespace OMA.P201614

open OMA.S_mo_201614 MeasureTheory Set Filter

noncomputable def Ω0 : Set (Fin 1 → ℝ) := {x | 0 < x 0 ∧ x 0 < Real.pi}
noncomputable def Q0 : Set ((Fin 1 → ℝ) × ℝ) := Ω0 ×ˢ Ioi (0 : ℝ)
noncomputable def u0 (x : Fin 1 → ℝ) : ℝ := 1 + (1 / 2 : ℝ) * Real.cos (x 0)
noncomputable def v0 (p : (Fin 1 → ℝ) × ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp (-p.2) * Real.cos (p.1 0)
noncomputable def Gv0 (p : (Fin 1 → ℝ) × ℝ) : (Fin 1 → ℝ) × ℝ :=
  (fun _ => -(1 / 2 : ℝ) * Real.exp (-p.2) * Real.sin (p.1 0),
    -(1 / 2 : ℝ) * Real.exp (-p.2) * Real.cos (p.1 0))
noncomputable def W0 (p : (Fin 1 → ℝ) × ℝ) : ℝ := Real.exp (-p.2) * u0 p.1
noncomputable def GW0 (p : (Fin 1 → ℝ) × ℝ) : (Fin 1 → ℝ) × ℝ :=
  (fun _ => -(1 / 2 : ℝ) * Real.exp (-p.2) * Real.sin (p.1 0), -Real.exp (-p.2) * u0 p.1)

lemma Ω0_domain : IsBoundedSmoothDomain (by norm_num : 0 < 1) Ω0 := by
  have hne : Ω0.Nonempty :=
    ⟨fun _ => 1, by simp only [Ω0, mem_ofPred_eq]; exact ⟨by norm_num, by linarith [Real.pi_gt_three]⟩⟩
  have hopen : IsOpen Ω0 :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  have hconv : Convex ℝ Ω0 := by
    intro x hx y hy a b ha hb hab
    simp only [Ω0, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    by_cases ha0 : a = 0
    · simp only [ha0, zero_mul, zero_add] at hab ⊢; rw [hab]; simp only [one_mul]; exact hy
    · by_cases hb0 : b = 0
      · simp only [hb0, zero_mul, add_zero] at hab ⊢; rw [hab]; simp only [one_mul]; exact hx
      · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        constructor <;> nlinarith
  have hbdd : Bornology.IsBounded Ω0 := by
    refine isBounded_iff_forall_norm_le.2 ⟨Real.pi, fun x hx => ?_⟩
    rw [pi_norm_le_iff_of_nonneg Real.pi_pos.le]
    intro i; simp only [Ω0, mem_ofPred_eq] at hx
    rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2.le
  refine ⟨hne, hopen, ⟨hne, hconv.isPreconnected⟩, hbdd, fun x₀ hx₀ => ?_⟩
  have hcl : closure Ω0 ⊆ {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ Real.pi} :=
    closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) continuous_const))
  have hx₀_not : x₀ ∉ Ω0 := fun h => hx₀.2 (by rw [hopen.interior_eq]; exact h)
  have hx₀_le := hcl hx₀.1
  simp only [mem_ofPred_eq, Ω0, not_and_or, not_lt] at hx₀_le hx₀_not
  rcases hx₀_not with h0 | hpi
  · refine ⟨{x | x 0 < Real.pi}, {x | x 0 < Real.pi}, id, id,
      isOpen_lt (continuous_apply 0) continuous_const, isOpen_lt (continuous_apply 0) continuous_const,
      by simp [le_antisymm h0 hx₀_le.1, Real.pi_pos], by simp, fun _ _ => rfl, fun _ _ => rfl,
      contDiffOn_id, contDiffOn_id, fun x hx => by
        simp only [Ω0, mem_ofPred_eq, id_eq] at hx ⊢; exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩⟩
  · let Φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ => Real.pi - x 0
    have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ :=
      contDiff_pi.2 fun _ => contDiff_const.sub (contDiff_apply ℝ ℝ 0)
    refine ⟨{x | 0 < x 0}, {x | x 0 < Real.pi}, Φ, Φ,
      isOpen_lt continuous_const (continuous_apply 0), isOpen_lt (continuous_apply 0) continuous_const,
      by simp [le_antisymm hx₀_le.2 hpi, Real.pi_pos], ?_, ?_, ?_, hΦ.contDiffOn, hΦ.contDiffOn,
      fun x hx => by simp only [Ω0, mem_ofPred_eq, Φ] at hx ⊢; exact ⟨fun h => by linarith, fun h => ⟨hx, by linarith⟩⟩⟩
    · ext y; simp only [mem_image, mem_ofPred_eq, Φ]
      exact ⟨fun ⟨x, hx, h⟩ => h ▸ by linarith, fun hy => ⟨fun _ => Real.pi - y 0, by linarith,
        funext fun i => by simp [Fin.fin_one_eq_zero i]⟩⟩
    · intro x _; ext i; simp [Φ, Fin.fin_one_eq_zero i]
    · intro y _; ext i; simp [Φ, Fin.fin_one_eq_zero i]

noncomputable def e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
noncomputable def eQ : (Fin 1 → ℝ) × ℝ ≃ᵐ ℝ × ℝ := e1.prodCongr (MeasurableEquiv.refl ℝ)
lemma mp_e1 : MeasurePreserving e1 volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
lemma mp_eQ : MeasurePreserving eQ volume volume := mp_e1.prod (MeasurePreserving.id volume)

lemma volume_Ω0 : volume.real Ω0 = Real.pi := by
  have hpre : Ω0 = e1 ⁻¹' Ioo 0 Real.pi := by ext x; rfl
  rw [Measure.real_def, hpre, mp_e1.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le]

lemma finite_Ω0 : Fact (volume Ω0 < ⊤) := ⟨by
  have hpre : Ω0 = e1 ⁻¹' Ioo 0 Real.pi := by ext x; rfl
  rw [hpre, mp_e1.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top⟩

lemma integral_Ω0 (f : ℝ → ℝ) : (∫ x in Ω0, f (x 0)) = ∫ t in (0 : ℝ)..Real.pi, f t := by
  have hpre : Ω0 = e1 ⁻¹' Ioo 0 Real.pi := by ext x; rfl
  have h1 : (∫ x in Ω0, f (x 0)) = ∫ t in Ioo (0 : ℝ) Real.pi, f t := by
    rw [hpre]; simpa [e1] using mp_e1.setIntegral_preimage_emb e1.measurableEmbedding f (Ioo 0 Real.pi)
  rw [h1, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le Real.pi_pos.le]

lemma integral_Q0 (f : (Fin 1 → ℝ) × ℝ → ℝ) :
    (∫ p in Q0, f p) = ∫ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioi (0 : ℝ), f (fun _ => q.1, q.2) := by
  have hpre : Q0 = eQ ⁻¹' (Ioo (0 : ℝ) Real.pi ×ˢ Ioi (0 : ℝ)) := by ext ⟨x, y⟩; rfl
  rw [hpre]
  have h := mp_eQ.setIntegral_preimage_emb eQ.measurableEmbedding
    (fun q : ℝ × ℝ => f (fun _ => q.1, q.2)) (Ioo (0 : ℝ) Real.pi ×ˢ Ioi (0 : ℝ))
  have heq : (fun p : (Fin 1 → ℝ) × ℝ => f (fun _ => (eQ p).1, (eQ p).2)) = f := by
    funext ⟨x, y⟩; congr 1; exact Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl) rfl
  rwa [heq] at h

lemma meanVal_u0 : meanVal Ω0 u0 = 1 := by
  simp only [meanVal, u0, volume_Ω0]
  rw [integral_Ω0 (fun t => 1 + (1 / 2 : ℝ) * Real.cos t)]
  have h : (∫ t in (0 : ℝ)..Real.pi, 1 + (1 / 2 : ℝ) * Real.cos t) = Real.pi := by
    rw [intervalIntegral.integral_add ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => (1 / 2 : ℝ) * Real.cos t).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi, Real.sin_zero, sub_self, mul_zero, add_zero]
  rw [h, div_self Real.pi_ne_zero]

lemma memLp_exp_Q0 : MemLp (fun p : (Fin 1 → ℝ) × ℝ => Real.exp (-p.2)) 2 (volume.restrict Q0) := by
  have hpre : Q0 = eQ ⁻¹' (Ioo (0 : ℝ) Real.pi ×ˢ Ioi (0 : ℝ)) := by ext ⟨x, y⟩; rfl
  have hexp : IntegrableOn (fun q : ℝ × ℝ => (Real.exp (-q.2)) ^ 2) (Ioo (0 : ℝ) Real.pi ×ˢ Ioi (0 : ℝ)) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by simp
    have h2 : Integrable (fun y : ℝ => (Real.exp (-y)) ^ 2) (volume.restrict (Ioi (0 : ℝ))) := by
      refine (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by norm_num; linarith [mem_Ioi.1 hy])
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, one_mul] using h1.mul_prod h2
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hexpQ : Integrable (fun p : (Fin 1 → ℝ) × ℝ => (Real.exp (-p.2)) ^ 2) (volume.restrict Q0) := by
    rw [hpre]; exact (mp_eQ.integrableOn_comp_preimage eQ.measurableEmbedding).2 hexp
  simpa only [Real.norm_eq_abs, sq_abs] using hexpQ

lemma memLp_exp_bound_Q0 {E : Type*} [NormedAddCommGroup E] (f : (Fin 1 → ℝ) × ℝ → E)
    (C : ℝ) (hf : Continuous f) (hbd : ∀ p, ‖f p‖ ≤ C * Real.exp (-p.2)) :
    MemLp f 2 (volume.restrict Q0) := by
  refine (memLp_exp_Q0.const_mul C).mono' hf.aestronglyMeasurable ?_
  filter_upwards with p
  exact hbd p

lemma memLp_W0 : MemLp W0 2 (volume.restrict Q0) := by
  refine memLp_exp_bound_Q0 W0 2 (by unfold W0 u0; fun_prop) fun p => ?_
  rw [Real.norm_eq_abs, W0, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := Real.abs_cos_le_one (p.1 0)
  have hc : |u0 p.1| ≤ 2 := by
    unfold u0; linarith [abs_add_le 1 ((1 / 2 : ℝ) * Real.cos (p.1 0)),
      abs_mul (1 / 2 : ℝ) (Real.cos (p.1 0)), show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  nlinarith [Real.exp_pos (-p.2)]

lemma memLp_GW0 : MemLp GW0 2 (volume.restrict Q0) := by
  refine memLp_exp_bound_Q0 GW0 2 (by unfold GW0 u0; fun_prop) fun p => ?_
  rw [Prod.norm_def, max_le_iff]; constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    simp only [GW0, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have := Real.abs_sin_le_one (p.1 0); have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    nlinarith [Real.exp_pos (-p.2)]
  · simp only [GW0, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := Real.abs_cos_le_one (p.1 0)
    have hc : |u0 p.1| ≤ 2 := by
      unfold u0; linarith [abs_add_le 1 ((1 / 2 : ℝ) * Real.cos (p.1 0)),
        abs_mul (1 / 2 : ℝ) (Real.cos (p.1 0)), show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    nlinarith [Real.exp_pos (-p.2)]

lemma memLp_v0 : MemLp v0 2 (volume.restrict Q0) := by
  refine memLp_exp_bound_Q0 v0 1 (by unfold v0; fun_prop) fun p => ?_
  rw [Real.norm_eq_abs, v0, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := Real.abs_cos_le_one (p.1 0); have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  nlinarith [Real.exp_pos (-p.2)]

lemma memLp_Gv0 : MemLp Gv0 2 (volume.restrict Q0) := by
  refine memLp_exp_bound_Q0 Gv0 1 (by unfold Gv0; fun_prop) fun p => ?_
  rw [Prod.norm_def, max_le_iff]; constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    simp only [Gv0, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have := Real.abs_sin_le_one (p.1 0); have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    nlinarith [Real.exp_pos (-p.2)]
  · simp only [Gv0, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := Real.abs_cos_le_one (p.1 0); have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    nlinarith [Real.exp_pos (-p.2)]

lemma memLp_u0 : MemLp u0 2 (volume.restrict Ω0) := by
  have := finite_Ω0
  refine MemLp.of_bound (by unfold u0; exact (by fun_prop : Continuous _).aestronglyMeasurable) 2
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]; have := Real.abs_cos_le_one (x 0)
  unfold u0; linarith [abs_add_le 1 ((1 / 2 : ℝ) * Real.cos (x 0)),
    abs_mul (1 / 2 : ℝ) (Real.cos (x 0)), show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]

lemma hasDerivAt_x_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 1 → ℝ) × ℝ → E) (hf : Differentiable ℝ f) (t y : ℝ) :
    HasDerivAt (fun r => f (fun _ => r, y)) (fderiv ℝ f (fun _ => t, y) (Pi.single 0 1, 0)) t := by
  have hpi : HasDerivAt (fun r : ℝ => (fun _ : Fin 1 => r)) (Pi.single 0 1) t := by
    rw [hasDerivAt_pi]; intro i; rw [Fin.fin_one_eq_zero i]; exact hasDerivAt_id' t
  exact (hf (fun _ => t, y)).hasFDerivAt.comp_hasDerivAt t (hpi.prodMk (hasDerivAt_const t y))

lemma hasDerivAt_y_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 1 → ℝ) × ℝ → E) (hf : Differentiable ℝ f) (x : Fin 1 → ℝ) (y : ℝ) :
    HasDerivAt (fun s => f (x, s)) (fderiv ℝ f (x, y) (0, 1)) y :=
  (hf (x, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

lemma divg_eq_deriv (F : (Fin 1 → ℝ) × ℝ → (Fin 1 → ℝ) × ℝ)
    (hF : Differentiable ℝ F) (x : Fin 1 → ℝ) (y : ℝ) :
    divg F (x, y) = deriv (fun t => (F (fun _ => t, y)).1 0) (x 0) +
      deriv (fun s => (F (x, s)).2) y := by
  unfold divg; rw [Fin.sum_univ_one]
  have hF1 : Differentiable ℝ (fun q : (Fin 1 → ℝ) × ℝ => (F q).1 0) :=
    fun q => differentiableAt_pi.1 (hF q).fst 0
  have hF2 : Differentiable ℝ (fun q : (Fin 1 → ℝ) × ℝ => (F q).2) := fun q => (hF q).snd
  have hpt : (fun _ : Fin 1 => x 0) = x := funext fun i => by rw [Fin.fin_one_eq_zero i]
  have h1 := (hasDerivAt_x_comp (fun q => (F q).1 0) hF1 (x 0) y).deriv
  have h2 := (hasDerivAt_y_comp (fun q => (F q).2) hF2 x y).deriv
  rw [hpt] at h1; rw [h1, h2]

lemma smooth_ibp_Q0 (g : (Fin 1 → ℝ) × ℝ → ℝ) (Gg : (Fin 1 → ℝ) × ℝ → (Fin 1 → ℝ) × ℝ)
    (hgC : ContDiff ℝ (⊤ : ℕ∞) g) (hGgC : Continuous Gg)
    (hGg1 : ∀ x y, deriv (fun t => g (fun _ => t, y)) (x 0) = (Gg (x, y)).1 0)
    (hGg2 : ∀ x y, deriv (fun s => g (x, s)) y = (Gg (x, y)).2)
    (hgL : MemLp g 2 (volume.restrict Q0)) (hGgL : MemLp Gg 2 (volume.restrict Q0))
    (hg0L : MemLp (fun x => g (x, 0)) 2 (volume.restrict Ω0)) :
    HasWeakGradAndTrace Ω0 g Gg (fun x => g (x, 0)) := by
  refine ⟨hgL, hGgL, hg0L, fun F hF => ?_⟩
  rcases hF with ⟨hFC, K, R, _, hKΩ, hF0⟩
  set R' := max R 1
  have hR'pos : 0 < R' := by positivity
  have hFdiff : Differentiable ℝ F := hFC.differentiable (by simp)
  have hgdiff : Differentiable ℝ g := hgC.differentiable (by simp)
  have hF1d : Differentiable ℝ (fun q : (Fin 1 → ℝ) × ℝ => (F q).1 0) :=
    fun q => differentiableAt_pi.1 (hFdiff q).fst 0
  have hF2d : Differentiable ℝ (fun q : (Fin 1 → ℝ) × ℝ => (F q).2) := fun q => (hFdiff q).snd
  have hF_zero_y : ∀ x y, R' ≤ y → F (x, y) = 0 := fun x y hy =>
    hF0 x y (Or.inr (le_trans (le_max_left R 1) hy))
  have hdiv_zero_y : ∀ x y, R' < y → divg F (x, y) = 0 := fun x y hy => by
    rw [divg_eq_deriv F hFdiff]
    have h1 : (fun t => (F (fun _ => t, y)).1 0) = fun _ => 0 := by ext t; simp [hF_zero_y _ y hy.le]
    have h2 : (fun s => (F (x, s)).2) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with s hs; simp [hF_zero_y x s hs.le]
    rw [h1, deriv_const, h2.deriv_eq]; simp
  have hF_zero_0 : ∀ y, F (fun _ => 0, y) = 0 := fun y =>
    hF0 _ y (Or.inl fun h => by have := hKΩ h; simp [Ω0] at this)
  have hF_zero_pi : ∀ y, F (fun _ => Real.pi, y) = 0 := fun y =>
    hF0 _ y (Or.inl fun h => by have := hKΩ h; simp [Ω0] at this)
  have hF1_cont : Continuous (fun q : ℝ × ℝ => fderiv ℝ (fun p => (F p).1 0) (fun _ => q.1, q.2) (Pi.single 0 1, 0)) :=
    (((contDiff_apply ℝ ℝ 0).comp (contDiff_fst.comp hFC)).continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun q : ℝ × ℝ => (fun _ : Fin 1 => q.1, q.2)) |>.clm_apply continuous_const
  have hF2_cont : Continuous (fun q : ℝ × ℝ => fderiv ℝ (fun p => (F p).2) (fun _ => q.1, q.2) (0, 1)) :=
    ((contDiff_snd.comp hFC).continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun q : ℝ × ℝ => (fun _ : Fin 1 => q.1, q.2)) |>.clm_apply continuous_const
  let A1 : ℝ × ℝ → ℝ := fun q =>
    (Gg (fun _ => q.1, q.2)).1 0 * (F (fun _ => q.1, q.2)).1 0 +
      g (fun _ => q.1, q.2) * fderiv ℝ (fun p => (F p).1 0) (fun _ => q.1, q.2) (Pi.single 0 1, 0)
  let A2 : ℝ × ℝ → ℝ := fun q =>
    (Gg (fun _ => q.1, q.2)).2 * (F (fun _ => q.1, q.2)).2 +
      g (fun _ => q.1, q.2) * fderiv ℝ (fun p => (F p).2) (fun _ => q.1, q.2) (0, 1)
  have hA1_cont : Continuous A1 :=
    (((continuous_apply 0).comp (continuous_fst.comp (hGgC.comp (by fun_prop)))).mul
      ((continuous_apply 0).comp (continuous_fst.comp (hFC.continuous.comp (by fun_prop))))).add
      ((hgC.continuous.comp (by fun_prop)).mul hF1_cont)
  have hA2_cont : Continuous A2 :=
    ((continuous_snd.comp (hGgC.comp (by fun_prop))).mul
      (continuous_snd.comp (hFC.continuous.comp (by fun_prop)))).add
      ((hgC.continuous.comp (by fun_prop)).mul hF2_cont)
  have hbox_int : ∀ (φ : ℝ × ℝ → ℝ), Continuous φ → IntegrableOn φ (Ioo 0 Real.pi ×ˢ Ioc 0 R') :=
    fun φ hφ => (hφ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self)
  have hbox_eq_Q : ∀ (φ : ℝ × ℝ → ℝ), Continuous φ → (∀ t y, R' < y → φ (t, y) = 0) →
      (∫ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioi (0 : ℝ), φ q) = ∫ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) R', φ q := by
    intro φ _ hzero
    rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioi),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioc)]
    congr 1; ext ⟨t, y⟩
    by_cases h1 : (t, y) ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioi (0 : ℝ)
    · by_cases h2 : y ≤ R'
      · have : (t, y) ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) R' := ⟨h1.1, h1.2, h2⟩; simp [h1, this]
      · have : (t, y) ∉ Ioo (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) R' := fun h => h2 h.2.2
        simp [h1, this, hzero t y (lt_of_not_ge h2)]
    · have : (t, y) ∉ Ioo (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) R' := fun h => h1 ⟨h.1, Ioc_subset_Ioi_self h.2⟩
      simp [h1, this]
  have hA1_int : (∫ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) R', A1 q) = 0 := by
    have hint := hbox_int A1 hA1_cont
    dsimp [IntegrableOn] at hint
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint ⊢
    rw [integral_prod_symm _ hint]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hftc : (∫ t in (0 : ℝ)..Real.pi, A1 (t, y)) =
        g (fun _ => Real.pi, y) * (F (fun _ => Real.pi, y)).1 0 -
          g (fun _ => 0, y) * (F (fun _ => 0, y)).1 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => g (fun _ => t, y) * (F (fun _ => t, y)).1 0) (fun t _ => ?_)
        (show IntervalIntegrable (fun t => A1 (t, y)) volume 0 Real.pi from
          (hA1_cont.comp (Continuous.prodMk_left y)).intervalIntegrable _ _)
      have hdg0 := hasDerivAt_x_comp g hgdiff t y
      have hdg : HasDerivAt (fun r => g (fun _ => r, y)) ((Gg (fun _ => t, y)).1 0) t :=
        hdg0.congr_deriv (by rw [← hdg0.deriv]; exact hGg1 (fun _ => t) y)
      exact (hdg.mul (hasDerivAt_x_comp (fun p => (F p).1 0) hF1d t y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    rw [hftc, hF_zero_pi y, hF_zero_0 y]; simp
  have hA2_int : (∫ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) R', A2 q) =
      -∫ x in Ω0, g (x, 0) * (F (x, 0)).2 := by
    have hint := hbox_int A2 hA2_cont
    dsimp [IntegrableOn] at hint
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint ⊢
    rw [integral_prod _ hint]
    have hinner : ∀ t, (∫ y in Ioc (0 : ℝ) R', A2 (t, y)) = -(g (fun _ => t, 0) * (F (fun _ => t, 0)).2) := by
      intro t
      rw [← intervalIntegral.integral_of_le hR'pos.le]
      have hftc : (∫ y in (0 : ℝ)..R', A2 (t, y)) =
          g (fun _ => t, R') * (F (fun _ => t, R')).2 - g (fun _ => t, 0) * (F (fun _ => t, 0)).2 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y => g (fun _ => t, y) * (F (fun _ => t, y)).2) (fun y _ => ?_)
          (show IntervalIntegrable (fun y => A2 (t, y)) volume 0 R' from
            (hA2_cont.comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
        have hdg0 := hasDerivAt_y_comp g hgdiff (fun _ => t) y
        have hdg : HasDerivAt (fun s => g (fun _ => t, s)) ((Gg (fun _ => t, y)).2) y :=
          hdg0.congr_deriv (by rw [← hdg0.deriv]; exact hGg2 (fun _ => t) y)
        exact (hdg.mul (hasDerivAt_y_comp (fun p => (F p).2) hF2d (fun _ => t) y)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      rw [hftc, hF_zero_y _ R' le_rfl]; simp
    simp_rw [hinner, integral_neg]; congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← integral_Ω0 (fun t => g (fun _ => t, 0) * (F (fun _ => t, 0)).2)]
    congr 1; ext x
    exact congrArg (fun z => g (z, 0) * (F (z, 0)).2) (funext fun i => by rw [Fin.fin_one_eq_zero i])
  have hfg1_cont : Continuous (fun q : ℝ × ℝ => dotProd (F (fun _ => q.1, q.2)) (Gg (fun _ => q.1, q.2))) := by
    unfold dotProd; simp only [Fin.sum_univ_one]
    exact (((continuous_apply 0).comp (continuous_fst.comp (hFC.continuous.comp (by fun_prop)))).mul
      ((continuous_apply 0).comp (continuous_fst.comp (hGgC.comp (by fun_prop))))).add
      ((continuous_snd.comp (hFC.continuous.comp (by fun_prop))).mul (continuous_snd.comp (hGgC.comp (by fun_prop))))
  have hfg2_cont : Continuous (fun q : ℝ × ℝ => g (fun _ => q.1, q.2) * divg F (fun _ => q.1, q.2)) := by
    have h_eq : (fun q : ℝ × ℝ => g (fun _ => q.1, q.2) * divg F (fun _ => q.1, q.2)) =
        fun q : ℝ × ℝ => g (fun _ => q.1, q.2) *
          (fderiv ℝ (fun p => (F p).1 0) (fun _ => q.1, q.2) (Pi.single 0 1, 0) +
            fderiv ℝ (fun p => (F p).2) (fun _ => q.1, q.2) (0, 1)) := by
      ext ⟨t, y⟩; simp only [divg, Fin.sum_univ_one]
    rw [h_eq]; exact (hgC.continuous.comp (by fun_prop)).mul (hF1_cont.add hF2_cont)
  have hsum : (∫ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) R', A1 q + A2 q) =
      -∫ x in Ω0, g (x, 0) * (F (x, 0)).2 := by
    rw [integral_add (hbox_int A1 hA1_cont) (hbox_int A2 hA2_cont), hA1_int, hA2_int, zero_add]
  have hsplit : (∫ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) R', A1 q + A2 q) =
      (∫ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) R', dotProd (F (fun _ => q.1, q.2)) (Gg (fun _ => q.1, q.2))) +
      (∫ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioc (0 : ℝ) R', g (fun _ => q.1, q.2) * divg F (fun _ => q.1, q.2)) := by
    rw [← integral_add (hbox_int _ hfg1_cont) (hbox_int _ hfg2_cont)]
    congr 1; ext ⟨t, y⟩; dsimp [A1, A2, dotProd, divg]; simp only [Fin.sum_univ_one]; ring
  rw [show Ω0 ×ˢ Ioi (0 : ℝ) = Q0 from rfl, integral_Q0 (fun p => dotProd (F p) (Gg p)),
    integral_Q0 (fun p => g p * divg F p),
    hbox_eq_Q _ hfg1_cont (fun t y hy => by simp [dotProd, hF_zero_y _ y hy.le]),
    hbox_eq_Q _ hfg2_cont (fun t y hy => by simp [hdiv_zero_y _ y hy])]
  linarith

lemma W0_weak : HasWeakGradAndTrace Ω0 W0 GW0 u0 := by
  have heq : (fun x => W0 (x, 0)) = u0 := funext fun x => by simp [W0]
  have h := smooth_ibp_Q0 W0 GW0 (by unfold W0 u0; fun_prop) (by unfold GW0 u0; fun_prop)
    (fun x y => by
      have hd := (((Real.hasDerivAt_cos (x 0)).const_mul (1 / 2 : ℝ)).const_add 1).const_mul (Real.exp (-y))
      rw [show (fun t => W0 (fun _ => t, y)) = fun t => Real.exp (-y) * (1 + (1 / 2 : ℝ) * Real.cos t) from rfl, hd.deriv]
      simp [GW0]; ring)
    (fun x y => by
      have hd := ((hasDerivAt_neg y).exp).mul_const (u0 x)
      rw [show (fun s => W0 (x, s)) = fun s => Real.exp (-s) * u0 x from rfl, hd.deriv]
      simp [GW0])
    memLp_W0 memLp_GW0 (by rw [heq]; exact memLp_u0)
  rwa [heq] at h

lemma v0_weak : HasWeakGradAndTrace Ω0 v0 Gv0 (fun x => u0 x - meanVal Ω0 u0) := by
  have heq : (fun x => v0 (x, 0)) = fun x => u0 x - meanVal Ω0 u0 :=
    funext fun x => by rw [meanVal_u0]; simp [v0, u0]
  have h := smooth_ibp_Q0 v0 Gv0 (by unfold v0; fun_prop) (by unfold Gv0; fun_prop)
    (fun x y => by
      have hd := (Real.hasDerivAt_cos (x 0)).const_mul ((1 / 2 : ℝ) * Real.exp (-y))
      rw [show (fun t => v0 (fun _ => t, y)) = fun t => (1 / 2 : ℝ) * Real.exp (-y) * Real.cos t from rfl, hd.deriv]
      simp [Gv0])
    (fun x y => by
      have hd := (((hasDerivAt_neg y).exp).const_mul (1 / 2 : ℝ)).mul_const (Real.cos (x 0))
      rw [show (fun s => v0 (x, s)) = fun s => (1 / 2 : ℝ) * Real.exp (-s) * Real.cos (x 0) from rfl, hd.deriv]
      simp [Gv0])
    memLp_v0 memLp_Gv0 (by rw [heq]; have := finite_Ω0; exact memLp_u0.sub (memLp_const _))
  rwa [heq] at h

lemma smoothTransition_deriv_zero_outside {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with hle | hge
  · by_cases hlt : t < 0
    · exact (Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs; exact Real.smoothTransition.zero_of_nonpos hs.le)).trans (by simp)
    · rw [le_antisymm hle (not_lt.1 hlt)]
      refine tendsto_nhds_unique (hc.continuousWithinAt (s := Iio 0)) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      exact ((Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Iio.mem_nhds hs] with r hr; exact Real.smoothTransition.zero_of_nonpos hr.le)).trans (by simp)).symm
  · by_cases hgt : 1 < t
    · exact (Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs; exact Real.smoothTransition.one_of_one_le hs.le)).trans (by simp)
    · rw [le_antisymm (not_lt.1 hgt) hge]
      refine tendsto_nhds_unique (hc.continuousWithinAt (s := Ioi 1)) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      exact ((Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr; exact Real.smoothTransition.one_of_one_le hr.le)).trans (by simp)).symm

lemma smoothTransition_deriv_bound :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Cst := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left C 0)
  · simp only [mem_Icc, not_and_or, not_le] at ht
    rw [smoothTransition_deriv_zero_outside (by simp only [mem_Ioo, not_and_or, not_lt]; rcases ht with h | h <;> [left; right] <;> linarith)]
    simp [le_max_right C 0]

noncomputable def χ (m : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (m : ℝ) * t - 1) * Real.smoothTransition (2 * (m : ℝ) * (Real.pi - t) - 1)
noncomputable def η (m : ℕ) (y : ℝ) : ℝ := 1 - Real.smoothTransition (y - (m : ℝ))
noncomputable def Fm (m : ℕ) (p : (Fin 1 → ℝ) × ℝ) : (Fin 1 → ℝ) × ℝ := (χ m (p.1 0) * η m p.2) • Gv0 p

lemma χ_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χ m) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma η_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (η m) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma Fm_test (m : ℕ) (hm : 2 ≤ m) : TestVecField Ω0 (Fm m) := by
  have hm0 : (0 : ℝ) < m := by positivity
  refine ⟨(((χ_contDiff m).comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)).mul
    ((η_contDiff m).comp contDiff_snd)).smul (by unfold Gv0; fun_prop), ?_⟩
  let K : Set (Fin 1 → ℝ) := (Homeomorph.funUnique (Fin 1) ℝ) ⁻¹' Icc (1 / (2 * (m : ℝ))) (Real.pi - 1 / (2 * (m : ℝ)))
  refine ⟨K, (m : ℝ) + 1, (Homeomorph.funUnique (Fin 1) ℝ).isCompact_preimage.2 isCompact_Icc, ?_, ?_⟩
  · intro x hx
    simp only [K, mem_preimage, mem_Icc, Homeomorph.funUnique_apply] at hx
    exact ⟨lt_of_lt_of_le (by positivity) hx.1, lt_of_le_of_lt hx.2 (by linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ)) by positivity])⟩
  · intro x y hxy
    rcases hxy with hx | hy
    · simp only [K, mem_preimage, mem_Icc, Homeomorph.funUnique_apply, Fin.default_eq_zero, not_and_or, not_le] at hx
      have hχ : χ m (x 0) = 0 := by
        rcases hx with hx1 | hx2
        · have : 2 * (m : ℝ) * x 0 - 1 ≤ 0 := by
            have := mul_lt_mul_of_pos_left hx1 (by positivity : 0 < 2 * (m : ℝ))
            rw [mul_one_div_cancel (by positivity)] at this; linarith
          simp [χ, Real.smoothTransition.zero_of_nonpos this]
        · have : 2 * (m : ℝ) * (Real.pi - x 0) - 1 ≤ 0 := by
            have := mul_lt_mul_of_pos_left (by linarith : Real.pi - x 0 < 1 / (2 * (m : ℝ))) (by positivity : 0 < 2 * (m : ℝ))
            rw [mul_one_div_cancel (by positivity)] at this; linarith
          simp [χ, Real.smoothTransition.zero_of_nonpos this]
      simp [Fm, hχ]
    · simp [Fm, η, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y - (m : ℝ))]

lemma v0_ext : IsHarmonicNeumannExt Ω0 (fun x => u0 x - meanVal Ω0 u0) v0 Gv0 := by
  refine ⟨v0_weak, fun φ Gφ hφ => ?_⟩
  rcases hφ with ⟨hφL, hGφL, _, hφIBP⟩
  obtain ⟨Cst, hCst0, hCst⟩ := smoothTransition_deriv_bound
  have hint_m : ∀ m : ℕ, 2 ≤ m →
      (∫ p in Q0, dotProd (Fm m p) (Gφ p)) = -(∫ p in Q0, φ p * divg (Fm m) p) := fun m hm => by
    simpa [Q0] using hφIBP (Fm m) (Fm_test m hm)
  have hdiv_Fm : ∀ m : ℕ, ∀ x : Fin 1 → ℝ, ∀ y : ℝ, divg (Fm m) (x, y) =
      deriv (χ m) (x 0) * η m y * (Gv0 (x, y)).1 0 + χ m (x 0) * deriv (η m) y * (Gv0 (x, y)).2 := by
    intro m x y
    have hFm_diff : Differentiable ℝ (Fm m) :=
      ((((χ_contDiff m).comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)).mul
        ((η_contDiff m).comp contDiff_snd)).smul (by unfold Gv0; fun_prop)).differentiable (by simp)
    rw [divg_eq_deriv (Fm m) hFm_diff]
    have hχd := ((χ_contDiff m).differentiable (by simp) (x 0)).hasDerivAt
    have hηd := ((η_contDiff m).differentiable (by simp) y).hasDerivAt
    have hG1 : HasDerivAt (fun t => -(1 / 2 : ℝ) * Real.exp (-y) * Real.sin t)
        (-(1 / 2 : ℝ) * Real.exp (-y) * Real.cos (x 0)) (x 0) :=
      (Real.hasDerivAt_sin (x 0)).const_mul (-(1 / 2 : ℝ) * Real.exp (-y))
    have hG2 : HasDerivAt (fun s => -(1 / 2 : ℝ) * Real.exp (-s) * Real.cos (x 0))
        ((1 / 2 : ℝ) * Real.exp (-y) * Real.cos (x 0)) y :=
      ((((hasDerivAt_neg y).exp).const_mul (-(1 / 2 : ℝ))).mul_const (Real.cos (x 0))).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun t => (Fm m (fun _ => t, y)).1 0)
        (deriv (χ m) (x 0) * η m y * (Gv0 (x, y)).1 0 +
          χ m (x 0) * η m y * (-(1 / 2 : ℝ) * Real.exp (-y) * Real.cos (x 0))) (x 0) :=
      ((hχd.mul_const (η m y)).mul hG1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [Fm, Gv0])
    have hd2 : HasDerivAt (fun s => (Fm m (x, s)).2)
        (χ m (x 0) * deriv (η m) y * (Gv0 (x, y)).2 +
          χ m (x 0) * η m y * ((1 / 2 : ℝ) * Real.exp (-y) * Real.cos (x 0))) y :=
      ((hηd.const_mul (χ m (x 0))).mul hG2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [Fm, Gv0])
    rw [hd1.deriv, hd2.deriv]; ring
  have hχ_bound : ∀ m : ℕ, 2 ≤ m → ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      |deriv (χ m) t * Real.sin t| ≤ 4 * Cst := by
    intro m _ t ht
    have hstD := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    have h1 : HasDerivAt (fun s => Real.smoothTransition (2 * (m : ℝ) * s - 1))
        (deriv Real.smoothTransition (2 * (m : ℝ) * t - 1) * (2 * (m : ℝ))) t :=
      (hstD _).hasDerivAt.comp t (by simpa using ((hasDerivAt_id' t).const_mul (2 * (m : ℝ))).sub_const 1)
    have h2 : HasDerivAt (fun s => Real.smoothTransition (2 * (m : ℝ) * (Real.pi - s) - 1))
        (deriv Real.smoothTransition (2 * (m : ℝ) * (Real.pi - t) - 1) * (-(2 * (m : ℝ)))) t :=
      (hstD _).hasDerivAt.comp t
        ((((hasDerivAt_const t Real.pi).sub (hasDerivAt_id' t)).const_mul (2 * (m : ℝ)) |>.sub_const 1).congr_deriv (by ring))
    have hχd : HasDerivAt (χ m) _ t := h1.mul h2
    rw [hχd.deriv]
    have hA : |deriv Real.smoothTransition (2 * (m : ℝ) * t - 1) * (2 * (m : ℝ)) *
        Real.smoothTransition (2 * (m : ℝ) * (Real.pi - t) - 1) * Real.sin t| ≤ 2 * Cst := by
      by_cases hu : 2 * (m : ℝ) * t - 1 ∈ Ioo (0 : ℝ) 1
      · have hsin : |Real.sin t| ≤ t := by
          rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ht.1.le, ht.2.le⟩)]; exact Real.sin_le ht.1.le
        have hmt : 2 * (m : ℝ) * |Real.sin t| ≤ 2 := by
          have : 2 * (m : ℝ) * t < 2 := by linarith [hu.2]
          nlinarith [show (0 : ℝ) ≤ m by positivity]
        calc _ = |deriv Real.smoothTransition (2 * (m : ℝ) * t - 1)| *
              |Real.smoothTransition (2 * (m : ℝ) * (Real.pi - t) - 1)| * (2 * (m : ℝ) * |Real.sin t|) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]; ring
          _ ≤ Cst * 1 * 2 := by
                gcongr
                · exact hCst _
                · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
          _ = 2 * Cst := by ring
      · rw [smoothTransition_deriv_zero_outside hu]; simp; linarith
    have hB : |Real.smoothTransition (2 * (m : ℝ) * t - 1) *
        (deriv Real.smoothTransition (2 * (m : ℝ) * (Real.pi - t) - 1) * -(2 * (m : ℝ))) * Real.sin t| ≤ 2 * Cst := by
      by_cases hu : 2 * (m : ℝ) * (Real.pi - t) - 1 ∈ Ioo (0 : ℝ) 1
      · have hsin : |Real.sin t| ≤ Real.pi - t := by
          rw [← Real.sin_pi_sub t, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
          exact Real.sin_le (by linarith [ht.2])
        have hmt : 2 * (m : ℝ) * |Real.sin t| ≤ 2 := by
          have : 2 * (m : ℝ) * (Real.pi - t) < 2 := by linarith [hu.2]
          nlinarith [show (0 : ℝ) ≤ m by positivity]
        calc _ = |Real.smoothTransition (2 * (m : ℝ) * t - 1)| *
              |deriv Real.smoothTransition (2 * (m : ℝ) * (Real.pi - t) - 1)| * (2 * (m : ℝ) * |Real.sin t|) := by
                rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]; ring
          _ ≤ 1 * Cst * 2 := by
                gcongr
                · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
                · exact hCst _
          _ = 2 * Cst := by ring
      · rw [smoothTransition_deriv_zero_outside hu]; simp; linarith
    calc _ ≤ |deriv Real.smoothTransition (2 * (m : ℝ) * t - 1) * (2 * (m : ℝ)) *
            Real.smoothTransition (2 * (m : ℝ) * (Real.pi - t) - 1) * Real.sin t| +
          |Real.smoothTransition (2 * (m : ℝ) * t - 1) *
            (deriv Real.smoothTransition (2 * (m : ℝ) * (Real.pi - t) - 1) * -(2 * (m : ℝ))) * Real.sin t| := by
              rw [add_mul]; exact abs_add_le _ _
      _ ≤ 4 * Cst := by linarith
  have hG1 : MemLp (fun p => (Gφ p).1 0) 2 (volume.restrict Q0) :=
    hGφL.norm.mono' (((continuous_apply 0).comp continuous_fst).comp_aestronglyMeasurable hGφL.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => (norm_le_pi_norm (Gφ p).1 0).trans (le_max_left _ _))
  have hG2 : MemLp (fun p => (Gφ p).2) 2 (volume.restrict Q0) :=
    hGφL.norm.mono' (continuous_snd.comp_aestronglyMeasurable hGφL.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => le_max_right _ _)
  have hχ_mem : ∀ m t, 0 ≤ χ m t ∧ χ m t ≤ 1 := fun m t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  have hη_mem : ∀ m y, 0 ≤ η m y ∧ η m y ≤ 1 := fun m y =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self 1 (Real.smoothTransition.nonneg _)⟩
  have hQ0_meas : MeasurableSet Q0 :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)).measurableSet.prod measurableSet_Ioi
  have hL_tend : Tendsto (fun m : ℕ => ∫ p in Q0, dotProd (Fm (m + 2) p) (Gφ p)) atTop
      (nhds (∫ p in Q0, dotProd (Gv0 p) (Gφ p))) := by
    have hbd_int : Integrable (fun p : (Fin 1 → ℝ) × ℝ => 2 * Real.exp (-p.2) * (|((Gφ p).1 0)| + |(Gφ p).2|))
        (volume.restrict Q0) := by
      have hi1 := (memLp_exp_Q0.const_mul 2).integrable_mul hG1.abs
      have hi2 := (memLp_exp_Q0.const_mul 2).integrable_mul hG2.abs
      have heq : (fun p : (Fin 1 → ℝ) × ℝ => 2 * Real.exp (-p.2) * (|(Gφ p).1 0| + |(Gφ p).2|)) =
          fun p => 2 * Real.exp (-p.2) * |(Gφ p).1 0| + 2 * Real.exp (-p.2) * |(Gφ p).2| :=
        funext fun p => mul_add _ _ _
      rw [heq]; exact hi1.add hi2
    refine tendsto_integral_of_dominated_convergence _ (fun m => ?_) hbd_int (fun m => ?_) ?_
    · have hFmC : Continuous (Fm (m + 2)) := (Fm_test (m + 2) (by omega)).1.continuous
      have h1 : AEStronglyMeasurable (fun p => (Fm (m + 2) p).1 0 * (Gφ p).1 0) (volume.restrict Q0) :=
        (((continuous_apply 0).comp (continuous_fst.comp hFmC)).aestronglyMeasurable).mul hG1.aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p => (Fm (m + 2) p).2 * (Gφ p).2) (volume.restrict Q0) :=
        ((continuous_snd.comp hFmC).aestronglyMeasurable).mul hG2.aestronglyMeasurable
      have heq : (fun p => dotProd (Fm (m + 2) p) (Gφ p)) =
          fun p => (Fm (m + 2) p).1 0 * (Gφ p).1 0 + (Fm (m + 2) p).2 * (Gφ p).2 :=
        funext fun p => by simp only [dotProd, Fin.sum_univ_one]
      rw [heq]; exact h1.add h2
    · refine Filter.Eventually.of_forall fun p => ?_
      have hc : |χ (m + 2) (p.1 0) * η (m + 2) p.2| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (hχ_mem _ _).1 (hη_mem _ _).1)]
        exact mul_le_one₀ (hχ_mem _ _).2 (hη_mem _ _).1 (hη_mem _ _).2
      have h1 : |(Gv0 p).1 0| ≤ Real.exp (-p.2) := by
        simp only [Gv0, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        have := Real.abs_sin_le_one (p.1 0); have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        nlinarith [Real.exp_pos (-p.2)]
      have h2 : |(Gv0 p).2| ≤ Real.exp (-p.2) := by
        simp only [Gv0, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        have := Real.abs_cos_le_one (p.1 0); have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        nlinarith [Real.exp_pos (-p.2)]
      have heq : dotProd (Fm (m + 2) p) (Gφ p) = (χ (m + 2) (p.1 0) * η (m + 2) p.2) *
          ((Gv0 p).1 0 * (Gφ p).1 0 + (Gv0 p).2 * (Gφ p).2) := by
        simp only [dotProd, Fin.sum_univ_one, Fm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
      rw [Real.norm_eq_abs, heq, abs_mul]
      calc |χ (m + 2) (p.1 0) * η (m + 2) p.2| * |(Gv0 p).1 0 * (Gφ p).1 0 + (Gv0 p).2 * (Gφ p).2|
          ≤ 1 * (|(Gv0 p).1 0| * |(Gφ p).1 0| + |(Gv0 p).2| * |(Gφ p).2|) := by
            gcongr
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 2 * Real.exp (-p.2) * (|(Gφ p).1 0| + |(Gφ p).2|) := by
            nlinarith [abs_nonneg ((Gφ p).1 0), abs_nonneg ((Gφ p).2), Real.exp_pos (-p.2)]
    · filter_upwards [ae_restrict_mem hQ0_meas] with p hp
      rcases hp with ⟨⟨hx0, hxpi⟩, hy0⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (Nat.ceil (1 / p.1 0) + 1)
        (max (Nat.ceil (1 / (Real.pi - p.1 0)) + 1) (Nat.ceil p.2 + 1)))] with m hm
      have hm1 : (1 / p.1 0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
        have h1 : Nat.ceil (1 / p.1 0) ≤ m := le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hm)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans h1 (by omega))
      have hm2 : (1 / (Real.pi - p.1 0) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
        have h1 : Nat.ceil (1 / (Real.pi - p.1 0)) ≤ m :=
          le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm))
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans h1 (by omega))
      have hm3 : p.2 ≤ ((m + 2 : ℕ) : ℝ) := by
        have h1 : Nat.ceil p.2 ≤ m :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans h1 (by omega))
      have hχ1 : χ (m + 2) (p.1 0) = 1 := by
        have ha : 1 ≤ 2 * ((m + 2 : ℕ) : ℝ) * p.1 0 - 1 := by
          have := mul_le_mul_of_nonneg_right hm1 hx0.le
          rw [one_div_mul_cancel hx0.ne'] at this; linarith
        have hb : 1 ≤ 2 * ((m + 2 : ℕ) : ℝ) * (Real.pi - p.1 0) - 1 := by
          have := mul_le_mul_of_nonneg_right hm2 (sub_pos.2 hxpi).le
          rw [one_div_mul_cancel (sub_pos.2 hxpi).ne'] at this; linarith
        rw [χ, Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb, mul_one]
      have hη1 : η (m + 2) p.2 = 1 := by
        rw [η, Real.smoothTransition.zero_of_nonpos (by linarith : p.2 - ((m + 2 : ℕ) : ℝ) ≤ 0), sub_zero]
      simp [Fm, hχ1, hη1]
  have hR_tend : Tendsto (fun m : ℕ => ∫ p in Q0, φ p * divg (Fm (m + 2)) p) atTop (nhds 0) := by
    have hbd_int : Integrable (fun p : (Fin 1 → ℝ) × ℝ => (5 * Cst) * Real.exp (-p.2) * |φ p|)
        (volume.restrict Q0) :=
      (memLp_exp_Q0.const_mul (5 * Cst)).integrable_mul hφL.abs
    have h0 : (∫ p in Q0, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence _ (fun m => ?_) hbd_int (fun m => ?_) ?_
    · have hdivC : Continuous (divg (Fm (m + 2))) := by
        have hFmC := (Fm_test (m + 2) (by omega)).1
        have h1 : Continuous (fun p : (Fin 1 → ℝ) × ℝ =>
            fderiv ℝ (fun q : (Fin 1 → ℝ) × ℝ => (Fm (m + 2) q).1 0) p (Pi.single 0 1, 0)) :=
          (((contDiff_apply ℝ ℝ 0).comp (contDiff_fst.comp hFmC)).continuous_fderiv (by simp)).clm_apply continuous_const
        have h2 : Continuous (fun p : (Fin 1 → ℝ) × ℝ =>
            fderiv ℝ (fun q : (Fin 1 → ℝ) × ℝ => (Fm (m + 2) q).2) p (0, 1)) :=
          ((contDiff_snd.comp hFmC).continuous_fderiv (by simp)).clm_apply continuous_const
        have heq : divg (Fm (m + 2)) = fun p =>
            fderiv ℝ (fun q : (Fin 1 → ℝ) × ℝ => (Fm (m + 2) q).1 0) p (Pi.single 0 1, 0) +
              fderiv ℝ (fun q : (Fin 1 → ℝ) × ℝ => (Fm (m + 2) q).2) p (0, 1) :=
          funext fun p => by simp only [divg, Fin.sum_univ_one]
        rw [heq]; exact h1.add h2
      exact hφL.aestronglyMeasurable.mul hdivC.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hQ0_meas] with p hp
      rcases hp with ⟨⟨hx0, hxpi⟩, _⟩
      have hdiv_eq := hdiv_Fm (m + 2) p.1 p.2
      have hηd : |deriv (η (m + 2)) p.2| ≤ Cst := by
        have hd : HasDerivAt (η (m + 2)) (-deriv Real.smoothTransition (p.2 - ((m + 2 : ℕ) : ℝ))) p.2 := by
          have hstD := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
          have h1 := (hstD _).hasDerivAt.comp p.2 ((hasDerivAt_id' p.2).sub_const ((m + 2 : ℕ) : ℝ))
          exact (((hasDerivAt_const p.2 (1 : ℝ)).sub h1).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
        rw [hd.deriv, abs_neg]; exact hCst _
      have hχb := hχ_bound (m + 2) (by omega) (p.1 0) ⟨hx0, hxpi⟩
      have hdiv_bd : |divg (Fm (m + 2)) p| ≤ 5 * Cst * Real.exp (-p.2) := by
        rw [hdiv_eq]
        simp only [Gv0]
        have ht1 : |deriv (χ (m + 2)) (p.1 0) * η (m + 2) p.2 * (-(1 / 2 : ℝ) * Real.exp (-p.2) * Real.sin (p.1 0))| ≤
            4 * Cst * Real.exp (-p.2) := by
          have hr : deriv (χ (m + 2)) (p.1 0) * η (m + 2) p.2 * (-(1 / 2 : ℝ) * Real.exp (-p.2) * Real.sin (p.1 0)) =
              (deriv (χ (m + 2)) (p.1 0) * Real.sin (p.1 0)) * η (m + 2) p.2 * (-(1 / 2 : ℝ) * Real.exp (-p.2)) := by ring
          rw [hr, abs_mul, abs_mul (deriv (χ (m + 2)) (p.1 0) * Real.sin (p.1 0)),
            abs_of_nonneg (hη_mem _ _).1, abs_mul (-(1 / 2 : ℝ)), abs_neg,
            abs_of_pos (Real.exp_pos _), show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
          have hηle := (hη_mem (m + 2) p.2).2
          have hηge := (hη_mem (m + 2) p.2).1
          have h1 : |deriv (χ (m + 2)) (p.1 0) * Real.sin (p.1 0)| * η (m + 2) p.2 ≤ 4 * Cst := by nlinarith
          nlinarith [Real.exp_pos (-p.2)]
        have ht2 : |χ (m + 2) (p.1 0) * deriv (η (m + 2)) p.2 * (-(1 / 2 : ℝ) * Real.exp (-p.2) * Real.cos (p.1 0))| ≤
            Cst * Real.exp (-p.2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hχ_mem _ _).1, abs_mul, abs_mul, abs_neg,
            abs_of_pos (Real.exp_pos _), show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
          have hχle := (hχ_mem (m + 2) (p.1 0)).2
          have hχge := (hχ_mem (m + 2) (p.1 0)).1
          have hcos := Real.abs_cos_le_one (p.1 0)
          have h1 : χ (m + 2) (p.1 0) * |deriv (η (m + 2)) p.2| ≤ Cst := by nlinarith
          have h2 : (1 / 2 : ℝ) * Real.exp (-p.2) * |Real.cos (p.1 0)| ≤ Real.exp (-p.2) := by
            nlinarith [Real.exp_pos (-p.2), abs_nonneg (Real.cos (p.1 0))]
          exact (mul_le_mul h1 h2 (by positivity) hCst0)
        exact (abs_add_le _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_mul]
      calc |φ p| * |divg (Fm (m + 2)) p| ≤ |φ p| * (5 * Cst * Real.exp (-p.2)) :=
            mul_le_mul_of_nonneg_left hdiv_bd (abs_nonneg _)
        _ = 5 * Cst * Real.exp (-p.2) * |φ p| := by ring
    · filter_upwards [ae_restrict_mem hQ0_meas] with p hp
      rcases hp with ⟨⟨hx0, hxpi⟩, _⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (Nat.ceil (2 / p.1 0) + 1)
        (max (Nat.ceil (2 / (Real.pi - p.1 0)) + 1) (Nat.ceil p.2 + 2)))] with m hm
      have hm1 : (2 / p.1 0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by
        have h1 : Nat.ceil (2 / p.1 0) + 1 ≤ m := le_trans (le_max_left _ _) hm
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (2 / p.1 0) < m + 2))
      have hm2 : (2 / (Real.pi - p.1 0) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
        have h1 : Nat.ceil (2 / (Real.pi - p.1 0)) + 1 ≤ m :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (2 / (Real.pi - p.1 0)) < m + 2))
      have hm3 : p.2 < ((m + 2 : ℕ) : ℝ) := by
        have h1 : Nat.ceil p.2 + 2 ≤ m :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil p.2 < m + 2))
      have hχd0 : deriv (χ (m + 2)) (p.1 0) = 0 := by
        have heq : χ (m + 2) =ᶠ[nhds (p.1 0)] fun _ => (1 : ℝ) := by
          let U1 : Set ℝ := {t : ℝ | 1 < 2 * ((m + 2 : ℕ) : ℝ) * t - 1}
          let U2 : Set ℝ := {t : ℝ | 1 < 2 * ((m + 2 : ℕ) : ℝ) * (Real.pi - t) - 1}
          have ho : IsOpen (U1 ∩ U2) :=
            (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ => 2 * ((m + 2 : ℕ) : ℝ) * t - 1)).inter
              (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ => 2 * ((m + 2 : ℕ) : ℝ) * (Real.pi - t) - 1))
          have hmem : p.1 0 ∈ U1 ∩ U2 := by
            constructor
            · show 1 < 2 * ((m + 2 : ℕ) : ℝ) * p.1 0 - 1
              have := mul_lt_mul_of_pos_right hm1 hx0
              rw [div_mul_cancel₀ _ hx0.ne'] at this; linarith
            · show 1 < 2 * ((m + 2 : ℕ) : ℝ) * (Real.pi - p.1 0) - 1
              have := mul_lt_mul_of_pos_right hm2 (sub_pos.2 hxpi)
              rw [div_mul_cancel₀ _ (sub_pos.2 hxpi).ne'] at this; linarith
          filter_upwards [ho.mem_nhds hmem] with t ht
          rw [χ, Real.smoothTransition.one_of_one_le ht.1.le, Real.smoothTransition.one_of_one_le ht.2.le, mul_one]
        rw [heq.deriv_eq, deriv_const]
      have hηd0 : deriv (η (m + 2)) p.2 = 0 := by
        have heq : η (m + 2) =ᶠ[nhds p.2] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hm3] with y hy
          rw [η, Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hy] : y - ((m + 2 : ℕ) : ℝ) ≤ 0), sub_zero]
        rw [heq.deriv_eq, deriv_const]
      simp [hdiv_Fm, hχd0, hηd0]
  have hL_eq : (fun m : ℕ => ∫ p in Q0, dotProd (Fm (m + 2) p) (Gφ p)) =
      fun m : ℕ => -(∫ p in Q0, φ p * divg (Fm (m + 2)) p) :=
    funext fun m => hint_m (m + 2) (by omega)
  have hR_neg : Tendsto (fun m : ℕ => -(∫ p in Q0, φ p * divg (Fm (m + 2)) p)) atTop (nhds 0) := by
    simpa using hR_tend.neg
  rw [hL_eq] at hL_tend
  exact tendsto_nhds_unique hL_tend hR_neg

noncomputable def bψ : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
noncomputable def ψ (t : ℝ) : ℝ := bψ t
noncomputable def ρ (x : ℝ) : ℝ := Real.smoothTransition ((x - Real.pi / 3) / (Real.pi / 3))
noncomputable def cutX (t : ℝ) : ℝ := Real.smoothTransition (5 - t)
noncomputable def cutY (y : ℝ) : ℝ := Real.smoothTransition (y + 1)
noncomputable def hM (M : ℝ) (p : (Fin 1 → ℝ) × ℝ) : ℝ :=
  M * ψ (M * Real.exp (-p.2) * Real.sin (p.1 0)) * ρ (p.1 0) * cutX (p.1 0) * cutY p.2
noncomputable def FM (M : ℝ) (p : (Fin 1 → ℝ) × ℝ) : (Fin 1 → ℝ) × ℝ := hM M p • Gv0 p

lemma ψ_support_bounds {t : ℝ} (ht : ψ t ≠ 0) : 1 / 2 < t ∧ t < 1 := by
  have hmem : t ∈ Function.support bψ := ht
  rw [bψ.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  change |t - 3 / 4| < 1 / 4 at hmem
  rw [abs_lt] at hmem; constructor <;> linarith

lemma ψ_eq_one {t : ℝ} (h1 : 5 / 8 ≤ t) (h2 : t ≤ 7 / 8) : ψ t = 1 := by
  refine bψ.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |t - 3 / 4| ≤ 1 / 8
  rw [abs_le]; constructor <;> linarith

lemma hM_nonneg {M : ℝ} (hM0 : 0 ≤ M) (p : (Fin 1 → ℝ) × ℝ) : 0 ≤ hM M p := by
  unfold hM ψ ρ cutX cutY
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 bψ.nonneg)
    (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)

lemma FM_test (M : ℝ) (hM2 : 2 ≤ M) : TestVecField Ω0 (FM M) := by
  have hMpos : 0 < M := by linarith
  have hψC : ContDiff ℝ (⊤ : ℕ∞) ψ := bψ.contDiff
  have hρC : ContDiff ℝ (⊤ : ℕ∞) ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hcutXC : ContDiff ℝ (⊤ : ℕ∞) cutX := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hcutYC : ContDiff ℝ (⊤ : ℕ∞) cutY := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hhMC : ContDiff ℝ (⊤ : ℕ∞) (hM M) := by
    unfold hM
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 1 → ℝ) × ℝ => M * Real.exp (-p.2) * Real.sin (p.1 0)) := by
      fun_prop
    exact (((contDiff_const.mul (hψC.comp hg)).mul (hρC.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst))).mul
      (hcutXC.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst))).mul (hcutYC.comp contDiff_snd)
  refine ⟨hhMC.smul (by unfold Gv0; fun_prop), ?_⟩
  let ε : ℝ := 1 / (2 * M * Real.exp 1)
  have hεpos : 0 < ε := by positivity
  let K : Set (Fin 1 → ℝ) := (Homeomorph.funUnique (Fin 1) ℝ) ⁻¹' Icc (Real.pi / 3) (Real.pi - ε)
  refine ⟨K, Real.log (2 * M) + 1, (Homeomorph.funUnique (Fin 1) ℝ).isCompact_preimage.2 isCompact_Icc, ?_, ?_⟩
  · intro x hx
    simp only [K, mem_preimage, mem_Icc, Homeomorph.funUnique_apply, Fin.default_eq_zero] at hx
    exact ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
  · intro x y hxy
    by_contra hne
    have hhM_ne : hM M (x, y) ≠ 0 := fun h0 => hne (by simp [FM, h0])
    unfold hM at hhM_ne
    have hψ_ne : ψ (M * Real.exp (-y) * Real.sin (x 0)) ≠ 0 := fun h => hhM_ne (by simp [h])
    have hρ_ne : ρ (x 0) ≠ 0 := fun h => hhM_ne (by simp [h])
    have hcx_ne : cutX (x 0) ≠ 0 := fun h => hhM_ne (by simp [h])
    have hcy_ne : cutY y ≠ 0 := fun h => hhM_ne (by simp [h])
    have hψb := ψ_support_bounds hψ_ne
    have hx_gt : Real.pi / 3 < x 0 := by
      by_contra hle; push Not at hle
      exact hρ_ne (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [Real.pi_pos])))
    have hx_lt5 : x 0 < 5 := by
      by_contra hge; push Not at hge
      exact hcx_ne (Real.smoothTransition.zero_of_nonpos (by linarith))
    have hy_gt : -1 < y := by
      by_contra hle; push Not at hle
      exact hcy_ne (Real.smoothTransition.zero_of_nonpos (by linarith))
    have hsin_pos : 0 < Real.sin (x 0) := by
      have hprod : 0 < M * Real.exp (-y) * Real.sin (x 0) := by linarith [hψb.1]
      exact pos_of_mul_pos_right hprod (by positivity)
    have hx_lt_pi : x 0 < Real.pi := by
      by_contra hge; push Not at hge
      have h2pi : x 0 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hsn : Real.sin (x 0) ≤ 0 := by
        have h := Real.sin_nonneg_of_mem_Icc (x := x 0 - Real.pi) ⟨by linarith, by linarith⟩
        rw [Real.sin_sub_pi] at h; linarith
      linarith
    have hsin_le : Real.sin (x 0) ≤ Real.pi - x 0 := by
      rw [← Real.sin_pi_sub]; exact Real.sin_le (by linarith)
    have hexp_le : Real.exp (-y) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    have hpi_sub : ε ≤ Real.pi - x 0 := by
      have h1 : 1 / 2 < M * Real.exp 1 * (Real.pi - x 0) := by
        have ha : M * Real.exp (-y) * Real.sin (x 0) ≤ M * Real.exp 1 * (Real.pi - x 0) := by
          have : M * Real.exp (-y) ≤ M * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_le hMpos.le
          exact mul_le_mul this hsin_le hsin_pos.le (by positivity)
        linarith [hψb.1]
      rw [show ε = (1 / 2) / (M * Real.exp 1) by unfold ε; ring, div_le_iff₀ (by positivity)]
      linarith
    have hy_lt : y < Real.log (2 * M) + 1 := by
      have h1 : 1 / 2 < M * Real.exp (-y) := by
        have := Real.sin_le_one (x 0)
        nlinarith [hψb.1, show 0 < M * Real.exp (-y) by positivity]
      have h2 : Real.exp y < 2 * M := by
        rw [Real.exp_neg] at h1
        have := mul_lt_mul_of_pos_right h1 (Real.exp_pos y)
        rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos y).ne', mul_one] at this; linarith
      have h3 : y < Real.log (2 * M) := by
        rw [← Real.log_exp y]; exact Real.log_lt_log (Real.exp_pos y) h2
      linarith
    rcases hxy with hxnot | hyge
    · exact hxnot (by simp only [K, mem_preimage, mem_Icc, Homeomorph.funUnique_apply, Fin.default_eq_zero]; exact ⟨hx_gt.le, by linarith⟩)
    · linarith

lemma divg_FM_on_Q0 (M : ℝ) (p : (Fin 1 → ℝ) × ℝ) (hp : p ∈ Q0) :
    divg (FM M) p = -(1 / 2 : ℝ) * (M * Real.exp (-p.2) * Real.sin (p.1 0)) *
      ψ (M * Real.exp (-p.2) * Real.sin (p.1 0)) * deriv ρ (p.1 0) := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨⟨hx0, hxpi⟩, hy0⟩
  have hψD : Differentiable ℝ ψ := (bψ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
  have hρD : Differentiable ℝ ρ := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (by fun_prop)).differentiable (by simp)
  have hFMD : Differentiable ℝ (FM M) := by
    have hψC : ContDiff ℝ (⊤ : ℕ∞) ψ := bψ.contDiff
    have hρC : ContDiff ℝ (⊤ : ℕ∞) ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
    have hcutXC : ContDiff ℝ (⊤ : ℕ∞) cutX := Real.smoothTransition.contDiff.comp (by fun_prop)
    have hcutYC : ContDiff ℝ (⊤ : ℕ∞) cutY := Real.smoothTransition.contDiff.comp (by fun_prop)
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin 1 → ℝ) × ℝ => M * Real.exp (-q.2) * Real.sin (q.1 0)) := by fun_prop
    have hhMC : ContDiff ℝ (⊤ : ℕ∞) (hM M) := by
      unfold hM
      exact (((contDiff_const.mul (hψC.comp hg)).mul (hρC.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst))).mul
        (hcutXC.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst))).mul (hcutYC.comp contDiff_snd)
    exact (hhMC.smul (by unfold Gv0; fun_prop)).differentiable (by simp)
  rw [divg_eq_deriv (FM M) hFMD x y]
  have hcutX_ev : cutX =ᶠ[nhds (x 0)] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds (by linarith [Real.pi_lt_four] : x 0 < 4)] with t ht
    exact Real.smoothTransition.one_of_one_le (by linarith [mem_Iio.1 ht])
  have hcutY_ev : cutY =ᶠ[nhds y] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy0] with s hs
    exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hs])
  have hcutX_val : cutX (x 0) = 1 := hcutX_ev.eq_of_nhds
  have hcutY_val : cutY y = 1 := hcutY_ev.eq_of_nhds
  let a := M * Real.exp (-y) * Real.sin (x 0)
  have hdx_eq : (fun t => (FM M (fun _ => t, y)).1 0) =ᶠ[nhds (x 0)]
      fun t => M * ψ (M * Real.exp (-y) * Real.sin t) * ρ t * (-(1 / 2 : ℝ) * Real.exp (-y) * Real.sin t) := by
    filter_upwards [hcutX_ev] with t ht
    simp only [FM, hM, Gv0, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ht, hcutY_val, mul_one]
  have hdy_eq : (fun s => (FM M (x, s)).2) =ᶠ[nhds y]
      fun s => M * ψ (M * Real.exp (-s) * Real.sin (x 0)) * ρ (x 0) * (-(1 / 2 : ℝ) * Real.exp (-s) * Real.cos (x 0)) := by
    filter_upwards [hcutY_ev] with s hs
    simp only [FM, hM, Gv0, Prod.smul_snd, smul_eq_mul, hcutX_val, hs, mul_one]
  have hd_x : HasDerivAt (fun t => M * ψ (M * Real.exp (-y) * Real.sin t) * ρ t *
      (-(1 / 2 : ℝ) * Real.exp (-y) * Real.sin t))
      (((M * (deriv ψ a * (M * Real.exp (-y) * Real.cos (x 0)))) * ρ (x 0) +
        M * ψ a * deriv ρ (x 0)) * (-(1 / 2 : ℝ) * Real.exp (-y) * Real.sin (x 0)) +
        (M * ψ a * ρ (x 0)) * (-(1 / 2 : ℝ) * Real.exp (-y) * Real.cos (x 0))) (x 0) := by
    have h1 : HasDerivAt (fun t => ψ (M * Real.exp (-y) * Real.sin t))
        (deriv ψ a * (M * Real.exp (-y) * Real.cos (x 0))) (x 0) :=
      (hψD a).hasDerivAt.comp (x 0) ((Real.hasDerivAt_sin (x 0)).const_mul (M * Real.exp (-y)))
    have h2 : HasDerivAt (fun t => -(1 / 2 : ℝ) * Real.exp (-y) * Real.sin t)
        (-(1 / 2 : ℝ) * Real.exp (-y) * Real.cos (x 0)) (x 0) :=
      (Real.hasDerivAt_sin (x 0)).const_mul (-(1 / 2 : ℝ) * Real.exp (-y))
    exact (((h1.const_mul M).mul (hρD (x 0)).hasDerivAt)).mul h2
  have hd_y : HasDerivAt (fun s => M * ψ (M * Real.exp (-s) * Real.sin (x 0)) * ρ (x 0) *
      (-(1 / 2 : ℝ) * Real.exp (-s) * Real.cos (x 0)))
      ((M * (deriv ψ a * (-(M * Real.exp (-y) * Real.sin (x 0)))) * ρ (x 0)) *
        (-(1 / 2 : ℝ) * Real.exp (-y) * Real.cos (x 0)) +
        (M * ψ a * ρ (x 0)) * ((1 / 2 : ℝ) * Real.exp (-y) * Real.cos (x 0))) y := by
    have h1 : HasDerivAt (fun s => M * Real.exp (-s) * Real.sin (x 0))
        (-(M * Real.exp (-y) * Real.sin (x 0))) y :=
      ((((hasDerivAt_neg y).exp).const_mul M).mul_const (Real.sin (x 0))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => ψ (M * Real.exp (-s) * Real.sin (x 0)))
        (deriv ψ a * (-(M * Real.exp (-y) * Real.sin (x 0)))) y :=
      (hψD a).hasDerivAt.comp y h1
    have h3 : HasDerivAt (fun s => -(1 / 2 : ℝ) * Real.exp (-s) * Real.cos (x 0))
        ((1 / 2 : ℝ) * Real.exp (-y) * Real.cos (x 0)) y :=
      ((((hasDerivAt_neg y).exp).const_mul (-(1 / 2 : ℝ))).mul_const (Real.cos (x 0))).congr_deriv (by ring)
    exact (((h2.const_mul M).mul_const (ρ (x 0)))).mul h3
  rw [hdx_eq.deriv_eq, hdy_eq.deriv_eq, hd_x.deriv, hd_y.deriv]
  change _ = -(1 / 2 : ℝ) * a * ψ a * deriv ρ (x 0)
  dsimp only [a]; ring

lemma divg_FM_support_and_bound (Cst : ℝ) (hCst0 : 0 ≤ Cst)
    (hCst : ∀ t, |deriv Real.smoothTransition t| ≤ Cst)
    (M : ℝ) (hM2 : 2 ≤ M) (p : (Fin 1 → ℝ) × ℝ) (hp : p ∈ Q0) :
    |divg (FM M) p| ≤ Cst ∧
      (divg (FM M) p ≠ 0 → Real.log (M / 2) < p.2 ∧ p.2 < Real.log (2 * M)) := by
  rw [divg_FM_on_Q0 M p hp]
  have hρd : deriv ρ (p.1 0) = deriv Real.smoothTransition ((p.1 0 - Real.pi / 3) / (Real.pi / 3)) / (Real.pi / 3) := by
    have hstD := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    have hlin : HasDerivAt (fun t : ℝ => (t - Real.pi / 3) / (Real.pi / 3)) (1 / (Real.pi / 3)) (p.1 0) :=
      ((hasDerivAt_id' (p.1 0)).sub_const (Real.pi / 3)).div_const (Real.pi / 3)
    have hd := (hstD _).hasDerivAt.comp (p.1 0) hlin
    rw [show ρ = Real.smoothTransition ∘ fun t => (t - Real.pi / 3) / (Real.pi / 3) from rfl, hd.deriv]; ring
  have hρd_bd : |deriv ρ (p.1 0)| ≤ Cst := by
    rw [hρd, abs_div, abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi / 3)]
    have h1 : |deriv Real.smoothTransition ((p.1 0 - Real.pi / 3) / (Real.pi / 3))| ≤ Cst := hCst _
    have hpi1 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (div_le_self hCst0 hpi1)
  constructor
  · by_cases hψ0 : ψ (M * Real.exp (-p.2) * Real.sin (p.1 0)) = 0
    · simp [hψ0, hCst0]
    · have hψb := ψ_support_bounds hψ0
      have hψle : |ψ (M * Real.exp (-p.2) * Real.sin (p.1 0))| ≤ 1 := by
        unfold ψ; rw [abs_of_nonneg bψ.nonneg]; exact bψ.le_one
      rw [abs_mul, abs_mul, abs_mul, abs_neg, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num,
        abs_of_pos (by linarith [hψb.1])]
      have h1 : (1 / 2 : ℝ) * (M * Real.exp (-p.2) * Real.sin (p.1 0)) *
          |ψ (M * Real.exp (-p.2) * Real.sin (p.1 0))| ≤ 1 := by
        nlinarith [hψb.1, hψb.2, abs_nonneg (ψ (M * Real.exp (-p.2) * Real.sin (p.1 0)))]
      nlinarith [abs_nonneg (deriv ρ (p.1 0))]
  · intro hne
    have hψ_ne : ψ (M * Real.exp (-p.2) * Real.sin (p.1 0)) ≠ 0 := fun h => hne (by simp [h])
    have hρd_ne : deriv ρ (p.1 0) ≠ 0 := fun h => hne (by simp [h])
    have hψb := ψ_support_bounds hψ_ne
    have hu_in : (p.1 0 - Real.pi / 3) / (Real.pi / 3) ∈ Ioo (0 : ℝ) 1 := by
      by_contra hout
      exact hρd_ne (by rw [hρd, smoothTransition_deriv_zero_outside hout, zero_div])
    have hx_lo : Real.pi / 3 < p.1 0 := by
      have := (lt_div_iff₀ (by linarith [Real.pi_pos] : 0 < Real.pi / 3)).1 hu_in.1; linarith
    have hx_hi : p.1 0 < 2 * Real.pi / 3 := by
      have := (div_lt_iff₀ (by linarith [Real.pi_pos] : 0 < Real.pi / 3)).1 hu_in.2; linarith
    have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin (p.1 0) := by
      have h3 : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 3) := by
        rw [Real.sin_pi_div_three]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      by_cases hmid : p.1 0 ≤ Real.pi / 2
      · exact h3.trans (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hmid⟩ hx_lo.le)
      · push Not at hmid
        rw [← Real.sin_pi_sub]
        exact h3.trans (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith))
    have hMpos : 0 < M := by linarith
    constructor
    · have h1 : M * Real.exp (-p.2) * (1 / 2) < 1 := by
        have : M * Real.exp (-p.2) * (1 / 2) ≤ M * Real.exp (-p.2) * Real.sin (p.1 0) :=
          mul_le_mul_of_nonneg_left hsin_ge (by positivity)
        linarith [hψb.2]
      have h2 : M / 2 < Real.exp p.2 := by
        rw [Real.exp_neg] at h1
        have := mul_lt_mul_of_pos_right h1 (Real.exp_pos p.2)
        have hl : M * (Real.exp p.2)⁻¹ * (1 / 2) * Real.exp p.2 = M / 2 := by
          field_simp [(Real.exp_pos p.2).ne']
        linarith
      rw [← Real.log_exp p.2]; exact Real.log_lt_log (by positivity) h2
    · have h1 : 1 / 2 < M * Real.exp (-p.2) := by
        have := Real.sin_le_one (p.1 0)
        nlinarith [hψb.1, show 0 < M * Real.exp (-p.2) by positivity]
      have h2 : Real.exp p.2 < 2 * M := by
        rw [Real.exp_neg] at h1
        have := mul_lt_mul_of_pos_right h1 (Real.exp_pos p.2)
        have hr : M * (Real.exp p.2)⁻¹ * Real.exp p.2 = M := by field_simp [(Real.exp_pos p.2).ne']
        linarith
      rw [← Real.log_exp p.2]; exact Real.log_lt_log (Real.exp_pos p.2) h2

lemma exists_small_divg_FM (U : (Fin 1 → ℝ) × ℝ → ℝ) (hUL : MemLp U 2 (volume.restrict Q0)) :
    ∃ k : ℕ, |∫ p in Q0, U p * divg (FM ((k : ℝ) + 2)) p| < 1 / 64 := by
  obtain ⟨Cst, hCst0, hCst⟩ := smoothTransition_deriv_bound
  have hU2 : Integrable (fun p : (Fin 1 → ℝ) × ℝ => (U p) ^ 2) (volume.restrict Q0) := by
    have h := (memLp_two_iff_integrable_sq hUL.aestronglyMeasurable).1 hUL
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hQ0_meas : MeasurableSet Q0 :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)).measurableSet.prod measurableSet_Ioi
  let δ : ℝ := 1 / (128 * (Cst ^ 2 + 1) * (Real.pi * Real.log 4 + 1))
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hδpos : 0 < δ := by positivity
  have hterm2 : (δ / 2) * Cst ^ 2 * (Real.pi * Real.log 4) < 1 / 128 := by
    have hdenom : 0 < 128 * (Cst ^ 2 + 1) * (Real.pi * Real.log 4 + 1) := by positivity
    have hnum : Cst ^ 2 * (Real.pi * Real.log 4) < (Cst ^ 2 + 1) * (Real.pi * Real.log 4 + 1) := by
      nlinarith [sq_nonneg Cst, Real.pi_pos]
    unfold δ
    have : (1 / (128 * (Cst ^ 2 + 1) * (Real.pi * Real.log 4 + 1)) / 2) * Cst ^ 2 * (Real.pi * Real.log 4) =
        (Cst ^ 2 * (Real.pi * Real.log 4)) / (256 * ((Cst ^ 2 + 1) * (Real.pi * Real.log 4 + 1))) := by
      field_simp; ring
    rw [this, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  let tailF : ℕ → (Fin 1 → ℝ) × ℝ → ℝ :=
    fun k => ({p : (Fin 1 → ℝ) × ℝ | Real.log (((k : ℝ) + 2) / 2) < p.2}).indicator (fun p => (U p) ^ 2)
  have htail_tend : Tendsto (fun k : ℕ => ∫ p in Q0, tailF k p) atTop (nhds 0) := by
    have h0 : (∫ p in Q0, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun p => (U p) ^ 2) (fun k => ?_) hU2 (fun k => ?_) ?_
    · have hm : MeasurableSet {p : (Fin 1 → ℝ) × ℝ | Real.log (((k : ℝ) + 2) / 2) < p.2} :=
        (isOpen_lt continuous_const continuous_snd).measurableSet
      exact hU2.aestronglyMeasurable.indicator hm
    · refine Filter.Eventually.of_forall fun p => ?_
      dsimp only [tailF]; by_cases hp : p ∈ {p : (Fin 1 → ℝ) × ℝ | Real.log (((k : ℝ) + 2) / 2) < p.2}
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact sq_nonneg _
    · refine Filter.Eventually.of_forall fun p => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (2 * Real.exp p.2))] with k hk
      have hle : p.2 ≤ Real.log (((k : ℝ) + 2) / 2) := by
        have h1 : Real.exp p.2 ≤ ((k : ℝ) + 2) / 2 := by
          have : 2 * Real.exp p.2 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
          linarith
        rw [← Real.log_exp p.2]; exact Real.log_le_log (Real.exp_pos p.2) h1
      have hnot : p ∉ {p : (Fin 1 → ℝ) × ℝ | Real.log (((k : ℝ) + 2) / 2) < p.2} := not_lt.2 hle
      dsimp only [tailF]; rw [Set.indicator_of_notMem hnot]
  have hsmall : ∀ᶠ k in atTop, (1 / (2 * δ)) * (∫ p in Q0, tailF k p) < 1 / 128 := by
    have h1 := (htail_tend.const_mul (1 / (2 * δ)))
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 128))
  obtain ⟨k, hk⟩ := hsmall.exists
  refine ⟨k, ?_⟩
  let M : ℝ := (k : ℝ) + 2
  have hM2 : 2 ≤ M := by dsimp [M]; linarith
  let S : Set ((Fin 1 → ℝ) × ℝ) := Ω0 ×ˢ Ioo (Real.log (M / 2)) (Real.log (2 * M))
  have hS_meas : MeasurableSet S :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)).measurableSet.prod measurableSet_Ioo
  have hS_fin : volume S < ⊤ := by
    have hpre : S = eQ ⁻¹' (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (Real.log (M / 2)) (Real.log (2 * M))) := by
      ext ⟨x, y⟩; rfl
    rw [hpre, mp_eQ.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hS_vol : volume.real S = Real.pi * Real.log 4 := by
    have hpre : S = eQ ⁻¹' (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (Real.log (M / 2)) (Real.log (2 * M))) := by
      ext ⟨x, y⟩; rfl
    rw [Measure.real_def, hpre, mp_eQ.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
    have hsub : Real.log (2 * M) - Real.log (M / 2) = Real.log 4 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp; ring
    rw [hsub, ENNReal.toReal_ofReal hlog4.le]
  have hS_int : Integrable (S.indicator fun _ : (Fin 1 → ℝ) × ℝ => (δ / 2) * Cst ^ 2) (volume.restrict Q0) := by
    have hfin : volume.restrict Q0 S < ⊤ := by
      rw [Measure.restrict_apply hS_meas]
      exact (measure_mono inter_subset_left).trans_lt hS_fin
    exact (integrable_indicator_iff hS_meas).2 (integrableOn_const (C := (δ / 2) * Cst ^ 2) (hs := hfin.ne) (hC := enorm_ne_top))
  have htail_int : Integrable (fun p => (1 / (2 * δ)) * tailF k p) (volume.restrict Q0) := by
    have hm : MeasurableSet {p : (Fin 1 → ℝ) × ℝ | Real.log (((k : ℝ) + 2) / 2) < p.2} :=
      (isOpen_lt continuous_const continuous_snd).measurableSet
    refine (hU2.const_mul (1 / (2 * δ))).mono' ((hU2.aestronglyMeasurable.indicator hm).const_mul _) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only [tailF]; by_cases hp : p ∈ {p : (Fin 1 → ℝ) × ℝ | Real.log (((k : ℝ) + 2) / 2) < p.2}
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * δ)),
        abs_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem hp, mul_zero, norm_zero]; positivity
  have hdiv_int : Integrable (fun p => U p * divg (FM M) p) (volume.restrict Q0) := by
    have hFMC := (FM_test M hM2).1
    have hdivC : Continuous (divg (FM M)) := by
      have h1 : Continuous (fun p : (Fin 1 → ℝ) × ℝ =>
          fderiv ℝ (fun q : (Fin 1 → ℝ) × ℝ => (FM M q).1 0) p (Pi.single 0 1, 0)) :=
        (((contDiff_apply ℝ ℝ 0).comp (contDiff_fst.comp hFMC)).continuous_fderiv (by simp)).clm_apply continuous_const
      have h2 : Continuous (fun p : (Fin 1 → ℝ) × ℝ =>
          fderiv ℝ (fun q : (Fin 1 → ℝ) × ℝ => (FM M q).2) p (0, 1)) :=
        ((contDiff_snd.comp hFMC).continuous_fderiv (by simp)).clm_apply continuous_const
      have heq : divg (FM M) = fun p =>
          fderiv ℝ (fun q : (Fin 1 → ℝ) × ℝ => (FM M q).1 0) p (Pi.single 0 1, 0) +
            fderiv ℝ (fun q : (Fin 1 → ℝ) × ℝ => (FM M q).2) p (0, 1) :=
        funext fun p => by simp only [divg, Fin.sum_univ_one]
      rw [heq]; exact h1.add h2
    refine (htail_int.add hS_int).mono' (hUL.aestronglyMeasurable.mul hdivC.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hQ0_meas] with p hp
    have hdb := divg_FM_support_and_bound Cst hCst0 hCst M hM2 p hp
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h0 : divg (FM M) p = 0
    · rw [h0, abs_zero, mul_zero]
      have hnon1 : 0 ≤ (1 / (2 * δ)) * tailF k p :=
        mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) p)
      have hnon2 : 0 ≤ S.indicator (fun _ => (δ / 2) * Cst ^ 2) p :=
        Set.indicator_nonneg (fun _ _ => by positivity) p
      exact add_nonneg hnon1 hnon2
    · have hSmem : p ∈ S := ⟨hp.1, hdb.2 h0⟩
      have hpmem : p ∈ {p : (Fin 1 → ℝ) × ℝ | Real.log (((k : ℝ) + 2) / 2) < p.2} := (hdb.2 h0).1
      have htail_eq : tailF k p = (U p) ^ 2 := Set.indicator_of_mem hpmem _
      have hyoung : |U p| * |divg (FM M) p| ≤ (1 / (2 * δ)) * (U p) ^ 2 + (δ / 2) * Cst ^ 2 := by
        have h1 : |U p| * |divg (FM M) p| ≤ |U p| * Cst :=
          mul_le_mul_of_nonneg_left hdb.1 (abs_nonneg _)
        have hsq : 0 ≤ (|U p| - δ * Cst) ^ 2 := sq_nonneg _
        have h2 : |U p| * Cst ≤ (1 / (2 * δ)) * (U p) ^ 2 + (δ / 2) * Cst ^ 2 := by
          have : 2 * δ * (|U p| * Cst) ≤ (U p) ^ 2 + δ ^ 2 * Cst ^ 2 := by
            nlinarith [sq_abs (U p)]
          have hdiv := div_le_div_of_nonneg_right this (by positivity : 0 ≤ 2 * δ)
          have hL : 2 * δ * (|U p| * Cst) / (2 * δ) = |U p| * Cst := by field_simp [hδpos.ne']
          have hR : ((U p) ^ 2 + δ ^ 2 * Cst ^ 2) / (2 * δ) = (1 / (2 * δ)) * (U p) ^ 2 + (δ / 2) * Cst ^ 2 := by
            field_simp [hδpos.ne']
          linarith
        exact h1.trans h2
      rw [htail_eq, Set.indicator_of_mem hSmem]
      exact hyoung
  have hle : |∫ p in Q0, U p * divg (FM M) p| ≤
      (1 / (2 * δ)) * (∫ p in Q0, tailF k p) + (δ / 2) * Cst ^ 2 * (Real.pi * Real.log 4) := by
    calc |∫ p in Q0, U p * divg (FM M) p|
        ≤ ∫ p in Q0, |U p * divg (FM M) p| := abs_integral_le_integral_abs
      _ ≤ ∫ p in Q0, ((1 / (2 * δ)) * tailF k p + S.indicator (fun _ => (δ / 2) * Cst ^ 2) p) := by
          refine integral_mono_ae hdiv_int.abs (htail_int.add hS_int) ?_
          filter_upwards [ae_restrict_mem hQ0_meas] with p hp
          have hdb := divg_FM_support_and_bound Cst hCst0 hCst M hM2 p hp
          rw [abs_mul]
          by_cases h0 : divg (FM M) p = 0
          · rw [h0, abs_zero, mul_zero]
            exact add_nonneg (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) p))
              (Set.indicator_nonneg (fun _ _ => by positivity) p)
          · have hSmem : p ∈ S := ⟨hp.1, hdb.2 h0⟩
            have hpmem : p ∈ {p : (Fin 1 → ℝ) × ℝ | Real.log (((k : ℝ) + 2) / 2) < p.2} := (hdb.2 h0).1
            rw [show tailF k p = (U p) ^ 2 from Set.indicator_of_mem hpmem _, Set.indicator_of_mem hSmem]
            have h1 : |U p| * |divg (FM M) p| ≤ |U p| * Cst :=
              mul_le_mul_of_nonneg_left hdb.1 (abs_nonneg _)
            have hsq : 0 ≤ (|U p| - δ * Cst) ^ 2 := sq_nonneg _
            have h2 : |U p| * Cst ≤ (1 / (2 * δ)) * (U p) ^ 2 + (δ / 2) * Cst ^ 2 := by
              have : 2 * δ * (|U p| * Cst) ≤ (U p) ^ 2 + δ ^ 2 * Cst ^ 2 := by
                nlinarith [sq_abs (U p)]
              have hdiv := div_le_div_of_nonneg_right this (by positivity : 0 ≤ 2 * δ)
              have hL : 2 * δ * (|U p| * Cst) / (2 * δ) = |U p| * Cst := by field_simp [hδpos.ne']
              have hR : ((U p) ^ 2 + δ ^ 2 * Cst ^ 2) / (2 * δ) = (1 / (2 * δ)) * (U p) ^ 2 + (δ / 2) * Cst ^ 2 := by
                field_simp [hδpos.ne']
              linarith
            exact h1.trans h2
      _ = (1 / (2 * δ)) * (∫ p in Q0, tailF k p) +
            ∫ p in Q0, S.indicator (fun _ => (δ / 2) * Cst ^ 2) p := by
          rw [integral_add htail_int hS_int, integral_const_mul]
      _ ≤ (1 / (2 * δ)) * (∫ p in Q0, tailF k p) + (δ / 2) * Cst ^ 2 * (Real.pi * Real.log 4) := by
          have hS_le : (∫ p in Q0, S.indicator (fun _ => (δ / 2) * Cst ^ 2) p) ≤
              (δ / 2) * Cst ^ 2 * (Real.pi * Real.log 4) := by
            rw [integral_indicator hS_meas, Measure.restrict_restrict hS_meas, setIntegral_const,
              smul_eq_mul, mul_comm, ← hS_vol]
            exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left hS_fin.ne) (by positivity)
          linarith
  linarith

lemma bdry_FM_le (M : ℝ) (hM2 : 2 ≤ M) :
    -(∫ x in Ω0, u0 x * (FM M (x, 0)).2) ≤ -(1 / 32 : ℝ) := by
  have hMpos : 0 < M := by linarith
  let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * M * ψ (M * Real.sin t) * ρ t * Real.cos t * (1 + (1 / 2 : ℝ) * Real.cos t)
  have hg_cont : Continuous g := by
    unfold g
    have hψC : Continuous ψ := (bψ.contDiff (n := (⊤ : ℕ∞))).continuous
    have hρC : Continuous ρ := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (by fun_prop)).continuous
    exact (((((continuous_const.mul (hψC.comp (continuous_const.mul Real.continuous_sin))).mul hρC).mul
      Real.continuous_cos).mul (continuous_const.add (continuous_const.mul Real.continuous_cos))))
  have heq : -(∫ x in Ω0, u0 x * (FM M (x, 0)).2) = ∫ t in (0 : ℝ)..Real.pi, g t := by
    rw [← integral_neg]
    have hfun : (fun x : Fin 1 → ℝ => -(u0 x * (FM M (x, 0)).2)) =ᶠ[ae (volume.restrict Ω0)] fun x => g (x 0) := by
      filter_upwards [ae_restrict_mem ((isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)).measurableSet] with x hx
      have hcx : cutX (x 0) = 1 := Real.smoothTransition.one_of_one_le (by linarith [hx.2, Real.pi_lt_four])
      have hcy : cutY 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      simp only [FM, hM, Gv0, u0, g, Prod.smul_snd, smul_eq_mul, neg_zero, Real.exp_zero, mul_one, hcx, hcy]
      ring
    rw [integral_congr_ae hfun, integral_Ω0 g]
  rw [heq]
  have hg_nonpos : ∀ t ∈ Icc (0 : ℝ) Real.pi, g t ≤ 0 := by
    intro t ht
    by_cases h1 : t ≤ Real.pi / 3
    · have hρ0 : ρ t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [Real.pi_pos]))
      simp [g, hρ0]
    · push Not at h1
      by_cases h2 : t ≤ 5 * Real.pi / 6
      · have hsin : (1 / 2 : ℝ) ≤ Real.sin t := by
          have h3 : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 6) := by rw [Real.sin_pi_div_six]
          by_cases hmid : t ≤ Real.pi / 2
          · exact h3.trans (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], hmid⟩ (by linarith [Real.pi_pos]))
          · push Not at hmid
            rw [← Real.sin_pi_sub]
            exact h3.trans (Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith))
        have hψ0 : ψ (M * Real.sin t) = 0 := by
          refine bψ.zero_of_le_dist ?_
          rw [Real.dist_eq]
          change 1 / 4 ≤ |M * Real.sin t - 3 / 4|
          have : 1 ≤ M * Real.sin t := by nlinarith
          rw [abs_of_nonneg (by linarith)]; linarith
        simp [g, hψ0]
      · push Not at h2
        have hcos : Real.cos t ≤ 0 := by
          have h := Real.cos_nonneg_of_mem_Icc (x := Real.pi - t) ⟨by linarith [ht.2, Real.pi_pos], by linarith [Real.pi_pos]⟩
          rw [Real.cos_pi_sub] at h; linarith
        have hu : 0 ≤ 1 + (1 / 2 : ℝ) * Real.cos t := by linarith [Real.neg_one_le_cos t]
        have hpref : 0 ≤ (1 / 2 : ℝ) * M * ψ (M * Real.sin t) * ρ t :=
          mul_nonneg (mul_nonneg (by positivity) bψ.nonneg) (Real.smoothTransition.nonneg _)
        have h1 : (1 / 2 : ℝ) * M * ψ (M * Real.sin t) * ρ t * Real.cos t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpref hcos
        exact mul_nonpos_of_nonpos_of_nonneg h1 hu
  let a : ℝ := Real.pi - Real.arcsin (7 / (8 * M))
  let b : ℝ := Real.pi - Real.arcsin (5 / (8 * M))
  have h5_pos : 0 < 5 / (8 * M) := by positivity
  have h57 : 5 / (8 * M) < 7 / (8 * M) := by gcongr; norm_num
  have h7_lt : 7 / (8 * M) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have harc_lt : Real.arcsin (5 / (8 * M)) < Real.arcsin (7 / (8 * M)) :=
    Real.arcsin_lt_arcsin (by linarith) h57 (by linarith)
  have harc_hi : Real.arcsin (7 / (8 * M)) < Real.pi / 6 := by
    have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [← hhalf]; exact Real.arcsin_lt_arcsin (by linarith) h7_lt (by norm_num)
  have harc_lo : 0 < Real.arcsin (5 / (8 * M)) := by
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) h5_pos (by linarith)
  have ha_ge : 5 * Real.pi / 6 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb_lt : b < Real.pi := by dsimp [b]; linarith
  have hsplit1 : (∫ t in (0 : ℝ)..Real.pi, g t) =
      (∫ t in (0 : ℝ)..a, g t) + (∫ t in a..b, g t) + (∫ t in b..Real.pi, g t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _)
        (hg_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable _ _)
        (hg_cont.intervalIntegrable _ _)]
  have hpart1 : (∫ t in (0 : ℝ)..a, g t) ≤ 0 :=
    calc (∫ t in (0 : ℝ)..a, g t) ≤ ∫ _ in (0 : ℝ)..a, (0 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hg_cont.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun t ht => hg_nonpos t ⟨ht.1, by linarith [ht.2]⟩
      _ = 0 := by simp
  have hpart3 : (∫ t in b..Real.pi, g t) ≤ 0 :=
    calc (∫ t in b..Real.pi, g t) ≤ ∫ _ in b..Real.pi, (0 : ℝ) :=
          intervalIntegral.integral_mono_on hb_lt.le (hg_cont.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun t ht => hg_nonpos t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      _ = 0 := by simp
  have hpart2 : (∫ t in a..b, g t) ≤ -(M / 8) * (b - a) := by
    calc (∫ t in a..b, g t) ≤ ∫ _ in a..b, -(M / 8) := by
          refine intervalIntegral.integral_mono_on hab.le (hg_cont.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun t ht => ?_
          have hpt_lo : Real.arcsin (5 / (8 * M)) ≤ Real.pi - t := by dsimp [b] at ht; linarith [ht.2]
          have hpt_hi : Real.pi - t ≤ Real.arcsin (7 / (8 * M)) := by dsimp [a] at ht; linarith [ht.1]
          have hsin_lo : 5 / (8 * M) ≤ Real.sin t := by
            rw [← Real.sin_pi_sub, ← Real.sin_arcsin (by linarith : (-1 : ℝ) ≤ 5 / (8 * M)) (by linarith)]
            exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hpt_lo
          have hsin_hi : Real.sin t ≤ 7 / (8 * M) := by
            rw [← Real.sin_pi_sub, ← Real.sin_arcsin (by linarith : (-1 : ℝ) ≤ 7 / (8 * M)) (by linarith)]
            exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hpt_hi
          have hMsin_lo : 5 / 8 ≤ M * Real.sin t := by
            have := mul_le_mul_of_nonneg_left hsin_lo hMpos.le
            have heq : M * (5 / (8 * M)) = 5 / 8 := by field_simp [hMpos.ne']
            linarith
          have hMsin_hi : M * Real.sin t ≤ 7 / 8 := by
            have := mul_le_mul_of_nonneg_left hsin_hi hMpos.le
            have heq : M * (7 / (8 * M)) = 7 / 8 := by field_simp [hMpos.ne']
            linarith
          have hψ1 : ψ (M * Real.sin t) = 1 := ψ_eq_one hMsin_lo hMsin_hi
          have hρ1 : ρ t = 1 := Real.smoothTransition.one_of_one_le
            ((le_div_iff₀ (by linarith [Real.pi_pos] : 0 < Real.pi / 3)).2 (by linarith [ht.1]))
          have hcos_le : Real.cos t ≤ -(1 / 2 : ℝ) := by
            have h1 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 6) := by
              rw [Real.cos_pi_div_six]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
            have h2 : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi - t) :=
              Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
            rw [Real.cos_pi_sub] at h2; linarith
          have hu_ge : (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * Real.cos t := by linarith [Real.neg_one_le_cos t]
          simp only [g, hψ1, hρ1, mul_one]
          have hprod1 : Real.cos t * (1 + (1 / 2 : ℝ) * Real.cos t) ≤ -(1 / 4 : ℝ) := by nlinarith
          nlinarith
      _ = -(M / 8) * (b - a) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlen : 1 / (4 * M) ≤ b - a := by
    have h1 := Real.abs_sin_sub_sin_le (Real.arcsin (7 / (8 * M))) (Real.arcsin (5 / (8 * M)))
    rw [Real.sin_arcsin (by linarith) (by linarith), Real.sin_arcsin (by linarith) (by linarith),
      abs_of_pos (by linarith : 0 < 7 / (8 * M) - 5 / (8 * M)),
      abs_of_pos (by linarith : 0 < Real.arcsin (7 / (8 * M)) - Real.arcsin (5 / (8 * M)))] at h1
    have hba : b - a = Real.arcsin (7 / (8 * M)) - Real.arcsin (5 / (8 * M)) := by dsimp [a, b]; ring
    have hdiff : 7 / (8 * M) - 5 / (8 * M) = 1 / (4 * M) := by ring
    linarith
  have hprod : -(M / 8) * (b - a) ≤ -(1 / 32 : ℝ) := by
    have h1 : (M / 8) * (1 / (4 * M)) ≤ (M / 8) * (b - a) := mul_le_mul_of_nonneg_left hlen (by positivity)
    have h2 : (M / 8) * (1 / (4 * M)) = 1 / 32 := by field_simp [hMpos.ne']; ring
    linarith
  linarith

end OMA.P201614

open OMA.P201614 OMA.S_mo_201614 MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201614.main) := by
  intro h
  have hmean : meanVal Ω0 u0 ≠ 0 := by rw [meanVal_u0]; norm_num
  obtain ⟨C, U, GU, _, hU, hdot, _⟩ :=
    h 1 (by norm_num) Ω0 Ω0_domain u0 ⟨W0, GW0, W0_weak⟩ hmean v0 Gv0 v0_ext
  obtain ⟨k, hk⟩ := exists_small_divg_FM U hU.1
  let M : ℝ := (k : ℝ) + 2
  have hM2 : 2 ≤ M := by dsimp [M]; linarith
  have hibp := hU.2.2.2 (FM M) (FM_test M hM2)
  have hnonneg : 0 ≤ ∫ p in Ω0 ×ˢ Ioi (0 : ℝ), dotProd (FM M p) (GU p) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hdot] with p hp
    have heq : dotProd (FM M p) (GU p) = hM M p * dotProd (Gv0 p) (GU p) := by
      simp only [dotProd, Fin.sum_univ_one, FM, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact mul_nonneg (hM_nonneg (by linarith) p) hp
  have hbd := bdry_FM_le M hM2
  have habs : -(∫ p in Ω0 ×ˢ Ioi (0 : ℝ), U p * divg (FM M) p) < 1 / 64 := by
    have := (abs_lt.1 hk).1
    change -(1 / 64 : ℝ) < ∫ p in Ω0 ×ˢ Ioi (0 : ℝ), U p * divg (FM M) p at this
    linarith
  linarith
