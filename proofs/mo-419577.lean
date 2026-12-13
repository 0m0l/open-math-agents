import OMAStatements.S_mo_419577

open OMA.S_mo_419577

namespace OMA.P_mo_419577
open MeasureTheory

noncomputable def w : ℝ → ℝ := fun x => Real.exp (-|x⁻¹|)
noncomputable def W : ℝ → ℝ := fun x => Real.exp |x⁻¹|
noncomputable def T (f : ℝ → ℝ) : ℝ → ℝ := fun x => f x * w x
noncomputable def X : Set (ℝ → ℝ) := {f | AEStronglyMeasurable f μ01 ∧ MemLp (T f) ⊤ μ01}
noncomputable def N (f : ℝ → ℝ) : ℝ := (eLpNorm (T f) ⊤ μ01).toReal

lemma w_meas : Measurable w := by
  show Measurable (fun x : ℝ => Real.exp (-|x⁻¹|))
  exact Real.measurable_exp.comp (continuous_abs.measurable.comp measurable_inv).neg

lemma W_meas : Measurable W := by
  show Measurable (fun x : ℝ => Real.exp |x⁻¹|)
  exact Real.measurable_exp.comp (continuous_abs.measurable.comp measurable_inv)

lemma w_pos (x : ℝ) : 0 < w x := Real.exp_pos _

lemma w_le (x : ℝ) : w x ≤ 1 := by
  show Real.exp (-|x⁻¹|) ≤ 1
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))

lemma W_mul_w (x : ℝ) : W x * w x = 1 := by
  show Real.exp |x⁻¹| * Real.exp (-|x⁻¹|) = 1
  rw [← Real.exp_add]; simp

lemma T_add (f g : ℝ → ℝ) : T (f + g) = T f + T g := by
  funext x; simp [T, add_mul]

lemma T_sub (f g : ℝ → ℝ) : T (f - g) = T f - T g := by
  funext x; simp [T, sub_mul]

lemma T_smul (c : ℝ) (f : ℝ → ℝ) : T (c • f) = c • T f := by
  funext x; simp [T, mul_assoc]

lemma T_aesm {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ01) : AEStronglyMeasurable (T f) μ01 := by
  show AEStronglyMeasurable (fun x => f x * w x) μ01
  exact hf.mul w_meas.aestronglyMeasurable

lemma T_ae_zero {f : ℝ → ℝ} : T f =ᵐ[μ01] 0 ↔ f =ᵐ[μ01] 0 := by
  constructor
  · intro h
    filter_upwards [h] with x hx
    have h0 : f x * w x = 0 := hx
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact h1
    · exact absurd h1 (w_pos x).ne'
  · intro h
    filter_upwards [h] with x hx
    have h0 : f x = 0 := hx
    show f x * w x = 0
    rw [h0, zero_mul]

lemma N_sub {f g : ℝ → ℝ} (hf : MemLp (T f) ⊤ μ01) (hg : MemLp (T g) ⊤ μ01) :
    N (f - g) = ‖hf.toLp (T f) - hg.toLp (T g)‖ := by
  rw [← MemLp.toLp_sub, Lp.norm_toLp]; unfold N; rw [T_sub]

lemma toLp_eq (L : Lp ℝ ⊤ μ01) (F : ℝ → ℝ) (h : MemLp F ⊤ μ01) (e : F = L) : h.toLp F = L := by
  subst e; exact Lp.toLp_coeFn L h

lemma isQ : IsQBFS X N := by
  refine ⟨fun f hf => hf.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨aestronglyMeasurable_zero, ?_⟩
    have h0 : T 0 = 0 := by funext x; simp [T]
    rw [h0]; exact MemLp.zero
  · intro f hf g hg
    exact ⟨hf.1.add hg.1, by rw [T_add]; exact hf.2.add hg.2⟩
  · intro c f hf
    exact ⟨hf.1.const_smul c, by rw [T_smul]; exact hf.2.const_smul c⟩
  · intro f _; exact ENNReal.toReal_nonneg
  · intro f hf
    unfold N
    rw [ENNReal.toReal_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact T_ae_zero.1 ((eLpNorm_eq_zero_iff hf.2.aestronglyMeasurable ENNReal.top_ne_zero).1 h)
      · exact absurd h hf.2.eLpNorm_ne_top
    · intro h
      exact Or.inl ((eLpNorm_eq_zero_iff hf.2.aestronglyMeasurable ENNReal.top_ne_zero).2
        (T_ae_zero.2 h))
  · intro c f hf
    unfold N
    rw [T_smul, eLpNorm_const_smul, ENNReal.toReal_mul]
    simp
  · refine ⟨1, le_refl 1, ?_⟩
    intro f hf g hg
    unfold N
    rw [T_add, one_mul, ← ENNReal.toReal_add hf.2.eLpNorm_ne_top hg.2.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.2.eLpNorm_ne_top, hg.2.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hf.2.aestronglyMeasurable hg.2.aestronglyMeasurable le_top)
  · intro f hf g hg h
    have h' : ∀ᵐ x ∂μ01, ‖T g x‖ ≤ ‖T f x‖ := by
      filter_upwards [h] with x hx
      simp only [T, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    exact ⟨⟨hg, hf.2.of_le (T_aesm hg) h'⟩,
      ENNReal.toReal_mono hf.2.eLpNorm_ne_top (eLpNorm_mono_ae h')⟩
  · intro u hu hc
    have hv : CauchySeq (fun n => (hu n).2.toLp (T (u n))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := hc ε hε
      refine ⟨M, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← N_sub (hu m).2 (hu n).2]
      exact hM m hm n hn
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hv
    have hTg : T (fun x => L x * W x) = L := by
      funext x
      show L x * W x * w x = L x
      rw [mul_assoc, W_mul_w, mul_one]
    have hg2 : MemLp (T (fun x => L x * W x)) ⊤ μ01 := by rw [hTg]; exact Lp.memLp L
    refine ⟨fun x => L x * W x,
      ⟨(Lp.aestronglyMeasurable L).mul W_meas.aestronglyMeasurable, hg2⟩, ?_⟩
    have hL' := tendsto_iff_norm_sub_tendsto_zero.1 hL
    refine hL'.congr (fun n => ?_)
    rw [N_sub (hu n).2 hg2, toLp_eq L _ hg2 hTg]
  · refine ⟨aestronglyMeasurable_const, ?_⟩
    have h1 : T (fun _ => (1 : ℝ)) = w := by funext x; simp [T]
    rw [h1]
    refine memLp_top_of_bound w_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (w_pos x)]; exact w_le x

lemma W_mem : W ∈ X := by
  refine ⟨W_meas.aestronglyMeasurable, ?_⟩
  have h1 : T W = fun _ => (1 : ℝ) := by funext x; exact W_mul_w x
  rw [h1]; exact memLp_const 1

lemma W_not (p : ℝ) (hp : 0 < p) : ¬ MemLp W (ENNReal.ofReal p) μ01 := by
  intro h
  have h1 := h.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h1
  have h2 : Integrable (fun x : ℝ => x⁻¹) μ01 := by
    refine Integrable.mono' (h1.const_mul p⁻¹) measurable_inv.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    show ‖x⁻¹‖ ≤ p⁻¹ * ‖W x‖ ^ p
    have e : ‖W x‖ ^ p = Real.exp (|x⁻¹| * p) := by
      rw [Real.norm_eq_abs, Real.exp_mul, abs_of_pos (show 0 < W x from Real.exp_pos _)]
      rfl
    rw [e, Real.norm_eq_abs]
    have h3 := Real.add_one_le_exp (|x⁻¹| * p)
    rw [inv_mul_eq_div, le_div_iff₀ hp]
    linarith
  have h3 : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc (0 : ℝ) 1) volume :=
    (show IntegrableOn (fun x : ℝ => x⁻¹) (Set.Icc (0 : ℝ) 1) volume from h2).mono_set
      Set.Ioc_subset_Icc_self
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    intervalIntegrable_inv_iff] at h3
  rcases h3 with h3 | h3
  · exact zero_ne_one h3
  · exact h3 Set.left_mem_uIcc

end OMA.P_mo_419577

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419577.main) := by
  intro h
  obtain ⟨p, hp, H⟩ := h OMA.P_mo_419577.X OMA.P_mo_419577.N OMA.P_mo_419577.isQ
  exact OMA.P_mo_419577.W_not p hp (H _ OMA.P_mo_419577.W_mem)
