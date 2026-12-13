import OMAStatements.S_mo_477970

/-!
# Disproof of mo-477970 ((L^Φ)* ≠ L^Ψ for Φ(t) = e^{|t|} - 1 on [0,1])

Let `LΦ` be the Orlicz space `{f : ℝ →ₘ[μ] ℝ | (lux f).Nonempty}` on `μ = volume.restrict [0, 1]`.
For `f ∈ LΦ`, define the tail-finiteness gauge
`q(f) = sInf {k > 0 | ∫⁻ x, ENNReal.ofReal (Φ (f x / k)) ∂μ < ⊤}`.
1. `q` is sublinear on `LΦ`, `q(f) ≤ lnorm f`, and `q` vanishes on all `μ`-a.e. bounded functions.
2. For the step function `f₀` equal to `n / 10` on `Iₙ = (2^{-(n+1)}, 2^{-n}]`, `1 ∈ lux f₀`
   (by geometric summation with ratio `(10 / 9) / 2 = 5 / 9`), while for `0 < k ≤ 1 / 10`
   every term `n ≥ 1` contributes at least `1 / 4` to `∫⁻ Φ(f₀ / k) dμ`, so `q(f₀) ≥ 1 / 10 > 0`.
3. By Hahn–Banach (`exists_extension_of_le_sublinear`) on `LΦ` followed by `LinearMap.exists_extend`,
   there is `φ : (ℝ →ₘ[μ] ℝ) →ₗ[ℝ] ℝ` satisfying `|φ f| ≤ lnorm f` on `LΦ`, `φ f₀ = q(f₀) > 0`,
   and `φ h = 0` for all bounded `h`.
4. If `φ` were integration against `g` with `∫⁻ Ψ(g) dμ < ⊤`, Young's inequality
   `x * y ≤ (e^x - 1) + y * log⁺ y` would imply `f₀ * g` is `μ`-integrable, and dominated
   convergence on `min (f₀ x) (N / 10)` would force `φ f₀ = 0`, contradicting `φ f₀ > 0`.
-/

namespace OMA.P_mo_477970

open MeasureTheory Set Filter OMA.S_mo_477970
open scoped Topology ENNReal

private lemma phi_nonneg (t : ℝ) : 0 ≤ Φ t := by
  unfold Φ
  have : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
  linarith

private lemma phi_convex_add {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (u v : ℝ) :
    Φ ((u + v) / (k₁ + k₂)) ≤
      (k₁ / (k₁ + k₂)) * Φ (u / k₁) + (k₂ / (k₁ + k₂)) * Φ (v / k₂) := by
  let α : ℝ := k₁ / (k₁ + k₂)
  let β : ℝ := k₂ / (k₁ + k₂)
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hαβ : α + β = 1 := by dsimp [α, β]; field_simp
  have habs : |(u + v) / (k₁ + k₂)| ≤ α * |u / k₁| + β * |v / k₂| := by
    rw [abs_div, abs_div, abs_div, abs_of_pos (by positivity : 0 < k₁ + k₂),
      abs_of_pos hk₁, abs_of_pos hk₂]
    calc
      |u + v| / (k₁ + k₂) ≤ (|u| + |v|) / (k₁ + k₂) :=
        div_le_div_of_nonneg_right (abs_add_le u v) (by positivity)
      _ = α * (|u| / k₁) + β * (|v| / k₂) := by dsimp [α, β]; field_simp
  have hexp1 : Real.exp |(u + v) / (k₁ + k₂)| ≤ Real.exp (α * |u / k₁| + β * |v / k₂|) :=
    Real.exp_le_exp.mpr habs
  have hexp2 : Real.exp (α * |u / k₁| + β * |v / k₂|) ≤
      α * Real.exp |u / k₁| + β * Real.exp |v / k₂| := by
    simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) hα hβ hαβ
  unfold Φ
  calc
    Real.exp |(u + v) / (k₁ + k₂)| - 1
      ≤ α * Real.exp |u / k₁| + β * Real.exp |v / k₂| - (α + β) := by
        rw [hαβ]; exact sub_le_sub (hexp1.trans hexp2) le_rfl
    _ = α * (Real.exp |u / k₁| - 1) + β * (Real.exp |v / k₂| - 1) := by ring

private lemma aemeasurable_phi (f : ℝ →ₘ[μ] ℝ) (k : ℝ) :
    AEMeasurable (fun x => ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k))) μ := by
  have hcont : Continuous (fun y : ℝ => ENNReal.ofReal (Φ (y / k))) :=
    ENNReal.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_abs.comp (continuous_id.div_const k))).sub
        continuous_const)
  exact hcont.measurable.comp_aemeasurable f.aemeasurable

private lemma phi_ofReal_add_le {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (f g : ℝ →ₘ[μ] ℝ) :
    (∫⁻ x, ENNReal.ofReal (Φ (((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (k₁ + k₂))) ∂μ) ≤
      ENNReal.ofReal (k₁ / (k₁ + k₂)) * (∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) ∂μ) +
      ENNReal.ofReal (k₂ / (k₁ + k₂)) * (∫⁻ x, ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) ∂μ) := by
  have hadd : ((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) =ᵐ[μ] fun x => (f : ℝ → ℝ) x + (g : ℝ → ℝ) x :=
    AEEqFun.coeFn_add f g
  have hα : 0 ≤ k₁ / (k₁ + k₂) := by positivity
  have hβ : 0 ≤ k₂ / (k₁ + k₂) := by positivity
  have hle_ae :
      (fun x => ENNReal.ofReal (Φ (((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (k₁ + k₂)))) ≤ᵐ[μ]
      (fun x => ENNReal.ofReal (k₁ / (k₁ + k₂)) * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) +
        ENNReal.ofReal (k₂ / (k₁ + k₂)) * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂))) := by
    filter_upwards [hadd] with x hx
    rw [hx]
    have hcv := phi_convex_add hk₁ hk₂ ((f : ℝ → ℝ) x) ((g : ℝ → ℝ) x)
    calc
      ENNReal.ofReal (Φ (((f : ℝ → ℝ) x + (g : ℝ → ℝ) x) / (k₁ + k₂)))
        ≤ ENNReal.ofReal ((k₁ / (k₁ + k₂)) * Φ ((f : ℝ → ℝ) x / k₁) +
            (k₂ / (k₁ + k₂)) * Φ ((g : ℝ → ℝ) x / k₂)) := ENNReal.ofReal_le_ofReal hcv
      _ = ENNReal.ofReal (k₁ / (k₁ + k₂)) * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) +
          ENNReal.ofReal (k₂ / (k₁ + k₂)) * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) := by
        rw [ENNReal.ofReal_add (mul_nonneg hα (phi_nonneg _)) (mul_nonneg hβ (phi_nonneg _)),
          ENNReal.ofReal_mul hα, ENNReal.ofReal_mul hβ]
  calc
    (∫⁻ x, ENNReal.ofReal (Φ (((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (k₁ + k₂))) ∂μ)
      ≤ ∫⁻ x, ENNReal.ofReal (k₁ / (k₁ + k₂)) * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) +
          ENNReal.ofReal (k₂ / (k₁ + k₂)) * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) ∂μ :=
        lintegral_mono_ae hle_ae
    _ = ENNReal.ofReal (k₁ / (k₁ + k₂)) * (∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) ∂μ) +
        ENNReal.ofReal (k₂ / (k₁ + k₂)) * (∫⁻ x, ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) ∂μ) := by
      rw [lintegral_add_left' ((aemeasurable_phi f k₁).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma phi_ofReal_smul (c : ℝ) (hc : c ≠ 0) (k : ℝ) (f : ℝ →ₘ[μ] ℝ) :
    (∫⁻ x, ENNReal.ofReal (Φ (((c • f : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (|c| * k))) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) ∂μ := by
  have hsmul : ((c • f : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) =ᵐ[μ] fun x => c * (f : ℝ → ℝ) x :=
    AEEqFun.coeFn_smul c f
  refine lintegral_congr_ae ?_
  filter_upwards [hsmul] with x hx
  rw [hx]
  have habs : |c * (f : ℝ → ℝ) x / (|c| * k)| = |(f : ℝ → ℝ) x / k| := by
    rw [show c * (f : ℝ → ℝ) x / (|c| * k) = (c / |c|) * ((f : ℝ → ℝ) x / k) by ring,
      abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.mpr hc), one_mul]
  unfold Φ
  rw [habs]

private def LPhi : Submodule ℝ (ℝ →ₘ[μ] ℝ) where
  carrier := {f : ℝ →ₘ[μ] ℝ | (lux f).Nonempty}
  zero_mem' := by
    refine ⟨1, zero_lt_one, ?_⟩
    have h0 : ((0 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) =ᵐ[μ] fun _ => 0 := AEEqFun.coeFn_zero
    calc
      (∫⁻ x, ENNReal.ofReal (Φ (((0 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / 1)) ∂μ)
        = ∫⁻ _, (0 : ℝ≥0∞) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [h0] with x hx
          simp [hx, Φ]
      _ = 0 := lintegral_zero
      _ ≤ 1 := zero_le_one
  add_mem' := by
    intro f g ⟨k₁, hk₁_pos, hk₁⟩ ⟨k₂, hk₂_pos, hk₂⟩
    refine ⟨k₁ + k₂, add_pos hk₁_pos hk₂_pos, ?_⟩
    have hα : 0 ≤ k₁ / (k₁ + k₂) := by positivity
    have hβ : 0 ≤ k₂ / (k₁ + k₂) := by positivity
    calc
      (∫⁻ x, ENNReal.ofReal (Φ (((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (k₁ + k₂))) ∂μ)
        ≤ ENNReal.ofReal (k₁ / (k₁ + k₂)) * (∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) ∂μ) +
          ENNReal.ofReal (k₂ / (k₁ + k₂)) * (∫⁻ x, ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) ∂μ) :=
          phi_ofReal_add_le hk₁_pos hk₂_pos f g
      _ ≤ ENNReal.ofReal (k₁ / (k₁ + k₂)) * 1 + ENNReal.ofReal (k₂ / (k₁ + k₂)) * 1 := by gcongr
      _ = ENNReal.ofReal (k₁ / (k₁ + k₂) + k₂ / (k₁ + k₂)) := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add hα hβ]
      _ = 1 := by
        rw [show k₁ / (k₁ + k₂) + k₂ / (k₁ + k₂) = 1 by field_simp, ENNReal.ofReal_one]
  smul_mem' := by
    intro c f ⟨k, hk_pos, hk⟩
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul]
      refine ⟨1, zero_lt_one, ?_⟩
      have h0 : ((0 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) =ᵐ[μ] fun _ => 0 := AEEqFun.coeFn_zero
      calc
        (∫⁻ x, ENNReal.ofReal (Φ (((0 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / 1)) ∂μ)
          = ∫⁻ _, (0 : ℝ≥0∞) ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards [h0] with x hx
            simp [hx, Φ]
        _ = 0 := lintegral_zero
        _ ≤ 1 := zero_le_one
    · refine ⟨|c| * k, mul_pos (abs_pos.mpr hc) hk_pos, ?_⟩
      rw [phi_ofReal_smul c hc k f]
      exact hk

private def tailSet (f : ℝ →ₘ[μ] ℝ) : Set ℝ :=
  {k : ℝ | 0 < k ∧ ∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) ∂μ < ⊤}

private noncomputable def qGauge (f : LPhi) : ℝ := sInf (tailSet f.1)

private lemma tailSet_nonempty (f : LPhi) : (tailSet f.1).Nonempty := by
  obtain ⟨k, hk_pos, hk_le⟩ := f.2
  exact ⟨k, hk_pos, hk_le.trans_lt ENNReal.one_lt_top⟩

private lemma tailSet_bddBelow (f : ℝ →ₘ[μ] ℝ) : BddBelow (tailSet f) :=
  ⟨0, fun _ hk => hk.1.le⟩

private lemma qGauge_nonneg (f : LPhi) : 0 ≤ qGauge f :=
  le_csInf (tailSet_nonempty f) fun _ hk => hk.1.le

private lemma qGauge_le_lnorm (f : LPhi) : qGauge f ≤ lnorm f.1 := by
  refine le_csInf f.2 fun k hk => ?_
  exact csInf_le (tailSet_bddBelow f.1) ⟨hk.1, hk.2.trans_lt ENNReal.one_lt_top⟩

private lemma qGauge_add (f g : LPhi) : qGauge (f + g) ≤ qGauge f + qGauge g := by
  have hstep : ∀ k₁ ∈ tailSet f.1, ∀ k₂ ∈ tailSet g.1, qGauge (f + g) ≤ k₁ + k₂ := by
    intro k₁ hk₁ k₂ hk₂
    refine csInf_le (tailSet_bddBelow (f + g).1) ⟨add_pos hk₁.1 hk₂.1, ?_⟩
    calc
      (∫⁻ x, ENNReal.ofReal (Φ ((((f + g : LPhi) : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (k₁ + k₂))) ∂μ)
        ≤ ENNReal.ofReal (k₁ / (k₁ + k₂)) * (∫⁻ x, ENNReal.ofReal (Φ ((f.1 : ℝ → ℝ) x / k₁)) ∂μ) +
          ENNReal.ofReal (k₂ / (k₁ + k₂)) * (∫⁻ x, ENNReal.ofReal (Φ ((g.1 : ℝ → ℝ) x / k₂)) ∂μ) :=
          phi_ofReal_add_le hk₁.1 hk₂.1 f.1 g.1
      _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk₁.2,
           ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk₂.2⟩
  have h1 : ∀ k₁ ∈ tailSet f.1, qGauge (f + g) - k₁ ≤ qGauge g := by
    intro k₁ hk₁
    refine le_csInf (tailSet_nonempty g) fun k₂ hk₂ => ?_
    linarith [hstep k₁ hk₁ k₂ hk₂]
  have h2 : qGauge (f + g) - qGauge g ≤ qGauge f := by
    refine le_csInf (tailSet_nonempty f) fun k₁ hk₁ => ?_
    linarith [h1 k₁ hk₁]
  linarith

private lemma qGauge_smul_pos {c : ℝ} (hc : 0 < c) (f : LPhi) :
    qGauge (c • f) = c * qGauge f := by
  have hset : tailSet (c • f).1 = (fun k => c * k) '' tailSet f.1 := by
    ext k
    simp only [tailSet, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro ⟨hk_pos, hlt⟩
      refine ⟨k / c, ⟨div_pos hk_pos hc, ?_⟩, mul_div_cancel₀ k hc.ne'⟩
      have hEq := phi_ofReal_smul c hc.ne' (k / c) f.1
      rw [abs_of_pos hc, mul_div_cancel₀ k hc.ne'] at hEq
      change (∫⁻ x, ENNReal.ofReal (Φ (((c • f.1 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂μ) < ⊤ at hlt
      rwa [← hEq]
    · rintro ⟨k', ⟨hk'_pos, hlt'⟩, rfl⟩
      refine ⟨mul_pos hc hk'_pos, ?_⟩
      change (∫⁻ x, ENNReal.ofReal (Φ (((c • f.1 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (c * k'))) ∂μ) < ⊤
      have hEq := phi_ofReal_smul c hc.ne' k' f.1
      rw [abs_of_pos hc] at hEq
      rwa [hEq]
  apply le_antisymm
  · have hbound : ∀ k' ∈ tailSet f.1, qGauge (c • f) / c ≤ k' := by
      intro k' hk'
      rw [div_le_iff₀ hc, mul_comm]
      exact csInf_le (tailSet_bddBelow (c • f).1) (hset ▸ ⟨k', hk', rfl⟩)
    have : qGauge (c • f) / c ≤ qGauge f := le_csInf (tailSet_nonempty f) hbound
    exact ((div_le_iff₀ hc).mp this).trans_eq (mul_comm _ _)
  · refine le_csInf (tailSet_nonempty (c • f)) fun k hk => ?_
    rw [hset] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    exact mul_le_mul_of_nonneg_left (csInf_le (tailSet_bddBelow f.1) hk') hc.le

private lemma qGauge_neg (f : LPhi) : qGauge (-f) = qGauge f := by
  have hset : tailSet (-f).1 = tailSet f.1 := by
    ext k
    simp only [tailSet, Set.mem_ofPred_eq]
    have hneg : ((-f.1 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) =ᵐ[μ] fun x => -(f.1 : ℝ → ℝ) x := by
      filter_upwards [AEEqFun.coeFn_smul (-1 : ℝ) f.1] with x hx
      simpa using hx
    have hEq : (∫⁻ x, ENNReal.ofReal (Φ (((-f.1 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (Φ ((f.1 : ℝ → ℝ) x / k)) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hneg] with x hx
      rw [hx]
      unfold Φ
      rw [neg_div, abs_neg]
    change (0 < k ∧ (∫⁻ x, ENNReal.ofReal (Φ (((-f.1 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂μ) < ⊤) ↔
      (0 < k ∧ (∫⁻ x, ENNReal.ofReal (Φ ((f.1 : ℝ → ℝ) x / k)) ∂μ) < ⊤)
    rw [hEq]
  unfold qGauge
  rw [hset]

private lemma qGauge_zero_of_bdd (f : ℝ →ₘ[μ] ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂μ, |(f : ℝ → ℝ) x| ≤ M) :
    ∃ hfL : f ∈ LPhi, qGauge ⟨f, hfL⟩ = 0 := by
  have hmem : ∀ k : ℝ, 0 < k →
      ∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) ∂μ ≤ ENNReal.ofReal (Real.exp (M / k) - 1) := by
    intro k hk
    have hle_ae :
        (fun x => ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k))) ≤ᵐ[μ]
          fun _ => ENNReal.ofReal (Real.exp (M / k) - 1) := by
      filter_upwards [hf] with x hx
      refine ENNReal.ofReal_le_ofReal ?_
      unfold Φ
      have hdiv : |(f : ℝ → ℝ) x / k| ≤ M / k := by
        rw [abs_div, abs_of_pos hk]
        exact div_le_div_of_nonneg_right hx hk.le
      linarith [Real.exp_le_exp.mpr hdiv]
    calc
      (∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) ∂μ)
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (M / k) - 1) ∂μ := lintegral_mono_ae hle_ae
      _ = ENNReal.ofReal (Real.exp (M / k) - 1) * μ univ := lintegral_const _
      _ = ENNReal.ofReal (Real.exp (M / k) - 1) := by
        have hmu : μ univ = 1 := by simp [μ, Real.volume_Icc]
        rw [hmu, mul_one]
  have hfL : f ∈ LPhi := by
    let k : ℝ := max 1 (M * 2)
    have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hMk : M / k ≤ 1 / 2 := by
      rw [div_le_iff₀ hk_pos]
      have : M * 2 ≤ k := le_max_right _ _
      linarith
    have hexp : Real.exp (M / k) - 1 ≤ 1 := by
      have hexp1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
        simpa using h2
      linarith [Real.exp_le_exp.mpr hMk]
    refine ⟨k, hk_pos, (hmem k hk_pos).trans (ENNReal.ofReal_le_ofReal hexp |>.trans_eq ENNReal.ofReal_one)⟩
  refine ⟨hfL, le_antisymm ?_ (qGauge_nonneg ⟨f, hfL⟩)⟩
  by_contra hpos
  rw [not_le] at hpos
  have hk_pos : 0 < qGauge ⟨f, hfL⟩ / 2 := by linarith
  have hk_lt : qGauge ⟨f, hfL⟩ / 2 ∈ tailSet f :=
    ⟨hk_pos, (hmem _ hk_pos).trans_lt ENNReal.ofReal_lt_top⟩
  have hle := csInf_le (tailSet_bddBelow f) hk_lt
  change qGauge ⟨f, hfL⟩ ≤ qGauge ⟨f, hfL⟩ / 2 at hle
  linarith

private lemma qGauge_zero : qGauge (0 : LPhi) = 0 := by
  have h0 : ((0 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) =ᵐ[μ] fun _ => 0 := AEEqFun.coeFn_zero
  obtain ⟨hfL, hq⟩ := qGauge_zero_of_bdd (0 : ℝ →ₘ[μ] ℝ) le_rfl (by
    filter_upwards [h0] with x hx
    simp [hx])
  exact hq

private noncomputable def dyadicInt (n : ℕ) : Set ℝ :=
  Set.Ioc (1 / (2 : ℝ) ^ (n + 1)) (1 / (2 : ℝ) ^ n)

private lemma dyadicInt_disjoint : Pairwise (fun m n => Disjoint (dyadicInt m) (dyadicInt n)) := by
  intro m n hmn
  wlog hlt : m < n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  rw [Set.disjoint_iff]
  rintro x ⟨hxm, hxn⟩
  have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
  have hdiv : 1 / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ (m + 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
  linarith [hxm.1, hxn.2]

private lemma dyadicInt_iUnion : (⋃ n : ℕ, dyadicInt n) = Set.Ioc (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion, dyadicInt, Set.mem_Ioc]
  constructor
  · rintro ⟨n, hn1, hn2⟩
    have hpow1 : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1) := by positivity
    have hpow2 : 1 / (2 : ℝ) ^ n ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    exact ⟨hpow1.trans hn1, hn2.trans hpow2⟩
  · rintro ⟨hx0, hx1⟩
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / x) (by norm_num : (1 : ℝ) < 2)
    let P : ℕ → Prop := fun k => 1 / x < (2 : ℝ) ^ k
    have hex : ∃ k, P k := ⟨m, hm⟩
    classical
    let k := Nat.find hex
    have hk_spec : 1 / x < (2 : ℝ) ^ k := Nat.find_spec hex
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0, pow_zero] at hk_spec
      have : 1 ≤ 1 / x := (one_le_div hx0).mpr hx1
      linarith
    cases hk : k with
    | zero => exact (hk_ne hk).elim
    | succ n =>
      have hn_min : ¬ P n := Nat.find_min hex (show n < k from by rw [hk]; exact Nat.lt_succ_self n)
      rw [not_lt] at hn_min
      rw [hk] at hk_spec
      refine ⟨n, ?_, ?_⟩
      · have hmul : 1 < (2 : ℝ) ^ (n + 1) * x := (div_lt_iff₀ hx0).mp hk_spec
        refine (div_lt_iff₀ (by positivity)).mpr ?_
        linarith
      · have hmul : (2 : ℝ) ^ n * x ≤ 1 := (le_div_iff₀ hx0).mp hn_min
        refine (le_div_iff₀ (by positivity)).mpr ?_
        linarith

private noncomputable def f0Enn (x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (dyadicInt n).indicator (fun _ => ENNReal.ofReal ((n : ℝ) / 10)) x

private noncomputable def f0Fun (x : ℝ) : ℝ := (f0Enn x).toReal

private lemma f0Fun_measurable : Measurable f0Fun := by
  refine Measurable.ennreal_toReal (Measurable.tsum fun n => ?_)
  exact measurable_const.indicator measurableSet_Ioc

private lemma f0Fun_eq_on {n : ℕ} {x : ℝ} (hx : x ∈ dyadicInt n) :
    f0Fun x = (n : ℝ) / 10 := by
  have hsingle : f0Enn x = ENNReal.ofReal ((n : ℝ) / 10) := by
    unfold f0Enn
    rw [tsum_eq_single n]
    · simp [hx]
    · intro m hm
      have hdisj := dyadicInt_disjoint hm
      have hnot : x ∉ dyadicInt m := fun hxm => Set.disjoint_left.mp hdisj hxm hx
      simp [hnot]
  unfold f0Fun
  rw [hsingle, ENNReal.toReal_ofReal (by positivity)]

private lemma f0Fun_nonneg (x : ℝ) : 0 ≤ f0Fun x := ENNReal.toReal_nonneg

private lemma f0_lux_one :
    (1 : ℝ) ∈ lux (AEEqFun.mk f0Fun f0Fun_measurable.aestronglyMeasurable) := by
  let f0 : ℝ →ₘ[μ] ℝ := AEEqFun.mk f0Fun f0Fun_measurable.aestronglyMeasurable
  have hae : (f0 : ℝ → ℝ) =ᵐ[μ] f0Fun := AEEqFun.coeFn_mk f0Fun _
  have hcongr :
      (∫⁻ x, ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / 1)) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (Φ (f0Fun x / 1)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hsum :
      (∫⁻ x, ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / 1)) ∂μ) =
        ∑' n : ℕ, ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) *
          ENNReal.ofReal (Real.exp ((n : ℝ) / 10) - 1) := by
    rw [hcongr, μ, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← dyadicInt_iUnion]
    rw [lintegral_iUnion (s := dyadicInt) (fun _ => measurableSet_Ioc) dyadicInt_disjoint]
    congr 1
    ext n
    have hcongr_n :
        (∫⁻ x in dyadicInt n, ENNReal.ofReal (Φ (f0Fun x / 1))) =
          ∫⁻ _ in dyadicInt n, ENNReal.ofReal (Real.exp ((n : ℝ) / 10) - 1) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [f0Fun_eq_on hx]
      unfold Φ
      rw [abs_of_nonneg (by positivity)]
      ring_nf
    rw [hcongr_n, setLIntegral_const]
    have hvol : volume (dyadicInt n) = ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) := by
      rw [dyadicInt, Real.volume_Ioc]
      congr 1
      ring
    rw [hvol, mul_comm]
  refine ⟨zero_lt_one, ?_⟩
  rw [hsum]
  have hexp_bound : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    have h1 : (9 / 10 : ℝ) ≤ (Real.exp (1 / 10 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 10) h1
    simpa using hinv
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) * ENNReal.ofReal (Real.exp ((n : ℝ) / 10) - 1) ≤
        ENNReal.ofReal ((1 / 2) * (5 / 9 : ℝ) ^ n - (1 / 2) * (1 / 2 : ℝ) ^ n) := by
    intro n
    have hexp_n : Real.exp ((n : ℝ) / 10) ≤ (10 / 9 : ℝ) ^ n := by
      rw [show (n : ℝ) / 10 = (n : ℝ) * (1 / 10) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_bound n
    have hpow59 : (1 / (2 : ℝ) ^ (n + 1)) * (10 / 9 : ℝ) ^ n = (1 / 2) * (5 / 9 : ℝ) ^ n := by
      rw [pow_succ', one_div, mul_inv, mul_assoc, ← inv_pow, ← mul_pow]
      norm_num
    have hpow12 : (1 / (2 : ℝ) ^ (n + 1)) * 1 = (1 / 2) * (1 / 2 : ℝ) ^ n := by
      rw [mul_one, pow_succ', one_div, mul_inv, ← inv_pow, ← one_div]
    have hcalc : (1 / (2 : ℝ) ^ (n + 1)) * (Real.exp ((n : ℝ) / 10) - 1) ≤
        (1 / 2) * (5 / 9 : ℝ) ^ n - (1 / 2) * (1 / 2 : ℝ) ^ n := by
      calc
        (1 / (2 : ℝ) ^ (n + 1)) * (Real.exp ((n : ℝ) / 10) - 1)
          ≤ (1 / (2 : ℝ) ^ (n + 1)) * ((10 / 9 : ℝ) ^ n - 1) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_n 1) (by positivity)
        _ = (1 / (2 : ℝ) ^ (n + 1)) * (10 / 9 : ℝ) ^ n - (1 / (2 : ℝ) ^ (n + 1)) * 1 :=
            mul_sub _ _ _
        _ = (1 / 2) * (5 / 9 : ℝ) ^ n - (1 / 2) * (1 / 2 : ℝ) ^ n := by rw [hpow59, hpow12]
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hcalc
  have hs1 : Summable (fun n : ℕ => (1 / 2 : ℝ) * (5 / 9 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs2 : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnonneg : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) * (5 / 9 : ℝ) ^ n - (1 / 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    have : (1 / 2 : ℝ) ^ n ≤ (5 / 9 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    linarith
  calc
    (∑' n : ℕ, ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) *
        ENNReal.ofReal (Real.exp ((n : ℝ) / 10) - 1))
      ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2) * (5 / 9 : ℝ) ^ n - (1 / 2) * (1 / 2 : ℝ) ^ n) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n : ℕ, ((1 / 2 : ℝ) * (5 / 9 : ℝ) ^ n - (1 / 2) * (1 / 2 : ℝ) ^ n)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hnonneg (hs1.sub hs2)]
    _ ≤ 1 := by
        rw [Summable.tsum_sub hs1 hs2, tsum_mul_left, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num),
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

private lemma f0_in_LPhi_and_q_pos :
    let f0 : ℝ →ₘ[μ] ℝ := AEEqFun.mk f0Fun f0Fun_measurable.aestronglyMeasurable
    ∃ hf0 : f0 ∈ LPhi, 1 / 10 ≤ qGauge ⟨f0, hf0⟩ := by
  let f0 : ℝ →ₘ[μ] ℝ := AEEqFun.mk f0Fun f0Fun_measurable.aestronglyMeasurable
  have hae : (f0 : ℝ → ℝ) =ᵐ[μ] f0Fun := AEEqFun.coeFn_mk f0Fun _
  have hf0_LPhi : f0 ∈ LPhi := ⟨1, f0_lux_one⟩
  refine ⟨hf0_LPhi, le_csInf (tailSet_nonempty ⟨f0, hf0_LPhi⟩) fun k ⟨hk_pos, hk_lt⟩ => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hsum_formula :
      (∫⁻ x, ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / k)) ∂μ) =
        ∑' n : ℕ, ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) *
          ENNReal.ofReal (Real.exp ((n : ℝ) / (10 * k)) - 1) := by
    have hcongr :
        (∫⁻ x, ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / k)) ∂μ) =
          ∫⁻ x, ENNReal.ofReal (Φ (f0Fun x / k)) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [hcongr, μ, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← dyadicInt_iUnion]
    rw [lintegral_iUnion (s := dyadicInt) (fun _ => measurableSet_Ioc) dyadicInt_disjoint]
    congr 1
    ext n
    have hcongr_n :
        (∫⁻ x in dyadicInt n, ENNReal.ofReal (Φ (f0Fun x / k))) =
          ∫⁻ _ in dyadicInt n, ENNReal.ofReal (Real.exp ((n : ℝ) / (10 * k)) - 1) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [f0Fun_eq_on hx]
      unfold Φ
      rw [abs_of_nonneg (by positivity)]
      ring_nf
    rw [hcongr_n, setLIntegral_const]
    have hvol : volume (dyadicInt n) = ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) := by
      rw [dyadicInt, Real.volume_Ioc]
      congr 1
      ring
    rw [hvol, mul_comm]
  have h10k : 1 ≤ 1 / (10 * k) := (one_le_div (by positivity)).mpr (by linarith)
  have hexp_ge2 : 2 ≤ Real.exp (1 / (10 * k)) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr h10k)
  have hterm_ge : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) *
        ENNReal.ofReal (Real.exp ((n : ℝ) / (10 * k)) - 1) := by
    intro n hn
    have hpow : (2 : ℝ) ^ n ≤ Real.exp ((n : ℝ) / (10 * k)) := by
      rw [show (n : ℝ) / (10 * k) = (n : ℝ) * (1 / (10 * k)) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) hexp_ge2 n
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    have hcalc : (1 / 4 : ℝ) ≤ (1 / (2 : ℝ) ^ (n + 1)) * (Real.exp ((n : ℝ) / (10 * k)) - 1) := by
      have h1 : (1 / (2 : ℝ) ^ (n + 1)) * ((2 : ℝ) ^ n - 1) ≤
          (1 / (2 : ℝ) ^ (n + 1)) * (Real.exp ((n : ℝ) / (10 * k)) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hpow 1) (by positivity)
      have h2 : (1 / (2 : ℝ) ^ (n + 1)) * ((2 : ℝ) ^ n - 1) =
          1 / 2 - 1 / (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp
      have h3 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        have : (2 : ℝ) * 2 ≤ 2 * (2 : ℝ) ^ n := by gcongr
        linarith
      have h4 : 1 / (2 : ℝ) ^ (n + 1) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) h3
      linarith
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hcalc
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * (∫⁻ x, ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / k)) ∂μ).toReal + 2)
  have hsum_ge :
      (∑ n ∈ Finset.Ico 1 (M + 1), ENNReal.ofReal (1 / 4)) ≤
        ∫⁻ x, ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / k)) ∂μ := by
    rw [hsum_formula]
    calc
      (∑ n ∈ Finset.Ico 1 (M + 1), ENNReal.ofReal (1 / 4))
        ≤ ∑ n ∈ Finset.Ico 1 (M + 1), ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) *
            ENNReal.ofReal (Real.exp ((n : ℝ) / (10 * k)) - 1) :=
          Finset.sum_le_sum fun n hn => hterm_ge n (Finset.mem_Ico.mp hn).1
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) *
            ENNReal.ofReal (Real.exp ((n : ℝ) / (10 * k)) - 1) :=
          ENNReal.sum_le_tsum _
  have hcard : (Finset.Ico 1 (M + 1)).card = M := by simp
  have hsum_eval :
      (∑ _n ∈ Finset.Ico 1 (M + 1), ENNReal.ofReal (1 / 4)) = ENNReal.ofReal ((M : ℝ) / 4) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  rw [hsum_eval] at hsum_ge
  have hle_real := ENNReal.toReal_mono hk_lt.ne hsum_ge
  rw [ENNReal.toReal_ofReal (by positivity)] at hle_real
  linarith

private lemma young_ineq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ (Real.exp x - 1) + y * max 0 (Real.log y) := by
  by_cases hy1 : y ≤ 1
  · have hmax : max 0 (Real.log y) = 0 := by
      apply max_eq_left
      by_cases hy0 : y = 0
      · simp [hy0]
      · exact Real.log_nonpos hy hy1
    rw [hmax, mul_zero, add_zero]
    have h1 : x * y ≤ x * 1 := mul_le_mul_of_nonneg_left hy1 hx
    have h2 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    linarith
  · have hy_gt1 : 1 < y := lt_of_not_ge hy1
    have hy_pos : 0 < y := zero_lt_one.trans hy_gt1
    have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy_gt1.le
    rw [max_eq_right hlog_nonneg]
    have h1 : (x - Real.log y) + 1 ≤ Real.exp (x - Real.log y) := Real.add_one_le_exp _
    rw [Real.exp_sub, Real.exp_log hy_pos] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hy_pos.le
    rw [div_mul_cancel₀ _ hy_pos.ne'] at h2
    linarith

private noncomputable def fTruncFun (N : ℕ) (x : ℝ) : ℝ :=
  min (f0Fun x) ((N : ℝ) / 10)

private lemma fTruncFun_measurable (N : ℕ) : Measurable (fTruncFun N) :=
  f0Fun_measurable.min measurable_const

theorem main_disproof : ¬ (type_of% @OMA.S_mo_477970.main) := by
  intro hAll
  let f0 : ℝ →ₘ[μ] ℝ := AEEqFun.mk f0Fun f0Fun_measurable.aestronglyMeasurable
  obtain ⟨hf0_LPhi, hq_f0⟩ := f0_in_LPhi_and_q_pos
  let f0L : LPhi := ⟨f0, hf0_LPhi⟩
  have hf0_ne : f0L ≠ 0 := by
    intro h0
    have hz : qGauge f0L = 0 := h0 ▸ qGauge_zero
    linarith
  have hSpan_dom : ∀ z : Submodule.span ℝ ({f0L} : Set LPhi),
      ∃ t : ℝ, (z : LPhi) = t • f0L := by
    rintro ⟨z, hz⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨t, ht.symm⟩
  let domP : Submodule ℝ LPhi := Submodule.span ℝ ({f0L} : Set LPhi)
  let baseFun : domP →ₗ[ℝ] ℝ :=
    { toFun := fun z => (Classical.choose (hSpan_dom z)) * qGauge f0L
      map_add' := fun z₁ z₂ => by
        have h1 := Classical.choose_spec (hSpan_dom z₁)
        have h2 := Classical.choose_spec (hSpan_dom z₂)
        have h12 := Classical.choose_spec (hSpan_dom (z₁ + z₂))
        have hcomb : (Classical.choose (hSpan_dom (z₁ + z₂))) • f0L =
            (Classical.choose (hSpan_dom z₁) + Classical.choose (hSpan_dom z₂)) • f0L := by
          rw [← h12, add_smul, ← h1, ← h2]
          rfl
        have ht : Classical.choose (hSpan_dom (z₁ + z₂)) =
            Classical.choose (hSpan_dom z₁) + Classical.choose (hSpan_dom z₂) :=
          smul_left_injective ℝ hf0_ne hcomb
        rw [ht, add_mul]
      map_smul' := fun c z => by
        have h1 := Classical.choose_spec (hSpan_dom z)
        have hcz := Classical.choose_spec (hSpan_dom (c • z))
        have hcomb : (Classical.choose (hSpan_dom (c • z))) • f0L =
            (c * Classical.choose (hSpan_dom z)) • f0L := by
          rw [← hcz, mul_smul, ← h1]
          rfl
        have ht : Classical.choose (hSpan_dom (c • z)) = c * Classical.choose (hSpan_dom z) :=
          smul_left_injective ℝ hf0_ne hcomb
        simp [ht, mul_assoc] }
  let pmap : LPhi →ₗ.[ℝ] ℝ := { domain := domP, toFun := baseFun }
  have hle_N : ∀ x : domP, pmap x ≤ qGauge x.1 := by
    intro x
    change baseFun x ≤ qGauge x.1
    dsimp [baseFun]
    let t := Classical.choose (hSpan_dom x)
    have hx : x.1 = t • f0L := Classical.choose_spec (hSpan_dom x)
    have hq_eq : qGauge x.1 = qGauge (t • f0L) := congrArg qGauge hx
    rw [hq_eq]
    change t * qGauge f0L ≤ qGauge (t • f0L)
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have : t * qGauge f0L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht.le (qGauge_nonneg _)
      exact this.trans (qGauge_nonneg _)
    · rw [ht, zero_mul, zero_smul]
      exact qGauge_nonneg _
    · rw [qGauge_smul_pos ht f0L]
  obtain ⟨φ0, hφ0_ext, hφ0_le⟩ :=
    exists_extension_of_le_sublinear pmap qGauge (fun _ hc x => qGauge_smul_pos hc x) qGauge_add hle_N
  obtain ⟨φ, hφ_ext⟩ := LinearMap.exists_extend φ0
  have hφ_bdd : ∃ C : ℝ, ∀ f : ℝ →ₘ[μ] ℝ, (lux f).Nonempty → |φ f| ≤ C * lnorm f := by
    refine ⟨1, fun f hf => ?_⟩
    rw [one_mul]
    let fL : LPhi := ⟨f, hf⟩
    have h1 : φ f = φ0 fL := by
      have : f = LPhi.subtype fL := rfl
      rw [this, ← LinearMap.comp_apply, hφ_ext]
    have h2 : φ (-f) = φ0 (-fL) := by
      have : -f = LPhi.subtype (-fL) := rfl
      rw [this, ← LinearMap.comp_apply, hφ_ext]
    have hupper : φ f ≤ qGauge fL := h1 ▸ hφ0_le fL
    have hlower : -(φ f) ≤ qGauge fL := by
      rw [← map_neg φ, h2]
      exact (hφ0_le (-fL)).trans_eq (qGauge_neg fL)
    exact (abs_le.mpr ⟨by linarith, hupper⟩).trans (qGauge_le_lnorm fL)
  have hφ_f0 : 1 / 10 ≤ φ f0 := by
    have hf0_dom : f0L ∈ pmap.domain := Submodule.subset_span (Set.mem_singleton f0L)
    have h1 : φ f0 = φ0 f0L := by
      have : f0 = LPhi.subtype f0L := rfl
      rw [this, ← LinearMap.comp_apply, hφ_ext]
    have h2 : φ0 f0L = baseFun ⟨f0L, hf0_dom⟩ := hφ0_ext ⟨f0L, hf0_dom⟩
    have h3 : baseFun ⟨f0L, hf0_dom⟩ = qGauge f0L := by
      dsimp [baseFun]
      have hspec := Classical.choose_spec (hSpan_dom ⟨f0L, hf0_dom⟩)
      have h1_smul : (1 : ℝ) • f0L = Classical.choose (hSpan_dom ⟨f0L, hf0_dom⟩) • f0L := by
        rw [one_smul]; exact hspec
      have ht : Classical.choose (hSpan_dom ⟨f0L, hf0_dom⟩) = 1 :=
        (smul_left_injective ℝ hf0_ne h1_smul).symm
      rw [ht, one_mul]
    linarith
  obtain ⟨g, hg_psi, hg_rep⟩ := hAll φ hφ_bdd
  have hg_int_f0 : Integrable (fun x => f0Fun x * (g : ℝ → ℝ) x) μ := by
    have hae_f0 : (f0 : ℝ → ℝ) =ᵐ[μ] f0Fun := AEEqFun.coeFn_mk f0Fun _
    have hmeas : AEStronglyMeasurable (fun x => (f0 : ℝ → ℝ) x * (g : ℝ → ℝ) x) μ :=
      f0.aestronglyMeasurable.mul g.aestronglyMeasurable
    have hint_ae : Integrable (fun x => (f0 : ℝ → ℝ) x * (g : ℝ → ℝ) x) μ := by
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hbound :
          (fun x => ENNReal.ofReal ‖(f0 : ℝ → ℝ) x * (g : ℝ → ℝ) x‖) ≤
            fun x => ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / 1)) + ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x)) := by
        intro x
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
        have hy := young_ineq (x := |(f0 : ℝ → ℝ) x|) (y := |(g : ℝ → ℝ) x|) (abs_nonneg _) (abs_nonneg _)
        rw [← ENNReal.ofReal_add (phi_nonneg _) (by unfold Ψ; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [Φ, Ψ, div_one] using hy
      have hle_int := lintegral_mono (μ := μ) hbound
      rw [lintegral_add_left' (aemeasurable_phi f0 1)] at hle_int
      have hf0_fin : ∫⁻ x, ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / 1)) ∂μ < ⊤ :=
        f0_lux_one.2.trans_lt ENNReal.one_lt_top
      exact hle_int.trans_lt (ENNReal.add_lt_top.mpr ⟨hf0_fin, hg_psi⟩)
    refine hint_ae.congr ?_
    filter_upwards [hae_f0] with x hx
    rw [hx]
  have htrunc_zero : ∀ N : ℕ, ∫ x, fTruncFun N x * (g : ℝ → ℝ) x ∂μ = 0 := by
    intro N
    let fN : ℝ →ₘ[μ] ℝ := AEEqFun.mk (fTruncFun N) (fTruncFun_measurable N).aestronglyMeasurable
    have hae_N : (fN : ℝ → ℝ) =ᵐ[μ] fTruncFun N := AEEqFun.coeFn_mk (fTruncFun N) _
    have hbdd_N : ∀ᵐ x ∂μ, |(fN : ℝ → ℝ) x| ≤ (N : ℝ) / 10 := by
      filter_upwards [hae_N] with x hx
      rw [hx]
      have hnonneg : 0 ≤ fTruncFun N x := le_min (f0Fun_nonneg x) (by positivity)
      rw [abs_of_nonneg hnonneg]
      exact min_le_right _ _
    obtain ⟨hfN_LPhi, hqN⟩ := qGauge_zero_of_bdd fN (by positivity) hbdd_N
    have hφ_N_eq : φ fN = 0 := by
      let fNL : LPhi := ⟨fN, hfN_LPhi⟩
      have h1 : φ fN = φ0 fNL := by
        have : fN = LPhi.subtype fNL := rfl
        rw [this, ← LinearMap.comp_apply, hφ_ext]
      have h2 : φ (-fN) = φ0 (-fNL) := by
        have : -fN = LPhi.subtype (-fNL) := rfl
        rw [this, ← LinearMap.comp_apply, hφ_ext]
      have hupper : φ fN ≤ 0 := h1 ▸ (hφ0_le fNL).trans_eq hqN
      have hlower : -(φ fN) ≤ 0 := by
        rw [← map_neg φ, h2]
        exact (hφ0_le (-fNL)).trans_eq ((qGauge_neg fNL).trans hqN)
      linarith
    have hrep_N := hg_rep fN hfN_LPhi
    rw [hφ_N_eq] at hrep_N
    have hcongr : ∫ x, fTruncFun N x * (g : ℝ → ℝ) x ∂μ = ∫ x, (fN : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae_N] with x hx
      rw [hx]
    rw [hcongr, ← hrep_N]
  have hlim_int : Tendsto (fun N : ℕ => ∫ x, fTruncFun N x * (g : ℝ → ℝ) x ∂μ) atTop
      (𝓝 (∫ x, f0Fun x * (g : ℝ → ℝ) x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f0Fun x * (g : ℝ → ℝ) x|)
      (fun N => (fTruncFun_measurable N).aestronglyMeasurable.mul g.aestronglyMeasurable)
      hg_int_f0.norm
      (fun N => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hnonneg : 0 ≤ fTruncFun N x := le_min (f0Fun_nonneg x) (by positivity)
      have hle : |fTruncFun N x| ≤ |f0Fun x| := by
        rw [abs_of_nonneg hnonneg, abs_of_nonneg (f0Fun_nonneg x)]
        exact min_le_left _ _
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    · obtain ⟨M, hM⟩ := exists_nat_gt (10 * f0Fun x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with N hNM
      have hN10 : f0Fun x ≤ (N : ℝ) / 10 := by
        have : (M : ℝ) ≤ N := Nat.cast_le.mpr hNM
        linarith
      simp [fTruncFun, min_eq_left hN10]
  have hint_zero : ∫ x, f0Fun x * (g : ℝ → ℝ) x ∂μ = 0 := by
    have hconst : (fun N : ℕ => ∫ x, fTruncFun N x * (g : ℝ → ℝ) x ∂μ) = fun _ => 0 :=
      funext htrunc_zero
    rw [hconst] at hlim_int
    exact tendsto_nhds_unique hlim_int tendsto_const_nhds
  have hrep_f0 := hg_rep f0 hf0_LPhi
  have hcongr_f0 : ∫ x, (f0 : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂μ = ∫ x, f0Fun x * (g : ℝ → ℝ) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [AEEqFun.coeFn_mk f0Fun _] with x hx
    rw [hx]
  rw [hcongr_f0, hint_zero] at hrep_f0
  linarith

end OMA.P_mo_477970

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477970.main) :=
  OMA.P_mo_477970.main_disproof
