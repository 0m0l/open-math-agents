import OMAStatements.S_mo_511470
import Mathlib

-- Problem: mo-511470
-- Upstream: https://mathoverflow.net/questions/511470
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped Distributions SchwartzMap ContDiff


namespace OMA.Aux_mo_511470
open InnerProductSpace

theorem limitRange {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : X → StrongDual ℂ H) (z : ℕ → H) (C : ℝ)
    (hz : ∀ i, ‖z i‖ ≤ C) (f : X → ℂ)
    (ht : ∀ x, Tendsto (fun i => T x (z i)) atTop (𝓝 (f x))) :
    ∃ a : H, ∀ x, T x a = f x := by
  let D := toDual ℂ H
  let G : (H → ℂ) → X → ℂ := fun g x => star (g (D.symm (T x)))
  have hg (a : H) (x : X) : G (D a) x = T x a := by
    change (starRingEnd ℂ) (D a (D.symm (T x))) = _
    rw [show D a (D.symm (T x)) = inner ℂ a (D.symm (T x)) from rfl,
      inner_conj_symm]
    exact congrArg (fun l : StrongDual ℂ H => l a) (D.apply_symm_apply (T x))
  have hc : Continuous G := continuous_pi fun x => (continuous_apply _).star
  have hk := (ContinuousLinearMap.isCompact_image_coe_closedBall
    (0 : StrongDual ℂ H) C).image hc
  have hf := hk.isClosed.mem_of_tendsto (tendsto_pi_nhds.mpr ht)
    (Eventually.of_forall fun i => ⟨D (z i), ⟨D (z i), by simpa using hz i, rfl⟩,
      funext (hg (z i))⟩)
  obtain ⟨_, ⟨l, _, rfl⟩, rfl⟩ := hf
  obtain ⟨a, rfl⟩ := D.surjective l
  exact ⟨a, fun x => (hg a x).symm⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gain (s : ℝ) (u : 𝓢'(E, ℂ)) (z : ℕ → Lp ℂ 2 (volume : Measure E))
    (C : ℝ) (hz : ∀ k, ‖z k‖ ≤ C)
    (ht : Tendsto (fun k => besselPotential E ℂ (-s) (z k)) atTop (𝓝 u)) :
    MemSobolev s 2 u := by
  have h : Tendsto (fun k => (z k : 𝓢'(E, ℂ))) atTop (𝓝 (besselPotential E ℂ s u)) := by
    simpa [Function.comp_def] using ((besselPotential E ℂ s).continuous.tendsto u).comp ht
  let ev (x : 𝓢(E, ℂ)) : 𝓢'(E, ℂ) →L[ℂ] ℂ :=
    { toFun := fun g => g x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := by fun_prop }
  obtain ⟨a, ha⟩ := limitRange (fun x => (ev x).comp
    (Lp.toTemperedDistributionCLM ℂ volume 2)) z C hz
    (fun x => besselPotential E ℂ s u x) (fun x => ((ev x).continuous.tendsto _).comp h)
  exact ⟨a, ContinuousLinearMap.ext fun x => (ha x).symm⟩

theorem smooth (u : 𝓢'(E, ℂ)) (hu : ∀ s, MemSobolev s 2 u) :
    ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ ∀ g : 𝓢(E, ℂ), u g = ∫ x, g x • f x := by
  let d : ℝ := Module.finrank ℝ E + (1 : ℝ)
  have hd : (Module.finrank ℝ E : ℝ) < 2 * d := by
    unfold d
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  obtain ⟨v, hv⟩ := (hu d).fourier_memL1 hd
  have iv := L1.integrable_coeFn v
  have hf : ContDiff ℝ ∞ (𝓕 (v : E → ℂ)) := by
    apply Real.contDiff_fourier
    intro n _
    have hb : MemSobolev d 2 (besselPotential E ℂ (2 * n) u) :=
      memSobolev_besselPotential_iff.mpr (hu _)
    obtain ⟨w, hw⟩ := hb.fourier_memL1 hd
    rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply, hv,
      show 2 * (n : ℝ) / 2 = n by ring] at hw
    simp only [Real.rpow_natCast] at hw
    let a : E → ℂ := fun x => ((1 + ‖x‖ ^ 2 : ℝ) ^ n : ℝ)
    have ha : a.HasTemperateGrowth := by unfold a; fun_prop
    have he : ∀ᵐ x ∂volume, a x • v x = w x := by
      apply ae_eq_of_integral_contDiff_smul_eq
        (iv.locallyIntegrable.continuous_smul ha.1.continuous)
        (L1.integrable_coeFn w).locallyIntegrable
      intro g hg hc
      have h := DFunLike.congr_fun hw ((hc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hg))
      rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply ha] at h
      simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm, Complex.real_smul] using h
    apply (L1.integrable_coeFn w).norm.mono' (by fun_prop)
    filter_upwards [he] with x hx
    rw [← hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold a
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [sq_nonneg (‖x‖ - 1)]) _
  refine ⟨𝓕⁻ (v : E → ℂ), ?_, ?_⟩
  · rw [show 𝓕⁻ (v : E → ℂ) = (𝓕 (v : E → ℂ)) ∘ (fun x => -x) from funext (Real.fourierInv_eq_fourier_neg _)]
    exact hf.comp (contDiff_id.neg)
  intro g
  calc
    u g = 𝓕 u (𝓕⁻ g) := by rw [TemperedDistribution.fourier_apply, fourier_fourierInv_eq]
    _ = ∫ x, 𝓕⁻ (g : E → ℂ) x • v x := by rw [hv, Lp.toTemperedDistribution_apply, SchwartzMap.fourierInv_coe]
    _ = ∫ x, 𝓕 (g : E → ℂ) x • v (-x) := by
      rw [← integral_neg_eq_self (fun x => 𝓕 (g : E → ℂ) x • v (-x))]
      simp_rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    _ = _ := by
      rw [Real.fourierInv_eq_fourier_comp_neg]
      have i : Integrable (fun x => v (-x)) := (Measure.measurePreserving_neg _).integrable_comp_of_integrable iv
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
        Real.continuous_fourierChar continuous_inner g.integrable i

end OMA.Aux_mo_511470

theorem OMA.solution : type_of% @OMA.S_mo_511470.main := by
  intro E _ _ _ _ _ Ω u U m ε loc _ he base step
  have iter (n : ℕ) : ∀ χ, MemSobolev (-m + n * ε) 2 (U χ) := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      intro χ
      obtain ⟨ψ, _, hψ⟩ := step χ (-m + n * ε) (le_add_of_nonneg_right (by positivity))
      obtain ⟨z, C, hz, ht⟩ := hψ (ih ψ)
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact OMA.Aux_mo_511470.gain _ _ z C hz ht
  intro χ
  have hall (s : ℝ) : MemSobolev s 2 (U χ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((s + m) / ε)
    exact MemSobolev.mono (by linarith [(div_lt_iff₀ he).mp hn]) (iter n χ)
  obtain ⟨f, hf, h⟩ := OMA.Aux_mo_511470.smooth _ hall
  refine ⟨hall, f, hf, ?_⟩
  intro φ hd hc
  rw [← loc χ φ hd hc, h]
  simp [Complex.real_smul]
