import OMAStatements.S_mo_297150
import Mathlib

open MeasureTheory Set Real

namespace OMA.Aux297


theorem null_image_of_succ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ F + 1 = Module.finrank ℝ E) (g : F → E) (U : Set F)
    (hg : DifferentiableOn ℝ g U) :
    μ (g '' U) = 0 := by
  have hd : Module.finrank ℝ (F × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self]; exact hdim
  let e : (F × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hd
  let f : E → E := fun x => g (e.symm x).1
  let V : Submodule ℝ E := (LinearMap.range ((e : (F × ℝ) →L[ℝ] E).toLinearMap ∘ₗ LinearMap.inl ℝ F ℝ))
  have hV : V ≠ ⊤ := by
    intro h
    have : e (0, 1) ∈ V := h ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := this
    have := congrArg e.symm hy
    simp at this
  have hnull : μ ((V : Set E) ∩ {x | (e.symm x).1 ∈ U}) = 0 :=
    measure_mono_null Set.inter_subset_left (Measure.addHaar_submodule μ V hV)
  have hf : DifferentiableOn ℝ f ((V : Set E) ∩ {x | (e.symm x).1 ∈ U}) := by
    intro x hx
    have h1 : DifferentiableAt ℝ (fun y : E => (e.symm y).1) x :=
      ((ContinuousLinearMap.fst ℝ F ℝ).comp (e.symm : E →L[ℝ] F × ℝ)).differentiableAt
    exact (hg _ hx.2).comp x h1.differentiableWithinAt (fun z hz => hz.2)
  have := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hf hnull
  refine measure_mono_null ?_ this
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨e (u, 0), ⟨⟨u, rfl⟩, by simpa using hu⟩, by simp [f]⟩

abbrev V4 := Fin 4 → ℝ

instance : (volume : Measure (V4 × V4)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

/-- the generic family -/
noncomputable def Bf (γ₁ γ₂ : ℝ → V4) (v w : V4) (t s : ℝ) : V4 :=
  (1 - t) • γ₁ s + t • γ₂ s + (t * (1 - t)) • (cos (2 * π * s) • v + sin (2 * π * s) • w)

theorem circ_inj {s s' : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hs' : s' ∈ Ico (0:ℝ) 1)
    (hc : cos (2 * π * s) = cos (2 * π * s')) (hn : sin (2 * π * s) = sin (2 * π * s')) : s = s' := by
  have := Real.Angle.cos_sin_inj hc hn
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at this
  obtain ⟨k, hk⟩ := this
  have hk' : s - s' = k := by
    have hπ : (2 * π) ≠ 0 := by positivity
    apply mul_left_cancel₀ hπ; linarith
  have h1 : (k:ℝ) < 1 := by rw [← hk']; linarith [hs.2, hs'.1]
  have h2 : (-1:ℝ) < k := by rw [← hk']; linarith [hs.1, hs'.2]
  have : k = 0 := by
    have a : k < 1 := by exact_mod_cast h1
    have b : -1 < k := by exact_mod_cast h2
    omega
  subst this; simp at hk'; linarith

theorem gen_inj (γ₁ γ₂ : ℝ → V4) (h₁ : Differentiable ℝ γ₁) (h₂ : Differentiable ℝ γ₂) :
    volume {p : V4 × V4 | ∃ t ∈ Ioo (0:ℝ) 1, ∃ s ∈ Ico (0:ℝ) 1, ∃ s' ∈ Ico (0:ℝ) 1, s ≠ s' ∧
      Bf γ₁ γ₂ p.1 p.2 t s = Bf γ₁ γ₂ p.1 p.2 t s'} = 0 := by
  let D : ℝ → ℝ → ℝ → V4 := fun t s s' => (1 - t) • (γ₁ s - γ₁ s') + t • (γ₂ s - γ₂ s')
  let C : ℝ → ℝ → ℝ := fun s s' => cos (2 * π * s) - cos (2 * π * s')
  let S : ℝ → ℝ → ℝ := fun s s' => sin (2 * π * s) - sin (2 * π * s')
  let g₁ : (ℝ × ℝ × ℝ) × V4 → V4 × V4 := fun x =>
    (-(x.1.1 * (1 - x.1.1) * C x.1.2.1 x.1.2.2)⁻¹ •
      (D x.1.1 x.1.2.1 x.1.2.2 + (x.1.1 * (1 - x.1.1) * S x.1.2.1 x.1.2.2) • x.2), x.2)
  let g₂ : (ℝ × ℝ × ℝ) × V4 → V4 × V4 := fun x =>
    (x.2, -(x.1.1 * (1 - x.1.1) * S x.1.2.1 x.1.2.2)⁻¹ •
      (D x.1.1 x.1.2.1 x.1.2.2 + (x.1.1 * (1 - x.1.1) * C x.1.2.1 x.1.2.2) • x.2))
  let U₁ : Set ((ℝ × ℝ × ℝ) × V4) := {x | x.1.1 * (1 - x.1.1) * C x.1.2.1 x.1.2.2 ≠ 0}
  let U₂ : Set ((ℝ × ℝ × ℝ) × V4) := {x | x.1.1 * (1 - x.1.1) * S x.1.2.1 x.1.2.2 ≠ 0}
  have hdim : Module.finrank ℝ ((ℝ × ℝ × ℝ) × V4) + 1 = Module.finrank ℝ (V4 × V4) := by
    simp [Module.finrank_prod]
  have hg₁ : DifferentiableOn ℝ g₁ U₁ := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    have hx' : x.1.1 * (1 - x.1.1) * C x.1.2.1 x.1.2.2 ≠ 0 := hx
    simp only [g₁, D, C, S] at hx' ⊢
    fun_prop (disch := exact hx')
  have hg₂ : DifferentiableOn ℝ g₂ U₂ := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    have hx' : x.1.1 * (1 - x.1.1) * S x.1.2.1 x.1.2.2 ≠ 0 := hx
    simp only [g₂, D, C, S] at hx' ⊢
    fun_prop (disch := exact hx')
  refine measure_mono_null ?_ (measure_union_null (null_image_of_succ volume hdim g₁ U₁ hg₁)
    (null_image_of_succ volume hdim g₂ U₂ hg₂))
  rintro ⟨v, w⟩ ⟨t, ht, s, hs, s', hs', hne, heq⟩
  have hτ : t * (1 - t) ≠ 0 := by
    have := ht.1; have := ht.2; apply mul_ne_zero <;> linarith
  -- key linear equation
  have key : D t s s' + (t * (1 - t) * C s s') • v + (t * (1 - t) * S s s') • w = 0 := by
    have := sub_eq_zero.mpr heq
    rw [← this]; simp only [Bf, D, C, S]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  by_cases hc : C s s' = 0
  · have hsn : S s s' ≠ 0 := by
      intro hsn; apply hne
      exact circ_inj hs hs' (sub_eq_zero.mp hc) (sub_eq_zero.mp hsn)
    right
    refine ⟨((t, s, s'), v), mul_ne_zero hτ hsn, ?_⟩
    simp only [g₂, Prod.mk.injEq, true_and]
    have hne' : t * (1 - t) * S s s' ≠ 0 := mul_ne_zero hτ hsn
    rw [neg_smul, neg_eq_iff_eq_neg, inv_smul_eq_iff₀ hne']
    rw [← sub_eq_zero]; rw [← key]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]; ring
  · left
    refine ⟨((t, s, s'), w), mul_ne_zero hτ hc, ?_⟩
    simp only [g₁, Prod.mk.injEq, and_true]
    have hne' : t * (1 - t) * C s s' ≠ 0 := mul_ne_zero hτ hc
    rw [neg_smul, neg_eq_iff_eq_neg, inv_smul_eq_iff₀ hne']
    rw [← sub_eq_zero]; rw [← key]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]; ring

noncomputable def Bd (d₁ d₂ : ℝ → V4) (v w : V4) (t s : ℝ) : V4 :=
  (1 - t) • d₁ s + t • d₂ s + (t * (1 - t) * (2 * π)) • (-(sin (2 * π * s)) • v + cos (2 * π * s) • w)

theorem gen_imm (d₁ d₂ : ℝ → V4) (h₁ : Differentiable ℝ d₁) (h₂ : Differentiable ℝ d₂) :
    volume {p : V4 × V4 | ∃ t ∈ Ioo (0:ℝ) 1, ∃ s : ℝ, Bd d₁ d₂ p.1 p.2 t s = 0} = 0 := by
  let G : ℝ → ℝ → V4 := fun t s => (1 - t) • d₁ s + t • d₂ s
  let K : ℝ → ℝ := fun t => t * (1 - t) * (2 * π)
  let g₁ : (ℝ × ℝ × ℝ) × V4 → V4 × V4 := fun x =>
    ((K x.1.1 * sin (2 * π * x.1.2.1))⁻¹ • (G x.1.1 x.1.2.1 + (K x.1.1 * cos (2 * π * x.1.2.1)) • x.2), x.2)
  let g₂ : (ℝ × ℝ × ℝ) × V4 → V4 × V4 := fun x =>
    (x.2, -(K x.1.1 * cos (2 * π * x.1.2.1))⁻¹ • (G x.1.1 x.1.2.1 - (K x.1.1 * sin (2 * π * x.1.2.1)) • x.2))
  let U₁ : Set ((ℝ × ℝ × ℝ) × V4) := {x | K x.1.1 * sin (2 * π * x.1.2.1) ≠ 0}
  let U₂ : Set ((ℝ × ℝ × ℝ) × V4) := {x | K x.1.1 * cos (2 * π * x.1.2.1) ≠ 0}
  have hdim : Module.finrank ℝ ((ℝ × ℝ × ℝ) × V4) + 1 = Module.finrank ℝ (V4 × V4) := by
    simp [Module.finrank_prod]
  have hg₁ : DifferentiableOn ℝ g₁ U₁ := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    have hx' : K x.1.1 * sin (2 * π * x.1.2.1) ≠ 0 := hx
    simp only [g₁, G, K] at hx' ⊢
    fun_prop (disch := exact hx')
  have hg₂ : DifferentiableOn ℝ g₂ U₂ := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    have hx' : K x.1.1 * cos (2 * π * x.1.2.1) ≠ 0 := hx
    simp only [g₂, G, K] at hx' ⊢
    fun_prop (disch := exact hx')
  refine measure_mono_null ?_ (measure_union_null (null_image_of_succ volume hdim g₁ U₁ hg₁)
    (null_image_of_succ volume hdim g₂ U₂ hg₂))
  rintro ⟨v, w⟩ ⟨t, ht, s, heq⟩
  have hK : K t ≠ 0 := by
    have := ht.1; have := ht.2; simp only [K]; apply mul_ne_zero; apply mul_ne_zero <;> linarith
    positivity
  have key : G t s + (K t * cos (2 * π * s)) • w - (K t * sin (2 * π * s)) • v = 0 := by
    rw [← heq]; simp only [Bd, G, K]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring
  by_cases hsn : sin (2 * π * s) = 0
  · have hc : cos (2 * π * s) ≠ 0 := by
      intro hc; have := sin_sq_add_cos_sq (2 * π * s); rw [hsn, hc] at this; norm_num at this
    right
    refine ⟨((t, s, 0), v), mul_ne_zero hK hc, ?_⟩
    simp only [g₂, Prod.mk.injEq, true_and]
    have hne' : K t * cos (2 * π * s) ≠ 0 := mul_ne_zero hK hc
    rw [neg_smul, neg_eq_iff_eq_neg, inv_smul_eq_iff₀ hne']
    rw [← sub_eq_zero]; rw [← key]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]; ring
  · left
    refine ⟨((t, s, 0), w), mul_ne_zero hK hsn, ?_⟩
    simp only [g₁, Prod.mk.injEq, and_true]
    have hne' : K t * sin (2 * π * s) ≠ 0 := mul_ne_zero hK hsn
    rw [inv_smul_eq_iff₀ hne']
    rw [← sub_eq_zero]; rw [← key]

theorem gen_u0 (Φ : ℝ → ℝ → V4) (n : ℝ → V4) (hΦ : Differentiable ℝ (Function.uncurry Φ))
    (hn : Differentiable ℝ n)
    (hne : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1, Φ t s ≠ 0) :
    volume {u : V4 | ∃ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Ioo (0:ℝ) 1, ∃ l : ℝ, Φ t s = l • (n t + u)} = 0 := by
  let g : ℝ × ℝ × ℝ → V4 := fun x => x.2.2⁻¹ • Φ x.1 x.2.1 - n x.1
  let U : Set (ℝ × ℝ × ℝ) := {x | x.2.2 ≠ 0}
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) + 1 = Module.finrank ℝ V4 := by
    simp [Module.finrank_prod]
  have hg : DifferentiableOn ℝ g U := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    have hx' : x.2.2 ≠ 0 := hx
    have hΦ' : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => Φ x.1 x.2.1) x :=
      have hc : Differentiable ℝ (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) := by fun_prop
      (hΦ.comp hc) x
    have hn' : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => n x.1) x := (hn.comp differentiable_fst) x
    have hi : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => x.2.2⁻¹) x := by fun_prop (disch := exact hx')
    exact (hi.smul hΦ').sub hn'
  refine measure_mono_null ?_ (null_image_of_succ volume hdim g U hg)
  rintro u ⟨t, ht, s, hs, l, heq⟩
  have hl : l ≠ 0 := by
    rintro rfl; exact hne t ht s hs (by simpa using heq)
  refine ⟨(t, s, l), hl, ?_⟩
  simp only [g, heq, smul_smul, inv_mul_cancel₀ hl, one_smul]; abel



theorem partial_eq (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 1 (Function.uncurry F)) (t s : ℝ) :
    HasDerivAt (fun t => F t s) (fderiv ℝ (Function.uncurry F) (t, s) (1, 0)) t := by
  have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (t, s)) (t, s) :=
    (hF.differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (t, s)) ((1:ℝ), (0:ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  exact h1.comp_hasDerivAt t h2

theorem hasDerivAt_pint (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 1 (Function.uncurry F)) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..1, F t s)
      (∫ s in (0:ℝ)..1, fderiv ℝ (Function.uncurry F) (t₀, s) (1, 0)) t₀ := by
  set G : ℝ → ℝ → ℝ := fun t s => fderiv ℝ (Function.uncurry F) (t, s) (1, 0) with hG
  have hGc : Continuous (Function.uncurry G) := by
    have : Continuous (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p) :=
      hF.continuous_fderiv one_ne_zero
    exact this.clm_apply continuous_const
  have hFc : Continuous (Function.uncurry F) := hF.continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0:ℝ) 1)).exists_bound_of_continuousOn
      hGc.continuousOn
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (F := F) (F' := G) (x₀ := t₀) (bound := fun _ => C)
    (s := Ioo (t₀ - 1) (t₀ + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun x =>
      (hFc.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable)
    ((hFc.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _)
    ((hGc.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s hs x hx => by
      have hs' : s ∈ Icc (0:ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hs; exact ⟨hs.1.le, hs.2⟩
      exact hC (x, s) ⟨Ioo_subset_Icc_self hx, hs'⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s _ x _ => partial_eq F hF x s)
  exact this.2

theorem contDiff_pint_nat (n : ℕ) : ∀ F : ℝ → ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) →
    ContDiff ℝ n (fun t => ∫ s in (0:ℝ)..1, F t s) := by
  induction n with
  | zero =>
    intro F hF
    exact contDiff_zero.2 (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hF.continuous 0 1)
  | succ n ih =>
    intro F hF
    have hF1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by exact_mod_cast le_top)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_pint F hF1 t).differentiableAt, by simp, ?_⟩
    have hd : deriv (fun t => ∫ s in (0:ℝ)..1, F t s) =
        fun t => ∫ s in (0:ℝ)..1, (fun t s => fderiv ℝ (Function.uncurry F) (t, s) (1, 0)) t s := by
      funext t; exact (hasDerivAt_pint F hF1 t).deriv
    rw [hd]
    apply ih
    have : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p) :=
      hF.fderiv_right (by simp)
    exact this.clm_apply contDiff_const

theorem contDiff_pint (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => ∫ s in (0:ℝ)..1, F t s) :=
  contDiff_infty.2 fun n => contDiff_pint_nat n F hF



def ω (a b : V4) : ℝ := a 0 * b 2 + a 1 * b 3 - a 2 * b 0 - a 3 * b 1

theorem comp_hasDerivAt {B : ℝ → V4} {B' : V4} {s : ℝ} (h : HasDerivAt B B' s) (i : Fin 4) :
    HasDerivAt (fun u => B u i) (B' i) s := (hasDerivAt_pi.1 h) i

/-- integration by parts for periodic functions -/
theorem ibp_periodic {u v u' v' : ℝ → ℝ} (hu : ∀ s, HasDerivAt u (u' s) s) (hv : ∀ s, HasDerivAt v (v' s) s)
    (hu' : Continuous u') (hv' : Continuous v') (hp : u 1 * v 1 = u 0 * v 0) :
    ∫ s in (0:ℝ)..1, u s * v' s = - ∫ s in (0:ℝ)..1, u' s * v s := by
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun s _ => hu s) (fun s _ => hv s) (hu'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  rw [this, hp]; ring

theorem action_knob (B : ℝ → V4) (B' : ℝ → V4) (φ φ' : ℝ → ℝ) (ν : V4) (K : ℝ)
    (hB : ∀ s, HasDerivAt B (B' s) s) (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (hBc : Continuous B) (hB'c : Continuous B') (hφc : Continuous φ) (hφ'c : Continuous φ')
    (hBp : B 1 = B 0) (hφp : φ 1 = φ 0) :
    OMA.S_mo_297150.action (fun s => B s + (K * φ s) • ν) = OMA.S_mo_297150.action B + K * ∫ s in (0:ℝ)..1, φ s * ω ν (B' s) := by
  have dB : ∀ i s, deriv (fun u => B u i) s = B' s i := fun i s => (comp_hasDerivAt (hB s) i).deriv
  have dG : ∀ (i : Fin 4) s, deriv (fun u => (B u + (K * φ u) • ν) i) s = B' s i + K * φ' s * ν i := by
    intro i s
    have := ((comp_hasDerivAt (hB s) i).add (((hφ s).const_mul K).mul_const (ν i)))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact this.deriv
  unfold OMA.S_mo_297150.action
  simp only [dB, dG]
  have cB : ∀ i, Continuous (fun s => B s i) := fun i => (continuous_apply i).comp hBc
  have cB' : ∀ i, Continuous (fun s => B' s i) := fun i => (continuous_apply i).comp hB'c
  -- by parts pieces
  have p1 : ∀ i : Fin 4, ∫ s in (0:ℝ)..1, B s i * φ' s = - ∫ s in (0:ℝ)..1, B' s i * φ s := by
    intro i
    exact ibp_periodic (fun s => comp_hasDerivAt (hB s) i) hφ (cB' i) hφ'c (by rw [hBp, hφp])
  have p2 : ∫ s in (0:ℝ)..1, φ s * φ' s = 0 := by
    have := ibp_periodic hφ hφ hφ'c hφ'c (by rw [hφp])
    have h2 : ∫ s in (0:ℝ)..1, φ' s * φ s = ∫ s in (0:ℝ)..1, φ s * φ' s := by
      congr 1; funext s; ring
    linarith
  have e : (fun s => (B s + (K * φ s) • ν) 0 * (B' s 2 + K * φ' s * ν 2) +
      (B s + (K * φ s) • ν) 1 * (B' s 3 + K * φ' s * ν 3)) =
      fun s => (B s 0 * B' s 2 + B s 1 * B' s 3) + K * (φ s * (ν 0 * B' s 2 + ν 1 * B' s 3))
        + K * ν 2 * (B s 0 * φ' s) + K * ν 3 * (B s 1 * φ' s)
        + K * K * (ν 0 * ν 2 + ν 1 * ν 3) * (φ s * φ' s) := by
    funext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  have i1 : IntervalIntegrable (fun s => B s 0 * B' s 2 + B s 1 * B' s 3) volume 0 1 :=
    (((cB 0).mul (cB' 2)).add ((cB 1).mul (cB' 3))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => K * (φ s * (ν 0 * B' s 2 + ν 1 * B' s 3))) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i3 : IntervalIntegrable (fun s => K * ν 2 * (B s 0 * φ' s)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i4 : IntervalIntegrable (fun s => K * ν 3 * (B s 1 * φ' s)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i5 : IntervalIntegrable (fun s => K * K * (ν 0 * ν 2 + ν 1 * ν 3) * (φ s * φ' s)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  simp only [intervalIntegral.integral_const_mul, p1, p2]
  have i6 : IntervalIntegrable (fun s => φ s * (ν 0 * B' s 2 + ν 1 * B' s 3)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i7 : IntervalIntegrable (fun s => B' s 0 * φ s) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i8 : IntervalIntegrable (fun s => B' s 1 * φ s) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have e2 : (fun s => φ s * ω ν (B' s)) = fun s => φ s * (ν 0 * B' s 2 + ν 1 * B' s 3)
      - ν 2 * (B' s 0 * φ s) - ν 3 * (B' s 1 * φ s) := by
    funext s; simp only [ω]; ring
  rw [e2, intervalIntegral.integral_sub (i6.sub (i7.const_mul _)) (i8.const_mul _),
    intervalIntegral.integral_sub i6 (i7.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  ring



def nsq (a : V4) : ℝ := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2
def dot (a b : V4) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3
def Qf (c ν z : V4) : ℝ := nsq (z - c) * nsq ν - dot (z - c) ν ^ 2

theorem Qf_eq (c ν z : V4) : Qf c ν z =
    ((z - c) 0 * ν 1 - (z - c) 1 * ν 0) ^ 2 + ((z - c) 0 * ν 2 - (z - c) 2 * ν 0) ^ 2 +
    ((z - c) 0 * ν 3 - (z - c) 3 * ν 0) ^ 2 + ((z - c) 1 * ν 2 - (z - c) 2 * ν 1) ^ 2 +
    ((z - c) 1 * ν 3 - (z - c) 3 * ν 1) ^ 2 + ((z - c) 2 * ν 3 - (z - c) 3 * ν 2) ^ 2 := by
  simp only [Qf, nsq, dot]; ring

theorem Qf_nonneg (c ν z : V4) : 0 ≤ Qf c ν z := by rw [Qf_eq]; positivity

theorem Qf_add (c ν z : V4) (l : ℝ) : Qf c ν (z + l • ν) = Qf c ν z := by
  simp only [Qf, nsq, dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem Qf_zero (c ν z : V4) (hν : nsq ν ≠ 0) (h : Qf c ν z = 0) :
    z - c = (dot (z - c) ν / nsq ν) • ν := by
  rw [Qf_eq] at h
  set a := z - c
  have h01 : a 0 * ν 1 - a 1 * ν 0 = 0 := by nlinarith [sq_nonneg (a 0 * ν 1 - a 1 * ν 0), sq_nonneg (a 0 * ν 2 - a 2 * ν 0), sq_nonneg (a 0 * ν 3 - a 3 * ν 0), sq_nonneg (a 1 * ν 2 - a 2 * ν 1), sq_nonneg (a 1 * ν 3 - a 3 * ν 1), sq_nonneg (a 2 * ν 3 - a 3 * ν 2)]
  have h02 : a 0 * ν 2 - a 2 * ν 0 = 0 := by nlinarith [sq_nonneg (a 0 * ν 1 - a 1 * ν 0), sq_nonneg (a 0 * ν 2 - a 2 * ν 0), sq_nonneg (a 0 * ν 3 - a 3 * ν 0), sq_nonneg (a 1 * ν 2 - a 2 * ν 1), sq_nonneg (a 1 * ν 3 - a 3 * ν 1), sq_nonneg (a 2 * ν 3 - a 3 * ν 2)]
  have h03 : a 0 * ν 3 - a 3 * ν 0 = 0 := by nlinarith [sq_nonneg (a 0 * ν 1 - a 1 * ν 0), sq_nonneg (a 0 * ν 2 - a 2 * ν 0), sq_nonneg (a 0 * ν 3 - a 3 * ν 0), sq_nonneg (a 1 * ν 2 - a 2 * ν 1), sq_nonneg (a 1 * ν 3 - a 3 * ν 1), sq_nonneg (a 2 * ν 3 - a 3 * ν 2)]
  have h12 : a 1 * ν 2 - a 2 * ν 1 = 0 := by nlinarith [sq_nonneg (a 0 * ν 1 - a 1 * ν 0), sq_nonneg (a 0 * ν 2 - a 2 * ν 0), sq_nonneg (a 0 * ν 3 - a 3 * ν 0), sq_nonneg (a 1 * ν 2 - a 2 * ν 1), sq_nonneg (a 1 * ν 3 - a 3 * ν 1), sq_nonneg (a 2 * ν 3 - a 3 * ν 2)]
  have h13 : a 1 * ν 3 - a 3 * ν 1 = 0 := by nlinarith [sq_nonneg (a 0 * ν 1 - a 1 * ν 0), sq_nonneg (a 0 * ν 2 - a 2 * ν 0), sq_nonneg (a 0 * ν 3 - a 3 * ν 0), sq_nonneg (a 1 * ν 2 - a 2 * ν 1), sq_nonneg (a 1 * ν 3 - a 3 * ν 1), sq_nonneg (a 2 * ν 3 - a 3 * ν 2)]
  have h23 : a 2 * ν 3 - a 3 * ν 2 = 0 := by nlinarith [sq_nonneg (a 0 * ν 1 - a 1 * ν 0), sq_nonneg (a 0 * ν 2 - a 2 * ν 0), sq_nonneg (a 0 * ν 3 - a 3 * ν 0), sq_nonneg (a 1 * ν 2 - a 2 * ν 1), sq_nonneg (a 1 * ν 3 - a 3 * ν 1), sq_nonneg (a 2 * ν 3 - a 3 * ν 2)]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hν]
  simp only [nsq, dot] at hν ⊢
  fin_cases i <;> simp
  · linear_combination (ν 1 * h01 + ν 2 * h02 + ν 3 * h03)
  · linear_combination (-ν 0 * h01 + ν 2 * h12 + ν 3 * h13)
  · linear_combination (-ν 0 * h02 - ν 1 * h12 + ν 3 * h23)
  · linear_combination (-ν 0 * h03 - ν 1 * h13 - ν 2 * h23)

theorem Qf_hasDerivAt (c ν : V4) {b : ℝ → V4} {b' : V4} {s : ℝ} (hb : HasDerivAt b b' s) :
    HasDerivAt (fun s => Qf c ν (b s))
      (2 * nsq ν * dot (b s - c) b' - 2 * dot (b s - c) ν * dot b' ν) s := by
  have hi : ∀ i : Fin 4, HasDerivAt (fun s => b s i - c i) (b' i) s := fun i =>
    ((hasDerivAt_pi.1 hb) i).sub_const (c i)
  have := ((((((hi 0).pow 2).add ((hi 1).pow 2)).add ((hi 2).pow 2)).add ((hi 3).pow 2)).mul_const
    (nsq ν)).sub (((((((hi 0).mul_const (ν 0)).add ((hi 1).mul_const (ν 1))).add
    ((hi 2).mul_const (ν 2))).add ((hi 3).mul_const (ν 3))).pow 2))
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [nsq, dot, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.mul_apply]; ring
  · simp only [Qf, nsq, dot, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.mul_apply]

theorem integral_pos_of_nonneg_pos0 (ψ : ℝ → ℝ) (hc : Continuous ψ)
    (h0 : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ ψ s) (hp : 0 < ψ 0) : 0 < ∫ s in (0:ℝ)..1, ψ s := by
  obtain ⟨η, hη, hηb⟩ : ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, abs s < η → 0 < ψ s := by
    have := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) (ψ 0) hp
    obtain ⟨η, hη, h⟩ := this
    refine ⟨η, hη, fun s hs => ?_⟩
    have := h (by simpa [Real.dist_eq] using hs)
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1; linarith
  set e := min (η / 2) 1 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_right _ _
  have heη : e < η := by have := min_le_left (η / 2) 1; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 e)
    (hc.intervalIntegrable e 1)]
  have p1 : 0 < ∫ s in (0:ℝ)..e, ψ s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) _ he0
    intro x hx; apply hηb; rw [abs_of_pos hx.1]; linarith [hx.2]
  have p2 : 0 ≤ ∫ s in e..1, ψ s := by
    apply intervalIntegral.integral_nonneg he1
    intro x hx; exact h0 x ⟨by linarith [hx.1], hx.2⟩
  linarith

end OMA.Aux297

namespace OMA.Aux297
open OMA.S_mo_297150

theorem cd_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → ℝ → E}
    (h : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => G p.1 p.2)) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s => G t s) := h.comp (contDiff_const.prodMk contDiff_id)

theorem cont_slice' {G : ℝ → ℝ → V4} (h : Continuous (fun p : ℝ × ℝ => G p.1 p.2)) (t : ℝ) :
    Continuous (fun s => G t s) := h.comp (continuous_const.prodMk continuous_id)

theorem cont_slice {G : ℝ → ℝ → ℝ} (h : Continuous (fun p : ℝ × ℝ => G p.1 p.2)) (t : ℝ) :
    Continuous (fun s => G t s) := h.comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 1000000 in
theorem solution_main : ∀ γ₁ γ₂ : ℝ → Fin 4 → ℝ, IsLoop γ₁ → IsLoop γ₂ → action γ₁ = action γ₂ →
    ∃ Γ : ℝ → ℝ → Fin 4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Γ p.1 p.2) ∧
      Γ 0 = γ₁ ∧ Γ 1 = γ₂ ∧ ∀ t ∈ Icc (0 : ℝ) 1, IsLoop (Γ t) ∧ action (Γ t) = action γ₁ := by
  intro γ₁ γ₂ h₁ h₂ hA
  obtain ⟨c₁, p₁, i₁, n₁⟩ := h₁
  obtain ⟨c₂, p₂, i₂, n₂⟩ := h₂
  have cd₁ : ContDiff ℝ (⊤ : ℕ∞) (deriv γ₁) := (contDiff_infty_iff_deriv.1 c₁).2
  have cd₂ : ContDiff ℝ (⊤ : ℕ∞) (deriv γ₂) := (contDiff_infty_iff_deriv.1 c₂).2
  have HD₁ : ∀ s, HasDerivAt γ₁ (deriv γ₁ s) s := fun s =>
    (c₁.differentiable (by simp) s).hasDerivAt
  have HD₂ : ∀ s, HasDerivAt γ₂ (deriv γ₂ s) s := fun s =>
    (c₂.differentiable (by simp) s).hasDerivAt
  have pd₁ : ∀ s, deriv γ₁ (s + 1) = deriv γ₁ s := by
    intro s
    rw [← deriv_comp_add_const]
    congr 1; funext x; exact p₁ x
  have pd₂ : ∀ s, deriv γ₂ (s + 1) = deriv γ₂ s := by
    intro s
    rw [← deriv_comp_add_const]
    congr 1; funext x; exact p₂ x
  -- generic choice of v w
  obtain ⟨vw, hvw⟩ : (({p : V4 × V4 | ∃ t ∈ Ioo (0:ℝ) 1, ∃ s ∈ Ico (0:ℝ) 1, ∃ s' ∈ Ico (0:ℝ) 1,
      s ≠ s' ∧ Bf γ₁ γ₂ p.1 p.2 t s = Bf γ₁ γ₂ p.1 p.2 t s'} ∪
      {p : V4 × V4 | ∃ t ∈ Ioo (0:ℝ) 1, ∃ s : ℝ, Bd (deriv γ₁) (deriv γ₂) p.1 p.2 t s = 0})ᶜ).Nonempty := by
    have hn := measure_union_null (gen_inj γ₁ γ₂ (c₁.differentiable (by simp))
      (c₂.differentiable (by simp))) (gen_imm (deriv γ₁) (deriv γ₂) (cd₁.differentiable (by simp))
      (cd₂.differentiable (by simp)))
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    rw [hne] at hn
    exact (NeZero.ne (volume : Measure (V4 × V4))) (Measure.measure_univ_eq_zero.1 hn)
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_and] at hvw
  obtain ⟨hvw1, hvw2⟩ := hvw
  set v := vw.1
  set w := vw.2
  set B : ℝ → ℝ → V4 := Bf γ₁ γ₂ v w with hBdef
  set Bd' : ℝ → ℝ → V4 := Bd (deriv γ₁) (deriv γ₂) v w with hBd'def
  have hBc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => B p.1 p.2) := by
    simp only [hBdef, Bf]; fun_prop
  have hBdc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Bd' p.1 p.2) := by
    simp only [hBd'def, Bd]; fun_prop
  have hBder : ∀ t s, HasDerivAt (B t) (Bd' t s) s := by
    intro t s
    have hc : HasDerivAt (fun s => cos (2 * π * s)) (-sin (2 * π * s) * (2 * π)) s := by
      have := ((hasDerivAt_id s).const_mul (2 * π)).cos
      simpa [mul_comm] using this
    have hs : HasDerivAt (fun s => sin (2 * π * s)) (cos (2 * π * s) * (2 * π)) s := by
      have := ((hasDerivAt_id s).const_mul (2 * π)).sin
      simpa [mul_comm] using this
    have := (((HD₁ s).const_smul (1 - t)).add ((HD₂ s).const_smul t)).add
      (((hc.smul_const v).add (hs.smul_const w)).const_smul (t * (1 - t)))
    refine this.congr_deriv ?_
    simp only [hBd'def, Bd]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]; ring
  have hB0 : B 0 = γ₁ := by funext s; simp [hBdef, Bf]
  have hB1 : B 1 = γ₂ := by funext s; simp [hBdef, Bf]
  have e2 : ∀ s : ℝ, 2 * π * (s + 1) = 2 * π * s + 2 * π := fun s => by ring
  have hBp : ∀ t s, B t (s + 1) = B t s := by
    intro t s; simp only [hBdef, Bf, e2, cos_add_two_pi, sin_add_two_pi, p₁, p₂]
  have hBdp : ∀ t s, Bd' t (s + 1) = Bd' t s := by
    intro t s; simp only [hBd'def, Bd, e2, cos_add_two_pi, sin_add_two_pi, pd₁, pd₂]
  have hinj : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Ico (0:ℝ) 1, ∀ s' ∈ Ico (0:ℝ) 1, B t s = B t s' → s = s' := by
    intro t ht s hs s' hs' heq
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; rw [hB0] at heq; exact i₁ s hs s' hs' heq
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1; rw [hB1] at heq; exact i₂ s hs s' hs' heq
    by_contra hne
    have := hvw1 t ⟨h0, h1⟩ s hs s' hs'
    tauto
  have himm : ∀ t ∈ Icc (0:ℝ) 1, ∀ s, Bd' t s ≠ 0 := by
    intro t ht s
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; simpa [hBd'def, Bd] using n₁ s
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1; simpa [hBd'def, Bd] using n₂ s
    exact hvw2 t ⟨h0, h1⟩ s
  have hBcont : Continuous (fun p : ℝ × ℝ => B p.1 p.2) := hBc.continuous
  have hBdcont : Continuous (fun p : ℝ × ℝ => Bd' p.1 p.2) := hBdc.continuous
  have hgc : Continuous (fun t => Bd' t 0) :=
    hBdcont.comp (continuous_id.prodMk continuous_const)
  -- the vector field J
  let Jm : V4 → V4 := fun a => ![a 2, a 3, -a 0, -a 1]
  have hJ : ∀ a b, ω (Jm a + b) a = nsq a + ω b a := by
    intro a b; simp [Jm, ω, nsq]; ring
  have hnsq : ∀ a : V4, a ≠ 0 → 0 < nsq a := by
    intro a ha
    have : ∃ i, a i ≠ 0 := by
      by_contra h; apply ha; funext i; by_contra hi; exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := this
    have hp := pow_pos (abs_pos.2 hi) 2
    simp only [nsq]
    fin_cases i <;> simp at hp <;> positivity
  -- lower bound on nsq g and upper bound on ‖g‖
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (f := fun t => nsq (Bd' t 0)) (by
      apply Continuous.continuousOn
      simp only [nsq]; fun_prop)
  have hm : 0 < nsq (Bd' t₀ 0) := hnsq _ (himm t₀ ht₀ 0)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hgc.continuousOn
  set ρ := nsq (Bd' t₀ 0) / (8 * (|M| + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hmulb : ∀ a b x y : ℝ, |a| ≤ x → |b| ≤ y → -(x * y) ≤ a * b := by
    intro a b x y ha hb
    have := neg_abs_le (a * b)
    rw [abs_mul] at this
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hball : ∀ u : V4, ‖u‖ < ρ → ∀ t ∈ Icc (0:ℝ) 1, 0 < ω (Jm (Bd' t 0) + u) (Bd' t 0) := by
    intro u hu t ht
    rw [hJ]
    have hg : ∀ j, |Bd' t 0 j| ≤ |M| + 1 := fun j =>
      ((norm_le_pi_norm (Bd' t 0) j).trans ((hM t ht).trans (le_abs_self M))).trans (by linarith)
    have hu' : ∀ j, |u j| ≤ ρ := fun j => (norm_le_pi_norm u j).trans hu.le
    have h0 := hmulb _ _ _ _ (hu' 0) (hg 2)
    have h1 := hmulb _ _ _ _ (hu' 1) (hg 3)
    have h2 := hmulb _ _ _ _ (hu' 2) (hg 0)
    have h3 := hmulb _ _ _ _ (hu' 3) (hg 1)
    have h0' := hmulb (-u 2) (Bd' t 0 0) ρ (|M| + 1) (by rw [abs_neg]; exact hu' 2) (hg 0)
    have h1' := hmulb (-u 3) (Bd' t 0 1) ρ (|M| + 1) (by rw [abs_neg]; exact hu' 3) (hg 1)
    have hmt := hmin ht
    simp only [Set.mem_setOf_eq] at hmt
    have hρM : ρ * (|M| + 1) * 8 = nsq (Bd' t₀ 0) := by
      rw [hρ]; field_simp
    simp only [ω]
    have e : u 0 * Bd' t 0 2 + u 1 * Bd' t 0 3 - u 2 * Bd' t 0 0 - u 3 * Bd' t 0 1 =
      u 0 * Bd' t 0 2 + u 1 * Bd' t 0 3 + (-u 2) * Bd' t 0 0 + (-u 3) * Bd' t 0 1 := by ring
    rw [e]
    have : nsq (Bd' t₀ 0) ≤ nsq (Bd' t 0) := hmt
    nlinarith
  -- choose u
  obtain ⟨u, hu1, hu2⟩ : ∃ u : V4, ‖u‖ < ρ ∧ u ∉ {u : V4 | ∃ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Ioo (0:ℝ) 1,
      ∃ l : ℝ, (fun t s => B t s - B t 0) t s = l • ((fun t => Jm (Bd' t 0)) t + u)} := by
    have hnull := gen_u0 (fun t s => B t s - B t 0) (fun t => Jm (Bd' t 0))
      (by
        have : Differentiable ℝ (fun p : ℝ × ℝ => B p.1 p.2) := hBc.differentiable (by simp)
        have h2 : Differentiable ℝ (fun p : ℝ × ℝ => B p.1 0) :=
          this.comp (differentiable_fst.prodMk (differentiable_const _))
        exact this.sub h2)
      (by
        have : Differentiable ℝ (fun t => Bd' t 0) :=
          (hBdc.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const _))
        simp only [Jm]
        rw [differentiable_pi]; intro i
        fin_cases i <;> simp <;> fun_prop)
      (by
        intro t ht s hs h
        have := hinj t ht s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, zero_lt_one⟩ (sub_eq_zero.1 h)
        linarith [hs.1])
    have hpos : volume (Metric.ball (0:V4) ρ \ {u : V4 | ∃ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Ioo (0:ℝ) 1,
      ∃ l : ℝ, (fun t s => B t s - B t 0) t s = l • ((fun t => Jm (Bd' t 0)) t + u)}) ≠ 0 := by
      rw [measure_diff_null hnull]; exact (Metric.measure_ball_pos volume _ hρ0).ne'
    obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hpos
    exact ⟨u, by simpa using hu.1, hu.2⟩
  set ν : ℝ → V4 := fun t => Jm (Bd' t 0) + u with hνdef
  have hνω : ∀ t ∈ Icc (0:ℝ) 1, 0 < ω (ν t) (Bd' t 0) := hball u hu1
  have hνn : ∀ t ∈ Icc (0:ℝ) 1, nsq (ν t) ≠ 0 := by
    intro t ht h
    have h0 : ν t = 0 := by
      simp only [nsq] at h
      funext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (ν t 0), sq_nonneg (ν t 1),
        sq_nonneg (ν t 2), sq_nonneg (ν t 3)]
    have := hνω t ht; rw [h0] at this; simp [ω] at this
  have hline : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) 1, ∀ l : ℝ, B t s - B t 0 ≠ l • ν t := by
    intro t ht s hs l h
    exact hu2 ⟨t, ht, s, hs, l, h⟩
  have hνc : ContDiff ℝ (⊤ : ℕ∞) ν := by
    have : ContDiff ℝ (⊤ : ℕ∞) (fun t => Bd' t 0) :=
      hBdc.comp (contDiff_id.prodMk contDiff_const)
    simp only [hνdef, Jm]
    apply ContDiff.add _ contDiff_const
    rw [contDiff_pi]; intro i
    fin_cases i <;> simp
    · exact (contDiff_apply ℝ ℝ (2 : Fin 4)).comp this
    · exact (contDiff_apply ℝ ℝ (3 : Fin 4)).comp this
    · exact ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp this).neg
    · exact ((contDiff_apply ℝ ℝ (1 : Fin 4)).comp this).neg
  set F : ℝ → ℝ → ℝ := fun t s => ω (ν t) (Bd' t s) with hFdef
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => ν p.1) := hνc.continuous.comp continuous_fst
    simp only [hFdef, ω]
    fun_prop
  -- δ
  obtain ⟨t₁, ht₁, hmin1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (f := fun t => F t 0) (hFc.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hm1 : 0 < F t₁ 0 := hνω t₁ ht₁
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)).uniformContinuousOn_of_continuous
      hFc.continuousOn) (F t₁ 0) hm1
  set δ := min δ₀ (1/2) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1/2 := min_le_right _ _
  have hδ : ∀ t ∈ Icc (0:ℝ) 1, ∀ s : ℝ, |s| < δ → 0 < F t s := by
    intro t ht s hs
    have hs1 : |s| < δ₀ := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : |s| < 1/2 := lt_of_lt_of_le hs hδ1
    have := hδ₀' (t, s) ⟨ht, by constructor <;> linarith [abs_lt.1 hs2]⟩ (t, 0)
      ⟨ht, by constructor <;> norm_num⟩ (by
        rw [Prod.dist_eq]; simp [Real.dist_eq]; exact hs1)
    rw [Real.dist_eq] at this
    have h1 := hmin1 ht
    simp only [Set.mem_setOf_eq] at h1
    have := (abs_lt.1 this).1
    simp only at this h1
    linarith
  have hFnear : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, s ∉ Icc δ (1 - δ) → 0 < F t s := by
    intro t ht s hs hn
    simp only [Set.mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · exact hδ t ht s (by rw [abs_of_nonneg hs.1]; exact h)
    · have : F t s = F t (s - 1) := by
        simp only [hFdef]; congr 1; rw [← hBdp t (s - 1)]; ring_nf
      rw [this]; apply hδ t ht; rw [abs_of_nonpos (by linarith [hs.2])]; linarith
  -- ε
  have hQc : Continuous (fun p : ℝ × ℝ => Qf (B p.1 0) (ν p.1) (B p.1 p.2)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => ν p.1) := hνc.continuous.comp continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ => B p.1 0) :=
      hBcont.comp (continuous_fst.prodMk continuous_const)
    simp only [Qf, nsq, dot]
    fun_prop
  obtain ⟨p₀, hp₀, hmin2⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0:ℝ) 1 ×ˢ Icc δ (1 - δ))).exists_isMinOn
    ⟨(0, δ), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by linarith⟩⟩⟩ hQc.continuousOn
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = Qf (B p₀.1 0) (ν p₀.1) (B p₀.1 p₀.2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hεdef]
    rcases (Qf_nonneg (B p₀.1 0) (ν p₀.1) (B p₀.1 p₀.2)).lt_or_eq with h | h
    · exact h
    exfalso
    have := Qf_zero _ _ _ (hνn p₀.1 hp₀.1) h.symm
    exact hline p₀.1 hp₀.1 p₀.2 ⟨by linarith [hp₀.2.1], by linarith [hp₀.2.2]⟩ _ this
  have hε : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc δ (1 - δ), ε ≤ Qf (B t 0) (ν t) (B t s) := by
    intro t ht s hs
    rw [hεdef]
    exact (isMinOn_iff.1 hmin2) (t, s) ⟨ht, hs⟩
  -- the knob
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ → ℝ, h = fun x => smoothTransition ((ε - x) / ε) := ⟨_, rfl⟩
  have hhsm : ContDiff ℝ (⊤ : ℕ∞) h := by
    rw [hhdef]
    exact smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)
  obtain ⟨fq, hfqdef⟩ : ∃ fq : ℝ → V4 → ℝ, fq = fun t z => h (Qf (B t 0) (ν t) z) := ⟨_, rfl⟩
  have hQsm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Qf (B p.1 0) (ν p.1) (B p.1 p.2)) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ν p.1) := hνc.comp contDiff_fst
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => B p.1 0) :=
      hBc.comp (contDiff_fst.prodMk contDiff_const)
    simp only [Qf, nsq, dot]
    fun_prop
  have hφsm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => fq p.1 (B p.1 p.2)) := by
    rw [hfqdef]; exact hhsm.comp hQsm
  have hFsm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ν p.1) := hνc.comp contDiff_fst
    simp only [hFdef, ω]
    fun_prop
  obtain ⟨rr, hrrdef⟩ : ∃ rr : ℝ → ℝ, rr = fun t => ∫ s in (0:ℝ)..1, fq t (B t s) * F t s := ⟨_, rfl⟩
  obtain ⟨aa, haadef⟩ : ∃ aa : ℝ → ℝ,
    aa = fun t => ∫ s in (0:ℝ)..1, (B t s 0 * Bd' t s 2 + B t s 1 * Bd' t s 3) := ⟨_, rfl⟩
  have haa : ∀ t, action (B t) = aa t := by
    intro t
    rw [haadef]; simp only [action]
    congr 1; funext s
    rw [(comp_hasDerivAt (hBder t s) 2).deriv, (comp_hasDerivAt (hBder t s) 3).deriv]
  have hrrsm : ContDiff ℝ (⊤ : ℕ∞) rr := hrrdef ▸ contDiff_pint (fun t s => fq t (B t s) * F t s) (hφsm.mul hFsm)
  have haasm : ContDiff ℝ (⊤ : ℕ∞) aa := by
    rw [haadef]
    apply contDiff_pint (fun t s => B t s 0 * Bd' t s 2 + B t s 1 * Bd' t s 3)
    have := hBc; have := hBdc
    fun_prop
  have hrr : ∀ t ∈ Icc (0:ℝ) 1, 0 < rr t := by
    intro t ht
    rw [hrrdef]
    apply integral_pos_of_nonneg_pos0
    · exact (cont_slice (G := fun t s => fq t (B t s)) hφsm.continuous t).mul
        (cont_slice (G := F) hFc t)
    · intro x hx
      by_cases hxm : x ∈ Icc δ (1 - δ)
      · have hq := hε t ht x hxm
        have : h (Qf (B t 0) (ν t) (B t x)) = 0 := by
          rw [hhdef]; apply smoothTransition.zero_of_nonpos
          apply div_nonpos_of_nonpos_of_nonneg <;> linarith
        simp only [hfqdef, this, zero_mul, le_refl]
      · rw [hfqdef, hhdef]
        exact mul_nonneg (smoothTransition.nonneg _) (hFnear t ht x hx hxm).le
    · have hq : Qf (B t 0) (ν t) (B t 0) = 0 := by rw [Qf, sub_self]; simp [nsq, dot]
      have : h (Qf (B t 0) (ν t) (B t 0)) = 1 := by
        rw [hq, hhdef]; apply smoothTransition.one_of_one_le
        rw [sub_zero, div_self hε0.ne']
      simp only [hfqdef, this, one_mul]
      exact hνω t ht
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ → ℝ, σ = fun t => (1 - cos (π * t)) / 2 := ⟨_, rfl⟩
  have hσ : ∀ t, σ t ∈ Icc (0:ℝ) 1 := by
    intro t; rw [hσdef]
    constructor <;> linarith [neg_one_le_cos (π * t), cos_le_one (π * t)]
  have hσsm : ContDiff ℝ (⊤ : ℕ∞) σ := by rw [hσdef]; fun_prop
  have hσ0 : σ 0 = 0 := by simp [hσdef]
  have hσ1 : σ 1 = 1 := by simp [hσdef]
  set A := action γ₁ with hAdef
  obtain ⟨kk, hkkdef⟩ : ∃ kk : ℝ → ℝ, kk = fun t => (A - aa (σ t)) / rr (σ t) := ⟨_, rfl⟩
  have hkksm : ContDiff ℝ (⊤ : ℕ∞) kk := hkkdef ▸
    (contDiff_const.sub (haasm.comp hσsm)).div (hrrsm.comp hσsm) (fun t => (hrr _ (hσ t)).ne')
  have hkk0 : kk 0 = 0 := by
    rw [hkkdef]; simp only [hσ0, ← haa, hB0, hAdef, sub_self, zero_div]
  have hkk1 : kk 1 = 0 := by
    rw [hkkdef]; simp only [hσ1, ← haa, hB1]; simp [hA]
  refine ⟨fun t s => B (σ t) s + (kk t * fq (σ t) (B (σ t) s)) • ν (σ t), ?_, ?_, ?_, ?_⟩
  · have e1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (σ p.1, p.2)) :=
      (hσsm.comp contDiff_fst).prodMk contDiff_snd
    exact (hBc.comp e1).add (((hkksm.comp contDiff_fst).mul (hφsm.comp e1)).smul
      (hνc.comp (hσsm.comp contDiff_fst)))
  · funext s; simp [hσ0, hkk0, hB0]
  · funext s; simp [hσ1, hkk1, hB1]
  intro t _
  show IsLoop (fun s => B (σ t) s + (kk t * fq (σ t) (B (σ t) s)) • ν (σ t)) ∧
    action (fun s => B (σ t) s + (kk t * fq (σ t) (B (σ t) s)) • ν (σ t)) = A
  have hT := hσ t
  have hkt : kk t = (A - aa (σ t)) / rr (σ t) := by rw [hkkdef]
  generalize σ t = T at hT hkt ⊢
  generalize kk t = K at hkt ⊢
  have hrT := hrr T hT
  have hBT : ContDiff ℝ (⊤ : ℕ∞) (fun s => B T s) := cd_slice (G := B) hBc T
  have hφT : ContDiff ℝ (⊤ : ℕ∞) (fun s => fq T (B T s)) :=
    cd_slice (G := fun t s => fq t (B t s)) hφsm T
  have hφd : ∀ s, HasDerivAt (fun s => fq T (B T s)) (deriv (fun s => fq T (B T s)) s) s :=
    fun s => (hφT.differentiable (by simp) s).hasDerivAt
  have hφ'c : Continuous (deriv (fun s => fq T (B T s))) := hφT.continuous_deriv (by simp)
  have hBdT : Continuous (fun s => Bd' T s) := cont_slice' (G := Bd') hBdcont T
  have hφp : ∀ s, fq T (B T (s + 1)) = fq T (B T s) := fun s => by rw [hBp]
  -- derivative of φ vanishes in the ν direction
  have hφ0 : ∀ s, ∀ c : ℝ, Bd' T s = c • ν T → deriv (fun s => fq T (B T s)) s = 0 := by
    intro s c hc
    have hq := Qf_hasDerivAt (B T 0) (ν T) (hBder T s)
    have hh : HasDerivAt h (deriv h (Qf (B T 0) (ν T) (B T s))) (Qf (B T 0) (ν T) (B T s)) :=
      (hhsm.differentiable (by simp) _).hasDerivAt
    have := hh.comp s hq
    have e : (fun s => fq T (B T s)) = h ∘ fun s => Qf (B T 0) (ν T) (B T s) := by
      rw [hfqdef]; rfl
    rw [e, this.deriv, hc]
    simp only [dot, nsq, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hBT.add ((contDiff_const.mul hφT).smul contDiff_const)
  · intro s; simp only [hBp, hφp]
  · intro s hs s' hs' heq
    simp only at heq
    have e1 : B T s = B T s' + (K * fq T (B T s') - K * fq T (B T s)) • ν T := by
      rw [sub_smul, ← add_sub_assoc, ← heq, add_sub_cancel_right]
    have e2 : fq T (B T s) = fq T (B T s') := by
      rw [e1, hfqdef]; simp only [Qf_add]
    rw [e2] at heq
    exact hinj T hT s hs s' hs' (add_right_cancel heq)
  · intro s hd
    have hD : HasDerivAt (fun s => B T s + (K * fq T (B T s)) • ν T)
        (Bd' T s + (K * deriv (fun s => fq T (B T s)) s) • ν T) s :=
      ((hBder T s).add (((hφd s).const_mul K).smul_const (ν T)))
    rw [hD.deriv] at hd
    have hc : Bd' T s = (-(K * deriv (fun s => fq T (B T s)) s)) • ν T := by
      rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hd
    have := hφ0 s _ hc
    rw [this, mul_zero, neg_zero, zero_smul] at hc
    exact himm T hT s hc
  · have hk := action_knob (B T) (Bd' T) (fun s => fq T (B T s)) (deriv (fun s => fq T (B T s)))
      (ν T) K (hBder T) hφd hBT.continuous hBdT hφT.continuous hφ'c
      (by simpa using hBp T 0) (by simpa using hφp 0)
    rw [hk, haa]
    have : ∫ s in (0:ℝ)..1, fq T (B T s) * ω (ν T) (Bd' T s) = rr T := by rw [hrrdef]
    rw [this, hkt]
    field_simp
    ring

end OMA.Aux297

theorem OMA.solution : type_of% @OMA.S_mo_297150.main := OMA.Aux297.solution_main
