import OMAStatements.S_mo_56223
import Mathlib

namespace OMA.P56223

open MeasureTheory SchwartzMap LineDeriv
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma aesm (μ : Measure E) (φ : 𝓢(E, ℝ)) (h : E) (t : ℝ) :
    AEStronglyMeasurable (fun x => φ (x + t • h)) μ :=
  (φ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable

lemma integ (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (φ : 𝓢(E, ℝ)) (h : E) (t : ℝ) :
    Integrable (fun x => f x * φ (x + t • h)) μ :=
  hf.mul_bdd (aesm μ φ h t) (Filter.Eventually.of_forall fun x => norm_le_seminorm ℝ φ _)

noncomputable def Tt (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (t : ℝ) :
    𝓢(E, ℝ) →L[ℝ] ℝ :=
  mkCLMtoNormedSpace (fun φ => ∫ x, f x * φ (x + t • h) ∂μ)
    (fun φ ψ => by
      simp only [add_apply, mul_add]
      exact integral_add (integ μ f hf φ h t) (integ μ f hf ψ h t))
    (fun c φ => by
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← integral_const_mul]; congr 1; ext x; ring)
    ⟨{(0, 0)}, ∫ x, ‖f x‖ ∂μ, integral_nonneg fun x => norm_nonneg _, fun φ => by
      simp only [Finset.sup_singleton, schwartzSeminormFamily_apply]
      calc ‖∫ x, f x * φ (x + t • h) ∂μ‖
          ≤ ∫ x, ‖f x‖ * SchwartzMap.seminorm ℝ 0 0 φ ∂μ := by
            refine norm_integral_le_of_norm_le (hf.norm.mul_const _)
              (Filter.Eventually.of_forall fun x => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_seminorm ℝ φ _) (norm_nonneg _)
        _ = (∫ x, ‖f x‖ ∂μ) * SchwartzMap.seminorm ℝ 0 0 φ := integral_mul_const _ _⟩

lemma Tt_apply (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (t : ℝ) (φ : 𝓢(E, ℝ)) :
    Tt μ f hf h t φ = ∫ x, f x * φ (x + t • h) ∂μ := rfl

lemma hasDeriv (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (φ : 𝓢(E, ℝ)) (t : ℝ) :
    HasDerivAt (fun s => Tt μ f hf h s φ) (Tt μ f hf h t (∂_{h} φ)) t := by
  simp only [Tt_apply]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := t)
    (s := Set.univ)
    (F := fun s x => f x * φ (x + s • h)) (F' := fun s x => f x * (∂_{h} φ) (x + s • h))
    (bound := fun x => ‖f x‖ * SchwartzMap.seminorm ℝ 0 0 (∂_{h} φ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (integ μ f hf φ h s).aestronglyMeasurable)
    (integ μ f hf φ h t) (integ μ f hf (∂_{h} φ) h t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_seminorm ℝ _ _) (norm_nonneg _))
    (hf.norm.mul_const _)
    (Filter.Eventually.of_forall fun x s _ => by
      have h1 : HasDerivAt (fun s : ℝ => x + s • h) h s := by
        simpa using ((hasDerivAt_id s).smul_const h).const_add x
      have h2 := (φ.differentiableAt (x := x + s • h)).hasFDerivAt.comp_hasDerivAt s h1
      rw [lineDerivOp_apply_eq_fderiv]
      exact h2.const_mul (f x))
  exact key.2

lemma iter (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (k : ℕ) :
    ∀ φ : 𝓢(E, ℝ), iteratedDeriv k (fun s => Tt μ f hf h s φ) =
      fun t => Tt μ f hf h t ((fun ψ : 𝓢(E, ℝ) ↦ ∂_{h} ψ)^[k] φ) := by
  induction k with
  | zero => intro φ; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro φ
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [(hasDeriv μ f hf h _ t).deriv, Function.iterate_succ_apply']

lemma cd (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (φ : 𝓢(E, ℝ)) :
    ContDiff ℝ ∞ (fun t => Tt μ f hf h t φ) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [iter]
  exact fun t => (hasDeriv μ f hf h _ t).differentiableAt

end OMA.P56223

open OMA.P56223 MeasureTheory SchwartzMap LineDeriv in
theorem OMA.solution : type_of% @OMA.S_mo_56223.main := by
  intro E _ _ _ _ μ f hf h
  refine ⟨fun t => Tt μ f hf h t, fun t φ => rfl, fun φ => cd μ f hf h φ,
    fun φ k t => by rw [iter], ?_⟩
  intro φ n a b hab
  have hcd := cd μ f hf h φ
  have hT := taylor_integral_remainder (f := fun t => Tt μ f hf h t φ) (x₀ := a) (x := b) (n := n)
    (hcd.of_le (mod_cast le_top)).contDiffOn
  rw [taylor_within_apply] at hT
  have hU : UniqueDiffOn ℝ (Set.uIcc a b) := uniqueDiffOn_uIcc hab
  have hid : ∀ k, ∀ t ∈ Set.uIcc a b,
      iteratedDerivWithin k (fun t => Tt μ f hf h t φ) (Set.uIcc a b) t =
        Tt μ f hf h t ((fun ψ : 𝓢(E, ℝ) ↦ ∂_{h} ψ)^[k] φ) := by
    intro k t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hcd.contDiffAt.of_le (mod_cast le_top)) ht, iter]
  rw [Finset.sum_congr rfl (fun k _ => by rw [hid k a Set.left_mem_uIcc])] at hT
  rw [hT]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only
  rw [hid (n + 1) t ht]
