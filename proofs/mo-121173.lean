import OMAStatements.S_mo_121173
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Order.Filter.AtTopBot.Field

namespace OMA.S_mo_121173

open Filter Set Topology

private theorem gradient_smul {n : ℕ} {f : E n → ℝ} (c : ℝ) :
    gradient (c • f) = c • gradient f := by
  funext x
  simp only [gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul]

private theorem stableSet_smul {n : ℕ} (f : E n → ℝ) (p : E n) {c : ℝ}
    (hc : 0 < c) : stableSet (c • f) p = stableSet f p := by
  have scaleForward {f : E n → ℝ} {a : ℝ} (ha : 0 < a) :
      stableSet f p ⊆ stableSet (a • f) p := by
    rintro x ⟨γ, hzero, hflow, hlimit⟩
    refine ⟨fun t => γ (a * t), by simpa using hzero, ?_, ?_⟩
    · intro t ht
      have hs : MapsTo (fun r : ℝ => a * r) (Ici 0) (Ici 0) :=
        fun r hr => mul_nonneg ha.le hr
      have hd : HasDerivWithinAt (fun r : ℝ => a * r) a (Ici 0) t := by
        simpa using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt (s := Ici 0)
      rw [gradient_smul]
      simpa only [Function.comp_def, Pi.smul_apply, smul_neg] using
        (hflow (a * t) (hs ht)).scomp t hd hs
    · exact hlimit.comp ((tendsto_const_mul_atTop_of_pos ha).2 tendsto_id)
  apply le_antisymm _ (scaleForward hc)
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using
    (scaleForward (f := c • f) (inv_pos.mpr hc))

private theorem eigenspace_smul {n : ℕ} (A : Module.End ℝ (E n)) {c : ℝ}
    (hc : c ≠ 0) (eigenvalue : ℝ) :
    (c • A).eigenspace (c * eigenvalue) = A.eigenspace eigenvalue := by
  ext v
  simp only [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, mul_smul]
  constructor
  · intro h
    simpa only [← smul_assoc, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc,
      one_mul, one_smul] using
      congrArg (fun w : E n => c⁻¹ • w) h
  · exact congrArg (fun w : E n => c • w)

private theorem index_of_eigenspace_scale {n : ℕ} {f g : E n → ℝ} (p : E n)
    {c : ℝ} (hc : 0 < c)
    (hspace : ∀ eigenvalue, (hessian g p).eigenspace (c * eigenvalue) = (hessian f p).eigenspace eigenvalue) :
    morseIndex g p = morseIndex f p := by
  have heq :
      (⨆ eigenvalue : {r : ℝ // r < 0}, (hessian g p).eigenspace (eigenvalue : ℝ)) =
      ⨆ eigenvalue : {r : ℝ // r < 0}, (hessian f p).eigenspace (eigenvalue : ℝ) := by
    apply le_antisymm
    · apply iSup_le
      intro eigenvalue
      let μ : {r : ℝ // r < 0} := ⟨(eigenvalue : ℝ) / c, div_neg_of_neg_of_pos eigenvalue.property hc⟩
      have hm : c * (μ : ℝ) = (eigenvalue : ℝ) := by
        simpa only [μ, mul_comm c] using div_mul_cancel₀ (eigenvalue : ℝ) hc.ne'
      rw [← hm, hspace]
      exact le_iSup (fun r : {r : ℝ // r < 0} => (hessian f p).eigenspace (r : ℝ)) μ
    · apply iSup_le
      intro eigenvalue
      let μ : {r : ℝ // r < 0} := ⟨c * (eigenvalue : ℝ), mul_neg_of_pos_of_neg hc eigenvalue.property⟩
      rw [← hspace]
      exact le_iSup (fun r : {r : ℝ // r < 0} => (hessian g p).eigenspace (r : ℝ)) μ
  exact congrArg (fun S : Submodule ℝ (E n) => Module.finrank ℝ S) heq

end OMA.S_mo_121173

open OMA.S_mo_121173 Filter Set Topology

/-- A sufficiently large positive scale multiplies every critical Hessian eigenvalue by
that scale and sends every original forward trajectory to the same trajectory at the
rescaled time. -/
theorem OMA.solution : type_of% @OMA.S_mo_121173.main := by
  intro n f hf hfinite hnondegenerate B hB
  let Λ : Set ℝ := ⋃ p ∈ criticalPoints f, {eigenvalue | (hessian f p).HasEigenvalue eigenvalue}
  have hΛ : Λ.Finite := hfinite.biUnion fun p _ => (hessian f p).finite_hasEigenvalue
  obtain ⟨b, hb⟩ := (hΛ.image (fun eigenvalue => B / |eigenvalue|)).bddAbove
  let c : ℝ := max 1 b
  have hc₁ : 1 ≤ c := le_max_left _ _
  have hc : 0 < c := zero_lt_one.trans_le hc₁
  let g : E n → ℝ := c • f
  have hg : gradient g = c • gradient f := gradient_smul c
  have hcrit : criticalPoints g = criticalPoints f := by
    ext p
    simp [criticalPoints, hg, hc.ne']
  have hhess (p : E n) : hessian g p = c • hessian f p := by
    simp only [hessian, hg, fderiv_const_smul_field, Pi.smul_apply,
      ContinuousLinearMap.toLinearMap_smul]
  have hspace : ∀ p eigenvalue, (hessian g p).eigenspace (c * eigenvalue) = (hessian f p).eigenspace eigenvalue := by
    intro p eigenvalue
    rw [hhess]
    exact eigenspace_smul _ hc.ne' eigenvalue
  refine ⟨g, c, hc₁, hf.const_smul c, hcrit, fun p => stableSet_smul f p hc,
    fun p => index_of_eigenspace_scale p hc (hspace p), hspace, ?_, ?_⟩
  · intro p hp eigenvalue heigenvalue
    have hp' : p ∈ criticalPoints f := hcrit ▸ hp
    let μ := eigenvalue / c
    have hscale : c * μ = eigenvalue := by
      simpa only [μ, mul_comm c] using div_mul_cancel₀ eigenvalue hc.ne'
    have hμ : (hessian f p).HasEigenvalue μ := by
      rw [Module.End.hasEigenvalue_iff, ← hspace p μ, hscale]
      exact heigenvalue
    have hμne : μ ≠ 0 := fun he => hnondegenerate p hp' (he ▸ hμ)
    have hμΛ : μ ∈ Λ := mem_iUnion₂.mpr ⟨p, hp', hμ⟩
    have hratio : B / |μ| ≤ c := (hb (mem_image_of_mem _ hμΛ)).trans (le_max_right _ _)
    calc
      B ≤ c * |μ| := (div_le_iff₀ (abs_pos.mpr hμne)).mp hratio
      _ = |eigenvalue| := by rw [← abs_of_pos hc, ← abs_mul, hscale]
  · intro x a ha hx
    rw [hg, Pi.smul_apply, inner_smul_right]
    exact hx.trans (le_mul_of_one_le_left (ha.trans hx) hc₁)
