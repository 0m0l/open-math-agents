import OMAStatements.S_mo_267828
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open OMA.S_mo_267828

namespace OMA.P_mo_267828

theorem convex_superlevel {E : Type} [AddCommGroup E] [Module ℝ E]
    {Ω : Set E} {K : E → ℝ} (hΩ : Convex ℝ Ω)
    (hpos : ∀ x ∈ Ω, 0 < K x)
    (hlog : ConcaveOn ℝ Ω (fun x => Real.log (K x))) (c : ℝ) :
    Convex ℝ {x ∈ Ω | c ≤ K x} := by
  by_cases hc : 0 < c
  · have heq : {x ∈ Ω | c ≤ K x} = {x ∈ Ω | Real.log c ≤ Real.log (K x)} := by
      ext x
      change (x ∈ Ω ∧ c ≤ K x) ↔ (x ∈ Ω ∧ Real.log c ≤ Real.log (K x))
      exact and_congr_right (fun hx => (Real.log_le_log_iff hc (hpos x hx)).symm)
    rw [heq]
    exact hlog.convex_ge _
  · have heq : {x ∈ Ω | c ≤ K x} = Ω := by
      ext x
      exact ⟨And.left, fun hx => ⟨hx, (le_of_not_gt hc).trans (hpos x hx).le⟩⟩
    rw [heq]
    exact hΩ

end OMA.P_mo_267828

open OMA.P_mo_267828

theorem OMA.solution : type_of% @OMA.S_mo_267828.main := by
  constructor
  · intro E _ _ Ω K hΩ hpos hlog c
    exact convex_superlevel hΩ hpos hlog c
  · intro E _ _ d t ht H
    let A : ℝ := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
    let q : E × E → ℝ := fun p => ‖p.1 - p.2‖ ^ 2
    have hA : 0 < A :=
      Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht) _
    have hpos (p : E × E) : 0 < H p :=
      mul_pos hA (Real.exp_pos _)
    have hnorm : ConvexOn ℝ (Set.univ : Set E) (fun x => ‖x‖ ^ 2) :=
      (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
    have hq : ConvexOn ℝ Set.univ q := by
      simpa only [q, Set.preimage_univ, Function.comp_def, LinearMap.sub_apply,
        LinearMap.fst_apply, LinearMap.snd_apply] using
        hnorm.comp_linearMap (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)
    have hscale : 0 ≤ (4 * t)⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) ht.le)
    have hlog : ConcaveOn ℝ Set.univ (fun p => Real.log (H p)) := by
      refine ((hq.neg.smul hscale).add_const (Real.log A)).congr ?_
      intro p _
      change (4 * t)⁻¹ * (-q p) + Real.log A = Real.log (A * Real.exp (-q p / (4 * t)))
      rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp, div_eq_mul_inv]
      ring
    have hj (c : ℝ) : Convex ℝ {p : E × E | c ≤ H p} := by
      simpa only [Set.mem_univ, true_and] using
        convex_superlevel convex_univ (fun p _ => hpos p) hlog c
    refine ⟨hlog, hj, ?_⟩
    intro y c
    exact (hj c).affine_preimage ((AffineMap.id ℝ E).prod (AffineMap.const ℝ E y))
