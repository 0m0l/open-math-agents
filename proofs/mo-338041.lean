import OMAStatements.S_mo_338041
import Mathlib

open OMA.S_mo_338041 Set Filter Topology
open scoped RealInnerProductSpace

private lemma second_nonpos {f : ℝ → ℝ} (hm : IsLocalMax f 0)
    (hc : ContinuousAt f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! h
  have hl := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm, hl] with t ht ht' using le_antisymm ht ht'
  have hz := he.deriv.deriv_eq
  rw [deriv_const', deriv_const] at hz
  exact h.ne' hz

private lemma curve_bound (c : ℝ → Space) (hc : ContDiffAt ℝ 2 c 0)
    (hm : IsLocalMax (fun t => ⟪c t, c t⟫) 0) (hv : ‖deriv c 0‖ = 1) :
    ⟪c 0, deriv c 0⟫ = 0 ∧ ⟪c 0, deriv (deriv c) 0⟫ ≤ -1 := by
  have h₁ := (hc.differentiableAt (by decide)).hasDerivAt
  have h₂ := ((hc.derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  have hd : deriv (fun t => ⟪c t, c t⟫) =ᶠ[𝓝 0]
      (fun t => ⟪c t, deriv c t⟫) + (fun t => ⟪deriv c t, c t⟫) := by
    filter_upwards [hc.eventually (by decide)] with t ht
    have d := (ht.differentiableAt (by decide)).hasDerivAt
    exact (d.inner ℝ d).deriv
  have hzero := hm.hasDerivAt_eq_zero (h₁.inner ℝ h₁)
  rw [real_inner_comm (c 0)] at hzero
  have hle := second_nonpos hm (h₁.inner ℝ h₁).continuousAt
  rw [hd.deriv_eq, ((h₁.inner ℝ h₂).add (h₂.inner ℝ h₁)).deriv,
    real_inner_self_eq_norm_sq, hv, real_inner_comm (c 0)] at hle
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_338041.main := by
  rintro ⟨s, hs, hcompact, hchart⟩
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn hs
    (show Continuous (fun x : Space => ⟪x, x⟫) from continuous_id.inner continuous_id).continuousOn
  obtain ⟨U, V, X, hU, h0, _, _, hX, _, him, hdiff, _, hu, hv, _, a, b, hab⟩ := hchart p hp
  have bound (g : ℝ → ℝ × ℝ) (hg : ContDiff ℝ 2 g) (hg0 : g 0 = (0, 0))
      (hunit : ‖deriv (X ∘ g) 0‖ = 1) :
      ⟪p, deriv (X ∘ g) 0⟫ = 0 ∧ ⟪p, deriv (deriv (X ∘ g)) 0⟫ ≤ -1 := by
    have hmem := hU.mem_nhds (hg0.symm ▸ h0 : g 0 ∈ U)
    have he : (X ∘ g) 0 = p := by rw [Function.comp_apply, hg0, hX]
    rw [← he]
    refine curve_bound _ ((hdiff.contDiffAt hmem).comp 0 hg.contDiffAt) ?_ hunit
    filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds hmem] with t ht
    have hi : (X ∘ g) t ∈ s ∩ V := him ▸ (show X (g t) ∈ X '' U from ⟨g t, ht, rfl⟩)
    change ⟪(X ∘ g) t, (X ∘ g) t⟫ ≤ ⟪(X ∘ g) 0, (X ∘ g) 0⟫
    rw [he]
    exact hmax hi.1
  have h₁ : ⟪p, deriv (firstCurve X) 0⟫ = 0 ∧
      ⟪p, deriv (deriv (firstCurve X)) 0⟫ ≤ -1 :=
    bound (fun t => (t, 0)) (by fun_prop) rfl hu
  have h₂ : ⟪p, deriv (secondCurve X) 0⟫ = 0 ∧
      ⟪p, deriv (deriv (secondCurve X)) 0⟫ ≤ -1 :=
    bound (fun t => (0, t)) (by fun_prop) rfl hv
  have hsum := congrArg (fun w => ⟪p, w⟫) hab
  simp only [inner_add_right, real_inner_smul_right, h₁.1, h₂.1, mul_zero, add_zero] at hsum
  linarith [h₁.2, h₂.2]
