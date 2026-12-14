import OMAStatements.S_mo_457054
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Inv

-- Problem: A few questions on Feller processes (MathOverflow 457054)
-- Credit: @yhay81
-- For ẋ = -x³, u = X² satisfies u' = -2u², so 1/u grows like 2t and X(t)² ≤ 1/(2t) for every
-- initial point; hence f = 1/(1+y²) ∈ C₀ gives P_t f ≥ 1/(1+1/(2t)) everywhere.

namespace OMA.P457054

theorem bound (X : ℝ → ℝ → ℝ)
    (hX : ∀ x t, 0 ≤ t → HasDerivWithinAt (X x) (-(X x t) ^ 3) (Set.Ici 0) t)
    (x t : ℝ) (ht : 0 < t) : X x t * X x t ≤ 1 / (2 * t) := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => X x s * X x s)
      (-(X x s) ^ 3 * X x s + X x s * -(X x s) ^ 3) (Set.Ici 0) s :=
    fun s hs => (hX x s hs).mul (hX x s hs)
  have hcont : ContinuousOn (fun s => X x s * X x s) (Set.Icc 0 t) := fun s hs =>
    (hd s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hda : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun s => X x s * X x s)
      (-(X x s) ^ 3 * X x s + X x s * -(X x s) ^ 3) s := fun s hs =>
    (hd s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have hanti : AntitoneOn (fun s => X x s * X x s) (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont
    · rw [interior_Icc]
      exact fun s hs => (hda s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hda s hs).deriv]
      nlinarith [pow_two_nonneg (X x s * X x s)]
  rcases (mul_self_nonneg (X x t)).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have hge : ∀ s ∈ Set.Icc 0 t, X x t * X x t ≤ X x s * X x s := fun s hs =>
    hanti hs ⟨ht.le, le_rfl⟩ hs.2
  have hne : ∀ s ∈ Set.Icc 0 t, X x s * X x s ≠ 0 := fun s hs =>
    (lt_of_lt_of_le hpos (hge s hs)).ne'
  have hcg : ContinuousOn (fun s => (X x s * X x s)⁻¹) (Set.Icc 0 t) :=
    hcont.inv₀ hne
  have hdg : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun s => (X x s * X x s)⁻¹)
      (-(-(X x s) ^ 3 * X x s + X x s * -(X x s) ^ 3) / (X x s * X x s) ^ 2) s :=
    fun s hs => (hda s hs).inv (hne s (Set.Ioo_subset_Icc_self hs))
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope _ _ ht hcg hdg
  have hXc : X x c ≠ 0 := by
    intro h; exact hne c (Set.Ioo_subset_Icc_self hc) (by rw [h]; ring)
  have h2 : -(-(X x c) ^ 3 * X x c + X x c * -(X x c) ^ 3) / (X x c * X x c) ^ 2 = 2 := by
    field_simp
    ring
  rw [h2, sub_zero, eq_div_iff ht.ne'] at hceq
  have h00 : 0 ≤ (X x 0 * X x 0)⁻¹ := inv_nonneg.2 (mul_self_nonneg _)
  have hinv : 2 * t ≤ (X x t * X x t)⁻¹ := by linarith
  calc X x t * X x t = 1 / (X x t * X x t)⁻¹ := by rw [one_div, inv_inv]
    _ ≤ 1 / (2 * t) := one_div_le_one_div_of_le (by positivity) hinv

end OMA.P457054

open OMA.P457054 in
theorem OMA.solution : type_of% @OMA.S_mo_457054.main := by
  intro X _ hX t ht
  refine ⟨fun y => (1 + y ^ 2)⁻¹, ?_, ?_, ?_⟩
  · exact Continuous.inv₀ (by fun_prop) (fun y => by positivity)
  · have h1 : Filter.Tendsto (fun y : ℝ => 1 + ‖y‖ ^ 2) (Filter.cocompact ℝ) Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1
        ((Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
          tendsto_norm_cocompact_atTop)
    have h2 : (fun y : ℝ => 1 + ‖y‖ ^ 2) = fun y => 1 + y ^ 2 := by
      funext y; rw [Real.norm_eq_abs, sq_abs]
    rw [h2] at h1
    exact tendsto_inv_atTop_zero.comp h1
  · intro h
    have hc : (0 : ℝ) < (1 + 1 / (2 * t))⁻¹ := by positivity
    obtain ⟨x, hx⟩ := (h.eventually (gt_mem_nhds hc)).exists
    have hb := bound X hX x t ht
    have : (1 + 1 / (2 * t))⁻¹ ≤ (1 + X x t ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    simp only at hx
    linarith
