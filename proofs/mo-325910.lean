import OMAStatements.S_mo_325910
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace OMA.P325910
open OMA.S_mo_325910

theorem sinh_convex : StrictConvexOn ℝ (Set.Ici 0) Real.sinh := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) Real.continuous_sinh.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
    Real.deriv_sinh, Real.deriv_cosh]
  exact Real.sinh_pos_iff.mpr hx

theorem sinh_div_strict (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    Real.sinh x / x < Real.sinh y / y := by
  have := sinh_convex.secant_strict_mono (a := 0) (x := x) (y := y) (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr (hx.trans hxy).le) hx.ne' (hx.trans hxy).ne' hxy
  simpa using this

theorem md_pos (K t : ℝ) (hK : K ≤ 0) (ht : 0 < t) : 0 < modelDensity K t := by
  unfold modelDensity
  split_ifs with h
  · exact ht
  · have ha : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (by
      rcases hK.lt_or_eq with h' | h'
      · linarith
      · exact absurd h' h)
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos ha ht)) ha

theorem md_strict (K₁ K₂ t : ℝ) (h12 : K₁ < K₂) (h2 : K₂ ≤ 0) (ht : 0 < t) :
    modelDensity K₂ t < modelDensity K₁ t := by
  have hK1 : K₁ ≠ 0 := by intro h; linarith
  have ha1 : 0 < Real.sqrt (-K₁) := Real.sqrt_pos.mpr (by linarith)
  unfold modelDensity
  rw [if_neg hK1]
  split_ifs with hK2
  · rw [lt_div_iff₀ ha1, mul_comm]
    exact Real.self_lt_sinh_iff.mpr (mul_pos ha1 ht)
  · have hK2' : K₂ < 0 := lt_of_le_of_ne h2 hK2
    have ha2 : 0 < Real.sqrt (-K₂) := Real.sqrt_pos.mpr (by linarith)
    have h21 : Real.sqrt (-K₂) < Real.sqrt (-K₁) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have := sinh_div_strict (Real.sqrt (-K₂) * t) (Real.sqrt (-K₁) * t) (mul_pos ha2 ht)
      (mul_lt_mul_of_pos_right h21 ht)
    have e : ∀ a : ℝ, 0 < a → Real.sinh (a * t) / a = t * (Real.sinh (a * t) / (a * t)) := by
      intro a ha; field_simp
    rw [e _ ha1, e _ ha2]
    exact mul_lt_mul_of_pos_left this ht

theorem md_cont (K : ℝ) (m : ℕ) : Continuous fun t => (modelDensity K t) ^ m := by
  unfold modelDensity
  split_ifs
  · fun_prop
  · fun_prop

theorem dir_strict (n : ℕ) (K₁ K₂ r : ℝ) (hn : 2 ≤ n) (h12 : K₁ < K₂) (h2 : K₂ ≤ 0)
    (hr : 0 < r) : dirVol n K₂ r < dirVol n K₁ r := by
  unfold dirVol
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hr
    (md_cont K₂ _).continuousOn (md_cont K₁ _).continuousOn
  · intro x hx
    exact pow_le_pow_left₀ (md_pos K₂ x h2 hx.1).le (md_strict K₁ K₂ x h12 h2 hx.1).le _
  · refine ⟨r, Set.right_mem_Icc.mpr hr.le, ?_⟩
    exact pow_lt_pow_left₀ (md_strict K₁ K₂ r h12 h2 hr) (md_pos K₂ r h2 hr).le (by omega)

end OMA.P325910

open OMA.S_mo_325910 OMA.P325910 in
theorem OMA.solution : type_of% @OMA.S_mo_325910.main := by
  refine ⟨md_strict, dir_strict, ?_, ?_⟩
  · intro S _ μ _ n K_min r K hn hr hK hint hpos
    set c := dirVol n K_min r
    have hle : ∀ u, dirVol n (K u) r ≤ c := by
      intro u
      rcases (hK u).1.lt_or_eq with h | h
      · exact (dir_strict n K_min (K u) r hn h (hK u).2 hr).le
      · rw [← h]
    have hsupp : Function.support (fun u => c - dirVol n (K u) r) = {u | K_min < K u} := by
      ext u
      simp only [Function.mem_support, Set.mem_setOf_eq, ne_eq, sub_eq_zero]
      constructor
      · intro h
        rcases (hK u).1.lt_or_eq with h' | h'
        · exact h'
        · exact absurd (by rw [← h']) h
      · intro h e
        have := dir_strict n K_min (K u) r hn h (hK u).2 hr
        rw [← e] at this
        exact lt_irrefl _ this
    have hi : Integrable (fun u => c - dirVol n (K u) r) μ := (integrable_const c).sub hint
    have hp := (integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun u => sub_nonneg.mpr (hle u)) hi).mpr (by rw [hsupp]; exact hpos)
    rw [integral_sub (integrable_const c) hint, integral_const] at hp
    simp only [smul_eq_mul, Measure.real] at hp
    linarith
  · intro X₁ X₂ _ _ _ _ μ₁ μ₂ _ _ p₁ p₂ r
    have hsub : {x : X₁ × X₂ | Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) < r} ⊆
        Metric.ball p₁ r ×ˢ Metric.ball p₂ r := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      simp only [Set.mem_prod, Metric.mem_ball]
      constructor
      · calc dist x.1 p₁ = Real.sqrt (dist x.1 p₁ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
          _ ≤ Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist x.2 p₂)])
          _ < r := hx
      · calc dist x.2 p₂ = Real.sqrt (dist x.2 p₂ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
          _ ≤ Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist x.1 p₁)])
          _ < r := hx
    exact ⟨hsub, (measure_mono hsub).trans_eq (Measure.prod_prod _ _)⟩
