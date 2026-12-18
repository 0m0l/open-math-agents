import OMAReductions.R_mo_212234_R1

/-! mo-212234.R1.H3. In the statement the test fields satisfy `ContDiff ℝ ⊤ φ`, and in Mathlib
`(⊤ : WithTop ℕ∞) = ω`, so they are analytic. An analytic field on the connected space with
compact support vanishes near a far point and hence everywhere (identity theorem), so every
test set is `{0}` and both suprema are `0`. The conclusion then holds with `B = A = 0`.
The same fact makes every constant `C ≥ 0` admissible. -/

namespace MO212234H3
open OMA.S_mo_212234 MeasureTheory Set

/-- `ContDiff ℝ ⊤` is analyticity (`⊤ = ω`), so a compactly supported field vanishes. -/
theorem field_eq_zero {n : ℕ} (φ : Space n → Space n) (hφ : ContDiff ℝ ⊤ φ)
    (hc : HasCompactSupport φ) : φ = 0 := by
  have han : AnalyticOnNhd ℝ φ Set.univ := hφ.analyticOnNhd
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  by_cases hn : n = 0
  · subst hn
    funext x
    exact Subsingleton.elim _ _
  -- a point outside the closed ball of radius `R`
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let x₀ : Space n := EuclideanSpace.single i (|R| + 1)
  have hx₀ : x₀ ∉ tsupport φ := by
    intro hx
    have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖x₀‖ = |R| + 1 := by
      simp [x₀, abs_of_pos (by positivity : (0:ℝ) < |R| + 1)]
    have := le_abs_self R
    linarith
  have hev : φ =ᶠ[nhds x₀] 0 := notMem_tsupport_iff_eventuallyEq.mp hx₀
  funext x
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x₀) hev (Set.mem_univ x)

theorem testValues_eq {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ)
    (w : Space n → Space n) : testValues Ω u w = {0} := by
  ext z
  simp only [testValues, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨φ, hφ, hc, -, -, rfl⟩
    rw [field_eq_zero φ hφ hc]
    simp [divergence]
  · rintro rfl
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, fun _ => by simp, ?_⟩
    · simp
    · simp [divergence]

end MO212234H3

open OMA.S_mo_212234 MeasureTheory Set MO212234H3 in
theorem OMA.solution : OMA.R_mo_212234_R1.H3 := by
  intro _ u _ _ w _
  simp only [testValues_eq, csSup_singleton]
  have hU : 0 ≤ ∫ x in unitSquare, |u x| := integral_nonneg fun _ => abs_nonneg _
  have hK : 0 ≤ squareConstant := by unfold squareConstant; positivity
  refine ⟨0, 0, le_rfl, le_rfl, le_rfl, hU, ?_, by norm_num, by norm_num⟩
  nlinarith
