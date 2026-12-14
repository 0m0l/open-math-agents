import OMAStatements.S_mo_414620
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ _ φ hφ U _ _ hU
  constructor
  · intro H
    by_contra hk
    have hμ : OMA.S_mo_414620.InFamily μ φ U μ := by
      refine ⟨inferInstance, 1, one_pos, 0, hU, ?_⟩
      simp [OMA.S_mo_414620.exponentialTilt]
    have key : ∀ b : Fin k → ℝ, 0 < μ {a | id a = b} := by
      intro b
      obtain ⟨_, C, _, x, _, heq⟩ := H μ hμ 0 b
      have hmap : μ.map (fun y => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) y + b) = Measure.dirac b := by
        simp
      rw [hmap] at heq
      have h1 : (Measure.dirac b) {b} = 1 := by simp
      rw [heq, OMA.S_mo_414620.exponentialTilt, withDensity_apply _ (measurableSet_singleton b)] at h1
      have hset : {a : Fin k → ℝ | id a = b} = {b} := by ext a; simp
      rw [hset]
      by_contra h0
      have h0' : μ {b} = 0 := le_antisymm (not_lt.1 h0) zero_le
      rw [Measure.restrict_eq_zero.2 h0', lintegral_zero_measure] at h1
      exact zero_ne_one h1
    have hc := Measure.countable_meas_level_set_pos (μ := μ) (g := id) measurable_id
    have huniv : {t : Fin k → ℝ | 0 < μ {a | id a = t}} = Set.univ := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact key t
    rw [huniv, Set.countable_univ_iff] at hc
    have i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    have hinj : Function.Injective (fun r : ℝ => (fun _ : Fin k => r)) := by
      intro r s h
      exact congrFun h i0
    exact Cardinal.not_countable_real (Set.countable_univ_iff.2 (hinj.countable))
  · intro hk
    subst hk
    intro ν hν A b
    have hid : (fun x : Fin 0 → ℝ => A x + b) = id := funext fun x => Subsingleton.elim _ _
    rw [hid, Measure.map_id]
    exact hν
