import OMAStatements.S_mo_236043
import Mathlib
-- Credit: @pankajarm

theorem OMA.add236043 {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m)))
    (y z : EuclideanSpace ℝ (Fin m)) (hy : y ∈ OMA.S_mo_236043.dualCone C)
    (hz : z ∈ OMA.S_mo_236043.dualCone C) : y + z ∈ OMA.S_mo_236043.dualCone C := by
  intro x hx
  rw [inner_add_right]
  exact add_nonneg (hy x hx) (hz x hx)

theorem OMA.smul236043 {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ OMA.S_mo_236043.dualCone C) (r : ℝ) (hr : 0 ≤ r) :
    r • y ∈ OMA.S_mo_236043.dualCone C := by
  intro x hx
  rw [inner_smul_right]
  exact mul_nonneg hr (hy x hx)

theorem OMA.zero236043 {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m))) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ OMA.S_mo_236043.dualCone C := by
  intro x _
  rw [inner_zero_right]

theorem OMA.solution : type_of% @OMA.S_mo_236043.main := by
  intro m C
  refine ⟨?_, ?_, OMA.zero236043 C, fun y hy r hr => OMA.smul236043 C y hy r hr,
    fun y hy z hz => OMA.add236043 C y z hy hz, ?_⟩
  · have : OMA.S_mo_236043.dualCone C =
        ⋂ x ∈ C, {y : EuclideanSpace ℝ (Fin m) | 0 ≤ inner ℝ x y} := by
      ext y
      simp [OMA.S_mo_236043.dualCone]
    rw [this]
    refine isClosed_biInter fun x _ => ?_
    exact isClosed_le continuous_const (continuous_const.inner continuous_id)
  · intro y hy z hz a b ha hb _
    exact OMA.add236043 C _ _ (OMA.smul236043 C y hy a ha) (OMA.smul236043 C z hz b hb)
  · refine ⟨{ carrier := {a | WithLp.toLp 2 (fun i : Fin m => (a i : ℝ)) ∈
        OMA.S_mo_236043.dualCone C}
              zero_mem' := by
                change WithLp.toLp 2 (fun i : Fin m => ((0 : Fin m → ℤ) i : ℝ)) ∈
                  OMA.S_mo_236043.dualCone C
                have h0 : (fun i : Fin m => ((0 : Fin m → ℤ) i : ℝ)) = 0 := by
                  funext i; simp
                rw [h0, WithLp.toLp_zero]
                exact OMA.zero236043 C
              add_mem' := by
                intro a b ha hb
                change WithLp.toLp 2 (fun i : Fin m => ((a + b) i : ℝ)) ∈
                  OMA.S_mo_236043.dualCone C
                have hab : (fun i : Fin m => ((a + b) i : ℝ)) =
                    (fun i : Fin m => (a i : ℝ)) + (fun i : Fin m => (b i : ℝ)) := by
                  funext i; simp
                rw [hab, WithLp.toLp_add]
                exact OMA.add236043 C _ _ ha hb }, fun a => Iff.rfl⟩
