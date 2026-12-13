import OMAStatements.S_mo_299087
import Mathlib

/-!
Take the constant form `ω (v, w) = v.1 * w.2 - v.2 * w.1`, built as the determinant of the
rows `(v.1, v.2)` and `(w.1, w.2)` and made continuous with the bound `2 * ‖v‖ * ‖w‖`. It is
differentiable and closed (a constant form has zero derivative), and nondegenerate (test
`w = (0, 1)` and `w = (1, 0)`). The fiber, derivative and kernel clauses are direct. The last
clause is Liouville's theorem, since the bidisk is bounded.
-/

theorem OMA.solution : type_of% @OMA.S_mo_299087.main := by
  let A : OMA.S_mo_299087.V [⋀^Fin 2]→ₗ[ℂ] ℂ :=
    AlternatingMap.compLinearMap Matrix.detRowAlternating (LinearEquiv.finTwoArrow ℂ ℂ).symm.toLinearMap
  have hA : ∀ m : Fin 2 → OMA.S_mo_299087.V, A m = (m 0).1 * (m 1).2 - (m 0).2 * (m 1).1 := by
    intro m
    exact Matrix.det_fin_two (fun i => (LinearEquiv.finTwoArrow ℂ ℂ).symm (m i))
  have hbound : ∀ m : Fin 2 → OMA.S_mo_299087.V, ‖A m‖ ≤ 2 * ∏ i, ‖m i‖ := by
    intro m
    rw [hA, Fin.prod_univ_two]
    calc ‖(m 0).1 * (m 1).2 - (m 0).2 * (m 1).1‖
        ≤ ‖(m 0).1 * (m 1).2‖ + ‖(m 0).2 * (m 1).1‖ := norm_sub_le _ _
      _ = ‖(m 0).1‖ * ‖(m 1).2‖ + ‖(m 0).2‖ * ‖(m 1).1‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖m 0‖ * ‖m 1‖ + ‖m 0‖ * ‖m 1‖ :=
          add_le_add (mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (norm_snd_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _))
      _ = 2 * (‖m 0‖ * ‖m 1‖) := by ring
  let ω0 : OMA.S_mo_299087.V [⋀^Fin 2]→L[ℂ] ℂ := A.mkContinuous 2 hbound
  have hω : ∀ v w : OMA.S_mo_299087.V, ω0 ![v, w] = v.1 * w.2 - v.2 * w.1 :=
    fun v w => hA ![v, w]
  have h4 : ∀ v : OMA.S_mo_299087.V, (∀ w, ω0 ![v, w] = 0) → v = 0 := by
    intro v h
    have h1 := h (0, 1)
    have h2 := h (1, 0)
    rw [hω] at h1 h2
    dsimp only at h1 h2
    exact Prod.ext (by rw [Prod.fst_zero]; linear_combination h1)
      (by rw [Prod.snd_zero]; linear_combination -h2)
  have h8 : ∀ v : OMA.S_mo_299087.V,
      (∀ w : OMA.S_mo_299087.V, w.1 = 0 → ω0 ![v, w] = 0) ↔ v.1 = 0 := by
    intro v
    constructor
    · intro h
      have h1 := h (0, 1) rfl
      rw [hω] at h1
      dsimp only at h1
      linear_combination h1
    · intro hv w hw
      rw [hω, hv, hw]
      ring
  have hXb : Bornology.IsBounded OMA.S_mo_299087.X :=
    Metric.isBounded_ball.prod Metric.isBounded_ball
  refine ⟨Metric.isOpen_ball.prod Metric.isOpen_ball,
    ⟨(0, 0), Metric.mem_ball_self one_pos, Metric.mem_ball_self one_pos⟩,
    fun _ => ω0, fun _ v w => hω v w, differentiable_const _, ?_, fun _ v h => h4 v h, ?_,
    fun a z => hasFDerivAt_prodMk_right a z, fun _ => hasFDerivAt_fst, fun _ _ v => h8 v, ?_⟩
  · intro p
    ext v
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp
  · intro a ha
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨_, hy⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨z, hz, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨ha, hz⟩, rfl⟩
  · intro f hf hrange z
    exact hf.apply_eq_apply_of_bounded (hXb.subset hrange) z 0
