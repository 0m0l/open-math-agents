import OMAStatements.S_mo_299087
import Mathlib

open OMA.S_mo_299087 in
theorem OMA.solution : type_of% @OMA.S_mo_299087.main := by
  let A : (ℂ × ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ := (Module.Basis.finTwoProd ℂ).det
  have hA : ∀ v w : ℂ × ℂ, A ![v, w] = v.1 * w.2 - v.2 * w.1 := by
    intro v w
    simp only [A, Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]
    simp; ring
  let ω0 : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ := A.mkContinuous 2 (by
    intro m
    have h := hA (m 0) (m 1)
    have hm : m = ![m 0, m 1] := by funext i; fin_cases i <;> rfl
    rw [hm, h, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : ‖(m 0).1‖ ≤ ‖m 0‖ := norm_fst_le _
    have h2 : ‖(m 0).2‖ ≤ ‖m 0‖ := norm_snd_le _
    have h3 : ‖(m 1).1‖ ≤ ‖m 1‖ := norm_fst_le _
    have h4 : ‖(m 1).2‖ ≤ ‖m 1‖ := norm_snd_le _
    calc ‖(m 0).1 * (m 1).2 - (m 0).2 * (m 1).1‖
        ≤ ‖(m 0).1 * (m 1).2‖ + ‖(m 0).2 * (m 1).1‖ := norm_sub_le _ _
      _ = ‖(m 0).1‖ * ‖(m 1).2‖ + ‖(m 0).2‖ * ‖(m 1).1‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖m 0‖ * ‖m 1‖ + ‖m 0‖ * ‖m 1‖ := by
          gcongr
      _ = 2 * (‖m 0‖ * ‖m 1‖) := by ring)
  have hω0 : ∀ v w : ℂ × ℂ, ω0 ![v, w] = v.1 * w.2 - v.2 * w.1 := by
    intro v w
    exact hA v w
  refine ⟨Metric.isOpen_ball.prod Metric.isOpen_ball, ⟨(0, 0), by simp [X, disk]⟩, fun _ => ω0,
    fun p v w => hω0 v w, differentiable_const _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    ext v
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  · intro p v h
    have e1 := h (0, 1)
    have e2 := h (1, 0)
    rw [hω0] at e1 e2
    simp at e1 e2
    exact Prod.ext e1 e2
  · intro a ha
    ext ⟨x, y⟩
    simp only [X, Set.mem_prod, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hy⟩, rfl⟩
      exact ⟨y, hy, rfl, rfl⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨⟨ha, hz⟩, rfl⟩
  · intro a z
    exact (hasFDerivAt_const a z).prodMk (hasFDerivAt_id z)
  · intro p
    exact hasFDerivAt_fst
  · intro p _ v
    constructor
    · intro h
      have e1 := h (0, 1) rfl
      rw [hω0] at e1
      simpa using e1
    · intro h w hw
      rw [hω0, h, hw]; ring
  · intro f hf hr z
    have hb : Bornology.IsBounded (Set.range f) :=
      (Metric.isBounded_ball.prod Metric.isBounded_ball).subset hr
    exact hf.apply_eq_apply_of_bounded hb z 0
