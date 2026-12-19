import OMAStatements.S_mo_21453
import Mathlib

open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_21453.main := by
  intro T hT
  let f : AddCircle T → ℂ := fun _ => 1
  let g : AddCircle T → ℂ := fun x => AddCircle.toCircle x
  have hf : Continuous f := continuous_const
  have hg : Continuous g := continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hg_ne (x : AddCircle T) : g x ≠ 0 := by
    have hn : ‖g x‖ = 1 := Circle.norm_coe _
    intro h
    simp [h] at hn
  refine ⟨f,g,hf,hg,?_ ,?_,?_,?_⟩
  · intro p
    exact ⟨hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  · intro h
    obtain ⟨x,hx⟩ := h.exists
    exact one_ne_zero hx
  · intro h
    obtain ⟨x,hx⟩ := h.exists
    exact hg_ne x hx
  · intro x
    let u : AddCircle T := ((T/2 : ℝ) : AddCircle T)
    have hT0 : T ≠ 0 := hT.out.ne'
    have hgu : g (-u) = -1 := by
      change (((AddCircle.toCircle (-((T/2 : ℝ) : AddCircle T))) : Circle) : ℂ) = -1
      rw [← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp,
        show 2 * Real.pi / T * (-(T/2)) = -Real.pi by field_simp <;> ring]
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    let F (t : AddCircle T) := g (x-t)
    have hshift : (fun t => F (t + u)) = fun t => -F t := by
      funext t
      have ht : x - (t+u) = (x-t)+(-u) := by abel
      dsimp [F]
      rw [ht]
      change ((AddCircle.toCircle ((x-t)+(-u)) : Circle) : ℂ) = -g (x-t)
      rw [AddCircle.toCircle_add, Circle.coe_mul]
      change g (x-t) * g (-u) = -g (x-t)
      simp [hgu]
    have hi := integral_add_right_eq_self (μ := (volume : Measure (AddCircle T))) F u
    rw [hshift, integral_neg] at hi
    change (∫ t, (1 : ℂ) * F t) = 0
    simp only [one_mul]
    linear_combination (-1/2 : ℂ) * hi
