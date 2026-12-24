import OMAStatements.S_mo_271988

/-
Source: https://mathoverflow.net/questions/271988
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Proof: conjugation by geo t contracts horoPlus s to horoPlus (e^t s), which tends to the identity as t tends to minus infinity; since rho is isometric and geo t fixes v, the distance from rho(horoPlus s) v to v is constant along the conjugation and tends to zero. Symmetrically for horoMinus with t tending to plus infinity.
-/

open OMA.S_mo_271988
open Matrix

private theorem mautner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : SpecialLinearGroup (Fin 2) ℝ →* (H ≃ₗᵢ[ℂ] H))
    (hc : ∀ v : H, Continuous fun g => ρ g v) (v : H)
    (a : ℝ → SpecialLinearGroup (Fin 2) ℝ) (ha : ∀ t, ρ (a t) v = v)
    (w : ℝ → SpecialLinearGroup (Fin 2) ℝ) (hw : Continuous w) (hw0 : w 0 = 1)
    (s : ℝ) (φ : ℝ → ℝ) (l : Filter ℝ) [l.NeBot] (hφ : Filter.Tendsto φ l (nhds 0))
    (hconj : ∀ t, w (φ t) * a t = a t * w s) : ρ (w s) v = v := by
  have h1 : ∀ t, ρ (w (φ t)) v = ρ (a t) (ρ (w s) v) := by
    intro t
    calc ρ (w (φ t)) v = ρ (w (φ t)) (ρ (a t) v) := by rw [ha t]
      _ = (ρ (w (φ t)) * ρ (a t)) v := rfl
      _ = (ρ (a t) * ρ (w s)) v := by rw [← map_mul, ← map_mul, hconj t]
      _ = ρ (a t) (ρ (w s) v) := rfl
  have h2 : ∀ t, ‖ρ (w (φ t)) v - v‖ = ‖ρ (w s) v - v‖ := by
    intro t
    calc ‖ρ (w (φ t)) v - v‖ = ‖ρ (a t) (ρ (w s) v) - ρ (a t) v‖ := by rw [h1 t, ha t]
      _ = ‖ρ (a t) (ρ (w s) v - v)‖ := by rw [map_sub]
      _ = ‖ρ (w s) v - v‖ := LinearIsometryEquiv.norm_map _ _
  have hcont : Continuous fun x : ℝ => ‖ρ (w x) v - v‖ :=
    (((hc v).comp hw).sub continuous_const).norm
  have h3 : Filter.Tendsto (fun t => ‖ρ (w (φ t)) v - v‖) l (nhds ‖ρ (w 0) v - v‖) :=
    (hcont.tendsto 0).comp hφ
  have h5 : Filter.Tendsto (fun _ : ℝ => ‖ρ (w s) v - v‖) l (nhds ‖ρ (w 0) v - v‖) :=
    h3.congr h2
  have h6 := tendsto_nhds_unique h5 tendsto_const_nhds
  rw [hw0, map_one] at h6
  have h7 : ‖ρ (w s) v - v‖ = 0 := by
    rw [← h6]
    simp
  exact sub_eq_zero.mp (norm_eq_zero.mp h7)

theorem OMA.solution : type_of% @OMA.S_mo_271988.main := by
  intro H _ _ ρ hc v hv s
  have e2 : ∀ t : ℝ, Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    intro t
    rw [← Real.exp_add]
    simp
  constructor
  · have hw : Continuous horoPlus := by
      unfold horoPlus
      apply Continuous.subtype_mk
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> try fun_prop
    have hw0 : horoPlus 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [horoPlus]
    refine mautner ρ hc v geo hv horoPlus hw hw0 s (fun t => Real.exp t * s) Filter.atBot
      (by simpa using Real.tendsto_exp_atBot.mul_const s) ?_
    intro t
    have e1 : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
      rw [← Real.exp_add]
      ring_nf
    apply Subtype.ext
    show (!![1, Real.exp t * s; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![Real.exp (t / 2), 0; 0, Real.exp (-(t / 2))] =
      !![Real.exp (t / 2), 0; 0, Real.exp (-(t / 2))] * !![1, s; 0, 1]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    have h01 : 1 * 0 + Real.exp t * s * Real.exp (-(t / 2)) = Real.exp (t / 2) * s + 0 * 1 := by
      rw [e1]
      linear_combination (Real.exp (t / 2) * s) * e2 t
    rw [h01]
    simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  · have hw : Continuous horoMinus := by
      unfold horoMinus
      apply Continuous.subtype_mk
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> try fun_prop
    have hw0 : horoMinus 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [horoMinus]
    refine mautner ρ hc v geo hv horoMinus hw hw0 s (fun t => Real.exp (-t) * s) Filter.atTop
      (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const s) ?_
    intro t
    have e1 : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]
      ring_nf
    apply Subtype.ext
    show (!![1, 0; Real.exp (-t) * s, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![Real.exp (t / 2), 0; 0, Real.exp (-(t / 2))] =
      !![Real.exp (t / 2), 0; 0, Real.exp (-(t / 2))] * !![1, 0; s, 1]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    have h10 : Real.exp (-t) * s * Real.exp (t / 2) + 1 * 0 =
        0 * 1 + Real.exp (-(t / 2)) * s := by
      rw [e1]
      linear_combination (Real.exp (-(t / 2)) * s) * e2 t
    rw [h10]
    simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
