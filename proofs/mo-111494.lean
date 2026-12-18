import OMAStatements.S_mo_111494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_111494.main := by
  have hcos : ∀ (y : ℝ) (n : ℤ), Real.cos (2 * Real.pi * (y + n)) = Real.cos (2 * Real.pi * y) := by
    intro y n
    rw [mul_add, show 2 * Real.pi * (n:ℝ) = n * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  have hsin : ∀ (y : ℝ) (n : ℤ), Real.sin (2 * Real.pi * (y + n)) = Real.sin (2 * Real.pi * y) := by
    intro y n
    rw [mul_add, show 2 * Real.pi * (n:ℝ) = n * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_111494.X; fun_prop
  · intro p m n
    simp only [OMA.S_mo_111494.X, hcos]
  · intro p h
    have := congrArg Prod.fst h
    simp only [OMA.S_mo_111494.X, Prod.fst_zero] at this
    linarith [Real.neg_one_le_cos (2 * Real.pi * p.2)]
  · intro p
    simp [OMA.S_mo_111494.X]
  · unfold OMA.S_mo_111494.H; fun_prop
  · intro p m n
    simp only [OMA.S_mo_111494.H, hsin]
  · intro p
    constructor
    · simp [OMA.S_mo_111494.X, OMA.S_mo_111494.H]
    · have hd : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * y) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * p.2)) p.2 := by
        have := (((hasDerivAt_id p.2).const_mul (2 * Real.pi)).sin).div_const (2 * Real.pi)
        refine this.congr_deriv ?_
        simp only [id, mul_one]
        field_simp
      simp only [OMA.S_mo_111494.X, OMA.S_mo_111494.H]
      rw [hd.deriv]
      ring
  · intro p
    simp [OMA.S_mo_111494.F]
  · intro p t
    simp only [OMA.S_mo_111494.F, OMA.S_mo_111494.X]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have := ((hasDerivAt_id t).mul_const (2 + Real.cos (2 * Real.pi * p.2))).const_add p.1
    simpa using this
  · rintro ⟨φ, v, hφ⟩
    have h1 := hφ (1/3) (0, 0)
    have h2 := hφ (1/3) (0, 1/2)
    have e1 : OMA.S_mo_111494.project (OMA.S_mo_111494.F (1/3) (0, 0)) =
        OMA.S_mo_111494.project (0, 0) := by
      simp only [OMA.S_mo_111494.project, OMA.S_mo_111494.F]
      norm_num
    rw [e1, left_eq_add] at h1
    rw [h1, add_zero] at h2
    have e2 := φ.injective h2
    simp only [OMA.S_mo_111494.project, OMA.S_mo_111494.F, Prod.mk.injEq] at e2
    have e3 := e2.1
    norm_num at e3
    have hc : Real.cos (2 * Real.pi * (1/2)) = -1 := by
      rw [show 2 * Real.pi * (1/2) = Real.pi by ring, Real.cos_pi]
    rw [hc] at e3
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 e3
    simp only [zsmul_eq_mul, mul_one] at hn
    have : (n:ℝ) * 3 = 1 := by linarith
    have hn' : n * 3 = 1 := by exact_mod_cast this
    omega
