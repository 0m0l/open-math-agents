import OMAStatements.S_mo_351910
import Mathlib.Algebra.Ring.Int.Units

theorem OMA.solution : type_of% @OMA.S_mo_351910.main := by
  constructor
  · intro G A _ _ c ω _ hω
    constructor
    · intro g hg
      have h := hω g
      rw [hg] at h
      calc
        ω g ^ 2 = ω g * ω g := pow_two _
        _ = ω g * (ω g)⁻¹ := congrArg (fun x => ω g * x) h
        _ = 1 := mul_inv_cancel _
    · intro g
      rw [map_mul, hω, mul_inv_cancel]
  · refine ⟨ℤˣ, inferInstance, MonoidHom.id _, MonoidHom.id _, ?_, ?_, ?_⟩
    · intro g
      rfl
    · intro g
      change g = g⁻¹
      rcases Int.units_eq_one_or g with rfl | rfl
      · simp
      · decide
    · refine ⟨-1, rfl, ?_⟩
      decide
