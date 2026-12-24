import OMAStatements.S_mo_423743
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423743.main := by
  intro K I _ hs a b A B
  constructor
  · intro h u v hu hv hAB
    obtain ⟨y, hy⟩ := hs u
    obtain ⟨z, hz⟩ := hs v
    obtain ⟨x, hx⟩ := hs (-(a*u + b*v))
    have hx0 : x = 0 := by
      rw [hu, hv] at hx
      simp at hx
      exact hx
    have := h x y z (by rw [hx, hy, hz]; ring) hx0
      (by
        have : (a*y)^2 = 0 := by
          have : (a*y)^2 = a*(a*u) := by rw [← hy]; ring
          rw [this, hu, mul_zero]
        exact pow_eq_zero_iff two_ne_zero |>.1 this)
      (by
        have : (b*z)^2 = 0 := by
          have : (b*z)^2 = b*(b*v) := by rw [← hz]; ring
          rw [this, hv, mul_zero]
        exact pow_eq_zero_iff two_ne_zero |>.1 this)
      (by intro i; rw [hy, hz]; exact hAB i)
    rw [← hy, ← hz, this.2.1, this.2.2]
    simp
  · intro h x y z _ hx hy hz hAB
    have := h (y^2) (z^2) (by rw [pow_two, ← mul_assoc, hy, zero_mul])
      (by rw [pow_two, ← mul_assoc, hz, zero_mul]) hAB
    exact ⟨hx, pow_eq_zero_iff two_ne_zero |>.1 this.1, pow_eq_zero_iff two_ne_zero |>.1 this.2⟩
