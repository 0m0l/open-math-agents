import OMAStatements.S_mo_453148
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_453148.main := by
  intro H G _ _ _ _ D i f hi a ha hb
  have key (g : D → G) (h : ∀ x, f x = (1-a) • i x + a • g x) (x y : D) :
      ‖f x - f y‖ ^ 2 + ((1-a)/a) * ‖(i x - f x) - (i y - f y)‖ ^ 2 =
      (1-a) * ‖(x : H) - y‖ ^ 2 + a * ‖g x - g y‖ ^ 2 := by
    rw [show (i x - f x) - (i y - f y) = a • ((i x - i y) - (g x - g y)) by rw [h x, h y]; module,
        show f x - f y = (1-a) • (i x - i y) + a • (g x - g y) by rw [h x, h y]; module, ← hi x y]
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    field_simp
    ring
  constructor
  · rintro ⟨g, hg, h⟩ x y
    rw [key g h]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hg x y) 2]
  · intro h
    obtain ⟨g, hd⟩ : ∃ g : D → G, ∀ x, f x = (1-a) • i x + a • g x :=
      ⟨fun x => a⁻¹ • (f x - (1-a) • i x), fun x => by simp [smul_smul, ha.ne']⟩
    refine ⟨g, fun x y => (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_, hd⟩
    have := h x y
    rw [key g hd] at this
    nlinarith
