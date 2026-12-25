import OMAStatements.S_mo_368571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368571.main := by
  refine ⟨?_, ?_⟩
  · intro q w₁ w₂ α β hq hα hβ
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_mul, hα, hβ, ← Real.rpow_add hq]
      congr 1; ring
    · rw [norm_div, hα, hβ, ← Real.rpow_sub hq]
      congr 1; ring
    · intro hw; subst hw
      rw [norm_div, hα, hβ, div_self (Real.rpow_pos_of_pos hq _).ne']
  · intro p hp a hnd
    let F : Polynomial ℤ_[p] :=
      Polynomial.X ^ 2 - Polynomial.C (a : ℤ_[p]) * Polynomial.X + Polynomial.C ((p : ℕ) : ℤ_[p])
    have hFa : F.eval (a : ℤ_[p]) = ((p : ℕ) : ℤ_[p]) := by
      simp [F]; ring
    have hFda : F.derivative.eval (a : ℤ_[p]) = (a : ℤ_[p]) := by
      simp [F, Polynomial.derivative_add, Polynomial.derivative_sub,
        ]; ring
    have ha_norm : ‖(a : ℤ_[p])‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _)
        (not_lt.mp (by rw [PadicInt.norm_int_lt_one_iff_dvd]; exact hnd))
    have hlt : ‖F.eval (a : ℤ_[p])‖ < ‖F.derivative.eval (a : ℤ_[p])‖ ^ 2 := by
      rw [hFa, hFda, PadicInt.norm_p, ha_norm, one_pow]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      exact inv_lt_one_of_one_lt₀ hp1
    obtain ⟨u, hu, hdist, _⟩ := hensels_lemma hlt
    have hu_eq : u ^ 2 - (a : ℤ_[p]) * u + (p : ℤ_[p]) = 0 := by
      simp [F] at hu; exact hu
    have hsub_lt : ‖u - (a : ℤ_[p])‖ < 1 := by
      have hda_eq : (Polynomial.aeval (a : ℤ_[p])) F.derivative = F.derivative.eval (a : ℤ_[p]) := by
        simp [F, Polynomial.derivative_add, Polynomial.derivative_sub]
      rw [hda_eq, hFda, ha_norm] at hdist
      exact hdist
    have hu_norm : ‖u‖ = 1 := by
      have hne_n : ‖u - (a : ℤ_[p])‖ ≠ ‖(a : ℤ_[p])‖ := by rw [ha_norm]; exact hsub_lt.ne
      have := PadicInt.norm_add_eq_max_of_ne hne_n
      rw [sub_add_cancel, ha_norm, max_eq_right hsub_lt.le] at this
      exact this
    exact ⟨u, hu_eq, hu_norm, PadicInt.isUnit_iff.mpr hu_norm⟩
