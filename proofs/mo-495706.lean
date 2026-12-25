import OMAStatements.S_mo_495706

open OMA.S_mo_495706

theorem OMA.solution : type_of% @OMA.S_mo_495706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n lam R p g d hn hp _ hd hg ht
    subst d
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : 0 < (n : ℝ) := by linarith
    have hden : 0 < 4 * ((n : ℝ) - 1) := by linarith
    have ht' : lam * p ≤ g * (n : ℝ) := by
      apply (div_le_iff₀ hn₀).mp
      rw [div_mul_eq_mul_div, one_mul] at ht
      exact ht
    have hg' := mul_le_mul_of_nonneg_right hg hn₀.le
    have hgap : 0 ≤ ((4 * ((n : ℝ) - 1)) * lam - (n : ℝ) * R) * p := by
      nlinarith only [ht', hg']
    have hbound : (n : ℝ) * R ≤ lam * (4 * ((n : ℝ) - 1)) := by
      have hh := (mul_nonneg_iff_of_pos_right hp).mp hgap
      linarith
    rw [div_mul_eq_mul_div]
    refine ⟨(div_le_iff₀ hden).mpr hbound, ?_⟩
    intro he
    have he' := (eq_div_iff hden.ne').mp he
    have hz := congrArg (fun x : ℝ => x * p) he'
    have hg_eq : g + R / 4 * p = lam * p := by
      have hh : (g + R / 4 * p) * (n : ℝ) = (lam * p) * (n : ℝ) := by
        nlinarith only [ht', hg', hz]
      exact (mul_right_cancel₀ hn₀.ne' hh)
    refine ⟨?_, hg_eq⟩
    rw [div_mul_eq_mul_div, eq_div_iff hn₀.ne']
    nlinarith only [ht', hg', hz]
  · intro m R hm hR
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm₀ : 0 < (m : ℝ) := by linarith
    have hd : 0 < 2 * (m : ℝ) - 1 := by linarith
    have hd' : 0 < 4 * (2 * (m : ℝ) - 1) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · apply (div_le_div_iff₀ hd hm₀).mpr
      exact mul_le_mul_of_nonneg_left (by linarith) hR.le
    · intro hm₂
      have hm₂' : (2 : ℝ) ≤ m := by exact_mod_cast hm₂
      apply (div_lt_div_iff₀ hd hm₀).mpr
      exact mul_lt_mul_of_pos_left (by linarith) hR
    · rw [div_mul_eq_mul_div, div_lt_div_iff₀ hd' hm₀]
      rw [show 2 * (m : ℝ) * R * (m : ℝ) = ((m : ℝ) ^ 2) * (2 * R) by ring,
        show R * (4 * (2 * (m : ℝ) - 1)) = (4 * (m : ℝ) - 2) * (2 * R) by ring]
      exact mul_lt_mul_iff_left₀ (show 0 < 2 * R by positivity)
  · intro x y z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, Complex.I_sq] <;>
      push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring
