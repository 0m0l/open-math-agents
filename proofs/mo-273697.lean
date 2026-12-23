import OMAStatements.S_mo_273697

open OMA.S_mo_273697
open PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273697.main) := by
  rintro ⟨F, hc, h0, h1, hs⟩
  let g := F (1 / 2)
  have hg : constantCoeff g = 0 := hc _ (by norm_num)
  have hcomp : g.subst g = shiftedSine := by
    have h := hs (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, h1] at h
    exact h.symm
  have hf1 : coeff 1 shiftedSine = 0 := by
    norm_num [shiftedSine, PowerSeries.cos, PowerSeries.coeff_one]
  have hf2 : coeff 2 shiftedSine ≠ 0 := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    norm_num [shiftedSine, PowerSeries.cos, PowerSeries.coeff_one, hpi]
  have hlin : coeff 1 (g.subst g) = coeff 1 g * coeff 1 g := by
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero hg), finsum_eq_single _ 1]
    · simp [smul_eq_mul]
    · intro n hn
      rcases n with _ | n
      · simp [PowerSeries.coeff_one]
      · have hn' : n ≠ 0 := by omega
        simp [coeff_one_pow, hg, hn', smul_eq_mul]
  have hg1 : coeff 1 g = 0 := by
    rw [hcomp, hf1] at hlin
    exact (mul_eq_zero.mp hlin.symm).elim id id
  have hord : (2 : ℕ∞) ≤ g.order := by
    apply le_order
    intro i hi
    have hi' : i < 2 := by exact_mod_cast hi
    interval_cases i
    · simpa [coeff_zero_eq_constantCoeff] using hg
    · exact hg1
  have hlarge : (4 : ℕ∞) ≤ PowerSeries.order (g.subst g) := by
    rw [order_eq_order]
    have h := le_order_subst g (HasSubst.of_constantCoeff_zero hg) g
    rw [← order_eq_order] at h
    have hm : (2 : ℕ∞) * 2 ≤ g.order * g.order := mul_le_mul' hord hord
    have he : (2 : ℕ∞) * 2 = 4 := by rfl
    rw [he] at hm
    exact le_trans hm h
  apply hf2
  rw [← hcomp]
  exact coeff_of_lt_order 2 (lt_of_lt_of_le (by norm_num) hlarge)
