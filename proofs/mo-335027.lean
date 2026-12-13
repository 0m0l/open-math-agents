import OMAStatements.S_mo_335027
import Mathlib

namespace OMA.MO335027

open scoped Matrix.Norms.L2Operator
open Real Complex

noncomputable def ω (n : ℕ) : ℂ := Complex.exp (2 * π * I / n)

theorem ω_pow (n : ℕ) (hn : n ≠ 0) : ω n ^ n = 1 := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have h : (n : ℂ) * (2 * π * I / n) = 2 * π * I := by field_simp
  rw [ω, ← Complex.exp_nat_mul, h, Complex.exp_two_pi_mul_I]

theorem ω_norm (n : ℕ) : ‖ω n‖ = 1 := by
  have h : (2 * π * I / n : ℂ) = ((2 * π / n : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [ω, h, Complex.norm_exp_ofReal_mul_I]

noncomputable def u (m : ℕ) (i : Fin (m + 2)) : ℂ := ω (m + 2) ^ (i : ℕ)

noncomputable def v (m : ℕ) (i : Fin (m + 2)) : ℂ := u m (finRotate (m + 2) i)

theorem u_norm (m : ℕ) (i : Fin (m + 2)) : ‖u m i‖ = 1 := by
  rw [u, norm_pow, ω_norm, one_pow]

theorem v_norm (m : ℕ) (i : Fin (m + 2)) : ‖v m i‖ = 1 := u_norm m _

theorem v_eq (m : ℕ) (i : Fin (m + 2)) : v m i = u m i * ω (m + 2) := by
  unfold v u
  rw [finRotate_succ_apply, Fin.val_add, Fin.val_one, ← pow_succ]
  exact (pow_eq_pow_mod _ (ω_pow (m + 2) (by omega))).symm

theorem unit_diag (n : ℕ) (w : Fin n → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    Matrix.diagonal w ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw i]
  norm_num

theorem diag_norm (n : ℕ) (a b : Fin n → ℂ) :
    ‖Matrix.diagonal a - Matrix.diagonal b‖ = ‖fun i => a i - b i‖ := by
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]

theorem lemA (n : ℕ) (hn : 2 ≤ n) (d : ℂ)
    (hexp : Complex.exp d = Complex.exp (2 * π * I / n)) (hd : ‖d‖ < π) :
    d = 2 * π * I / n := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  by_cases hk0 : k = 0
  · rw [hk0] at hk
    simpa using hk
  · exfalso
    have hd' : d = ((2 * π * (1 / n + k) : ℝ) : ℂ) * I := by
      rw [hk]
      push_cast
      ring
    rw [hd', norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hd
    have habs := abs_lt.mp hd
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1n : (1 : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1n0 : (0 : ℝ) < 1 / n := by positivity
    have hpi := Real.pi_pos
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have h3 : 1 / (n : ℝ) + k ≤ -1 / 2 := by linarith
      have h4 : 2 * π * (1 / n + k) ≤ 2 * π * (-1 / 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith [habs.1]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      have h3 : (1 : ℝ) ≤ 1 / n + k := by linarith
      have h4 : 2 * π * 1 ≤ 2 * π * (1 / n + k) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith [habs.2]

theorem close_uv (m : ℕ) (ε : ℝ) (hm1 : 4 * π / ε < m) (hε : 0 < ε) (hm7 : (7 : ℝ) < m)
    (i : Fin (m + 2)) : ‖u m i - v m i‖ < ε := by
  have h1 : u m i - u m i * ω (m + 2) = u m i * (1 - ω (m + 2)) := by ring
  rw [v_eq, h1, norm_mul, u_norm, one_mul, norm_sub_rev]
  have hn0 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hcast : (((m + 2 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
  have hz : ‖(2 * π * I / ((m + 2 : ℕ) : ℂ) : ℂ)‖ = 2 * π / ((m + 2 : ℕ) : ℝ) := by
    have h : (2 * π * I / ((m + 2 : ℕ) : ℂ) : ℂ) = ((2 * π / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hpi4 : π < 4 := Real.pi_lt_four
  have hpi := Real.pi_pos
  have hle1 : 2 * π / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hn0, hcast]
    linarith
  have hb := Complex.norm_exp_sub_one_le (x := 2 * π * I / ((m + 2 : ℕ) : ℂ)) (by rw [hz]; exact hle1)
  rw [hz] at hb
  have hlt : 2 * (2 * π / ((m + 2 : ℕ) : ℝ)) < ε := by
    rw [hcast]
    have h5 : 4 * π < ε * m := by
      rw [div_lt_iff₀ hε] at hm1
      linarith
    have h6 : 2 * (2 * π / ((m : ℝ) + 2)) = 4 * π / ((m : ℝ) + 2) := by ring
    rw [h6, div_lt_iff₀ (by linarith)]
    nlinarith
  exact lt_of_le_of_lt hb hlt

theorem lower (m : ℕ) (L : ℂ → ℂ) (hL : ∀ z ∈ Set.range (u m), Complex.exp (L z) = z) :
    π ≤ ‖fun i => L (u m i) - L (v m i)‖ := by
  by_contra hlt0
  have hlt := not_le.mp hlt0
  have hd : ∀ i, L (v m i) - L (u m i) = 2 * π * I / ((m + 2 : ℕ) : ℂ) := by
    intro i
    apply lemA (m + 2) (by omega)
    · have hu0 : u m i ≠ 0 := by
        intro h0
        have h1 := u_norm m i
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      rw [Complex.exp_sub, hL (v m i) ⟨finRotate (m + 2) i, rfl⟩, hL (u m i) ⟨i, rfl⟩, v_eq,
        mul_div_cancel_left₀ _ hu0]
      rfl
    · calc ‖L (v m i) - L (u m i)‖ = ‖L (u m i) - L (v m i)‖ := norm_sub_rev _ _
        _ ≤ ‖fun i => L (u m i) - L (v m i)‖ :=
          norm_le_pi_norm (fun i => L (u m i) - L (v m i)) i
        _ < π := hlt
  have hsum : ∑ i, (L (v m i) - L (u m i)) = 0 := by
    have h : ∑ i, L (v m i) = ∑ i, L (u m i) :=
      Equiv.sum_comp (finRotate (m + 2)) (fun j => L (u m j))
    rw [Finset.sum_sub_distrib, h, sub_self]
  rw [Finset.sum_congr rfl (fun i _ => hd i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hne : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have h2 : ((m + 2 : ℕ) : ℂ) * (2 * π * I / ((m + 2 : ℕ) : ℂ)) = 2 * π * I := by field_simp
  rw [h2] at hsum
  exact Complex.two_pi_I_ne_zero hsum

theorem main' : ∀ C > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ (ε : ℝ) (n : ℕ) (u v : Fin n → ℂ),
        0 < ε ∧ ε < δ ∧ 1 < n ∧
        Matrix.diagonal u ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        Matrix.diagonal v ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        Set.range u = Set.range v ∧
        ‖Matrix.diagonal u - Matrix.diagonal v‖ < ε ∧
        ∀ L : ℂ → ℂ, (∀ z ∈ Set.range u, Complex.exp (L z) = z) →
          C * ε ≤ ‖Matrix.diagonal (fun i => L (u i)) -
            Matrix.diagonal (fun i => L (v i))‖ := by
  intro C hC δ hδ
  have hpi := Real.pi_pos
  have hε0 : 0 < min (δ / 2) (π / C) := lt_min (by positivity) (by positivity)
  have hεδ : min (δ / 2) (π / C) < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hCε : C * min (δ / 2) (π / C) ≤ π := by
    calc C * min (δ / 2) (π / C) ≤ C * (π / C) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = π := by field_simp
  obtain ⟨m, hm⟩ := exists_nat_gt (max (4 * π / min (δ / 2) (π / C)) 7)
  have hm1 := lt_of_le_of_lt (le_max_left _ _) hm
  have hm7 := lt_of_le_of_lt (le_max_right _ _) hm
  refine ⟨min (δ / 2) (π / C), m + 2, u m, v m, hε0, hεδ, by omega, unit_diag _ _ (u_norm m),
    unit_diag _ _ (v_norm m), ?_, ?_, ?_⟩
  · exact ((finRotate (m + 2)).surjective.range_comp (u m)).symm
  · rw [diag_norm]
    exact (pi_norm_lt_iff hε0).mpr (fun i => close_uv m _ hm1 hε0 hm7 i)
  · intro L hL
    rw [diag_norm]
    exact le_trans hCε (lower m L hL)

end OMA.MO335027

theorem OMA.solution : type_of% @OMA.S_mo_335027.main := by
  exact OMA.MO335027.main'
