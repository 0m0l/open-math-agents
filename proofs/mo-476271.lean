import OMAStatements.S_mo_476271
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476271.main := by
  open Real Complex OMA.S_mo_476271 in
  have r (s : ℂ) (hs : 1 < s.re) : 1 < (2 * s - 1).re ∧ 1 < (2 * s).re :=
    ⟨by simp; linarith, by simp; linarith⟩
  have cz (w : ℂ) (hw : 1 < w.re) : completedRiemannZeta w = Gammaℝ w * riemannZeta w := by
    rw [completedZeta_eq_tsum_of_one_lt_re hw, zeta_eq_tsum_one_div_nat_cpow hw, Gammaℝ_def]
  have czne (w : ℂ) (hw : 1 < w.re) : completedRiemannZeta w ≠ 0 := by
    rw [cz w hw]
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by linarith)) (riemannZeta_ne_zero_of_one_lt_re hw)
  have fe (s : ℂ) (h1 : completedRiemannZeta (2 * s - 1) ≠ 0)
      (h2 : completedRiemannZeta (2 * s) ≠ 0) : phiSL2Z s * phiSL2Z (1 - s) = 1 := by
    rw [phiSL2Z, phiSL2Z, show 2 * (1 - s) - 1 = 1 - 2 * s by ring,
      show 2 * (1 - s) = 1 - (2 * s - 1) by ring, completedRiemannZeta_one_sub,
      completedRiemannZeta_one_sub]
    field_simp
  refine ⟨fun s hs => ?_, fe, fun s hs => ?_, fun s hs => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := r s hs
    rw [phiSL2Z, cz _ h1, cz _ h2, Gammaℝ_def, Gammaℝ_def, mul_div_mul_comm, mul_div_mul_comm,
      ← cpow_sub _ _ (ofReal_ne_zero.2 pi_ne_zero), Real.sqrt_eq_rpow, ofReal_cpow pi_pos.le]
    congr 4 <;> push_cast <;> ring
  · obtain ⟨h1, h2⟩ := r s hs
    have d (w : ℂ) (hw : 1 < w.re) : DifferentiableAt ℂ completedRiemannZeta w :=
      differentiableAt_completedZeta (ne_zero_of_one_lt_re hw) fun h => by simp [h] at hw
    exact ⟨((d _ h1).comp s (by fun_prop)).div ((d _ h2).comp s (by fun_prop)) (czne _ h2),
      div_ne_zero (czne _ h1) (czne _ h2)⟩
  · obtain ⟨h1, h2⟩ := r s hs
    have hf : LSeriesSummable (fun n => (n.totient : ℂ)) (2 * s) :=
      LSeriesSummable_of_le_const_mul_rpow (x := 2) (by simp; linarith)
        ⟨1, fun n _ => by norm_num [Nat.totient_le]⟩
    have t := LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re h2) fun n => (n.totient : ℂ)
    refine ⟨hf.congr t, ?_, Nat.totient_one⟩
    have hc : LSeries (LSeries.convolution (fun n => (n.totient : ℂ)) 1) (2 * s) =
        riemannZeta (2 * s - 1) := by
      rw [zeta_eq_tsum_one_div_nat_cpow h1]
      refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [ne_zero_of_one_lt_re h1]
      have e : ∑ p ∈ n.divisorsAntidiagonal, (p.1.totient : ℂ) = n := by
        rw [Nat.sum_divisorsAntidiagonal fun a _ => (a.totient : ℂ)]
        exact_mod_cast Nat.sum_totient n
      rw [LSeries.term_of_ne_zero hn, LSeries.convolution_def,
        cpow_sub _ _ (Nat.cast_ne_zero.2 hn), cpow_one]
      simp only [Pi.one_apply, mul_one, e, one_div_div]
    rw [← hc, LSeries_convolution' hf (LSeriesSummable_one_iff.2 h2), LSeries_one_eq_riemannZeta h2,
      mul_div_cancel_right₀ _ (riemannZeta_ne_zero_of_one_lt_re h2)]
    exact tsum_congr t
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine ⟨fun s h1 h2 h3 h4 => ?_, fun s hs => ?_, id⟩
  · have hf := fe s h1 h2
    have hne := left_ne_zero_of_mul_eq_one hf
    have hx : (p : ℂ) ^ s ≠ 0 := by simp [hp0]
    simp only [PhiGamma0, Matrix.det_smul, Matrix.det_fin_two_of, Fintype.card_fin, cpow_ofNat_mul,
      cpow_sub _ _ hp0, cpow_one, cpow_two, sub_sub_cancel, eq_inv_of_mul_eq_one_right hf]
      at h3 h4 ⊢
    generalize (p : ℂ) ^ s = x at *
    have : (p : ℂ) ^ 2 - x ^ 2 ≠ 0 := fun h =>
      h4 (by rw [div_sub_one (pow_ne_zero 2 hx), h, zero_div])
    refine ⟨?_, by field_simp; ring, by field_simp; ring⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have nrm := norm_natCast_cpow_of_pos hp.pos
    have hq : ‖(p : ℂ) ^ (-2 * s)‖ < 1 := by
      rw [nrm]; apply Real.rpow_lt_one_of_one_lt_of_neg hp1; simp; linarith
    refine ⟨?_, by rw [nrm, nrm]; exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by simp; linarith)⟩
    have t (k : ℕ) : (p : ℂ) ^ (-2 * ((k + 1 : ℕ) : ℂ) * s) =
        (p : ℂ) ^ (-2 * s) * ((p : ℂ) ^ (-2 * s)) ^ k := by
      rw [← pow_succ', ← cpow_nat_mul]; ring_nf
    have a : (p : ℂ) ^ (-2 * s) = ((p : ℂ) ^ (2 * s))⁻¹ := by rw [neg_mul, cpow_neg]
    have hx : (p : ℂ) ^ (2 * s) ≠ 0 := by simp [hp0]
    have h1 : (p : ℂ) ^ (2 * s) - 1 ≠ 0 := fun h => by rw [a, sub_eq_zero.1 h] at hq; simp at hq
    rw [tsum_congr t, tsum_mul_left, tsum_geometric_of_norm_lt_one hq, a, cpow_sub _ _ hp0, cpow_two]
    generalize (p : ℂ) ^ (2 * s) = x at *
    field_simp
