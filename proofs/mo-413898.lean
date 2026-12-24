import OMAStatements.S_mo_413898
import Mathlib

/-!
# Proof of MathOverflow 413898 (comment): Poincaré series convergence and sup-norm bound

- For `γ ∈ SL(2, ℤ)` and `z ∈ ℍ`, `γ'(z) = ((γ 1 0) z + (γ 1 1))⁻²`, so for even `k`,
  `‖γ'(z)^(k/2)‖ = ‖(γ 1 0) z + (γ 1 1)‖⁻¹ ^ k`.
- Since `(γ • z).im > 0`, `‖exp(2πi (γ • z))‖ = exp(-2π (γ • z).im) ≤ 1`.
- Two matrices `γ₁, γ₂ ∈ SL(2, ℤ)` with the same bottom row satisfy `γ₁ γ₂⁻¹ = T^n` for some
  `n : ℤ`, so `γ ↦ (γ 1 0, γ 1 1)` embeds `S` injectively into `ℤ × ℤ \ {(0, 0)}`.
- Summability of the majorant lattice sum comes from `EisensteinSeries.summable_norm_eisSummand`.
- Comparing `tsum` via `Summable.tsum_le_tsum_of_inj` and noting `‖exp(π + 2πi z)‖ = 1`
  when `z.im = 1/2` completes the proof.
-/

namespace OMA.P_mo_413898

private lemma bottom_row_ne_zero (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (γ.1 1 0, γ.1 1 1) ≠ (0, 0) := by
  intro h
  have hc : γ.1 1 0 = 0 := congr_arg Prod.fst h
  have hd : γ.1 1 1 = 0 := congr_arg Prod.snd h
  have hdet : γ.1.det = 1 := γ.2
  rw [Matrix.det_fin_two, hc, hd] at hdet
  norm_num at hdet

private lemma eq_T_zpow_mul_of_bottom_eq (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : γ₁.1 1 0 = γ₂.1 1 0) (hd : γ₁.1 1 1 = γ₂.1 1 1) :
    ∃ n : ℤ, γ₁ = ModularGroup.T ^ n * γ₂ := by
  have hdet1 : γ₁.1 0 0 * γ₁.1 1 1 - γ₁.1 0 1 * γ₁.1 1 0 = 1 := by
    have := γ₁.2; rwa [Matrix.det_fin_two] at this
  have hdet2 : γ₂.1 0 0 * γ₁.1 1 1 - γ₂.1 0 1 * γ₁.1 1 0 = 1 := by
    have := γ₂.2; rw [Matrix.det_fin_two, ← hc, ← hd] at this; exact this
  refine ⟨γ₁.1 0 1 * γ₂.1 0 0 - γ₁.1 0 0 * γ₂.1 0 1, ?_⟩
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add]
  · change γ₁.1 0 0 = γ₂.1 0 0 + (γ₁.1 0 1 * γ₂.1 0 0 - γ₁.1 0 0 * γ₂.1 0 1) * γ₂.1 1 0
    rw [← hc]
    linear_combination γ₂.1 0 0 * hdet1 - γ₁.1 0 0 * hdet2
  · change γ₁.1 0 1 = γ₂.1 0 1 + (γ₁.1 0 1 * γ₂.1 0 0 - γ₁.1 0 0 * γ₂.1 0 1) * γ₂.1 1 1
    rw [← hd]
    linear_combination γ₂.1 0 1 * hdet1 - γ₁.1 0 1 * hdet2
  · exact hc
  · exact hd

private noncomputable def poincareTerm (k : ℕ) (z : UpperHalfPlane)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℂ :=
  (deriv (fun w : ℂ ↦ ((γ • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) (z : ℂ)) ^
      (k / 2) *
    Complex.exp (2 * Real.pi * Complex.I * ((γ • z : UpperHalfPlane) : ℂ))

private lemma norm_term_le (k : ℕ) (hk_even : Even k) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (z : UpperHalfPlane) :
    ‖poincareTerm k z γ‖ ≤ ‖(γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)‖⁻¹ ^ k := by
  unfold poincareTerm
  let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
  have hdet_r : g.val.det = 1 := by
    change (γ.1.map (Int.cast : ℤ → ℝ)).det = 1
    rw [Matrix.det_fin_two]
    have h := γ.2; rw [Matrix.det_fin_two] at h
    simp only [Matrix.map_apply]
    exact_mod_cast h
  have hdet : 0 < g.val.det := by linarith
  have hsmul_eq : (fun w : ℂ ↦ ((γ • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) =
      (fun w : ℂ ↦ ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) := rfl
  rw [hsmul_eq, UpperHalfPlane.deriv_smul hdet z]
  have hdet1 : (g.val.det : ℂ) = 1 := by rw [hdet_r]; norm_num
  have hden : UpperHalfPlane.denom g z = (γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ) := by
    simp [UpperHalfPlane.denom, g, Matrix.SpecialLinearGroup.mapGL]
  rw [hdet1, hden, norm_mul, norm_pow, norm_div, norm_one, norm_pow, one_div, ← inv_pow, ← pow_mul]
  have hmul2 : 2 * (k / 2) = k := by
    rcases hk_even with ⟨m, rfl⟩; omega
  rw [hmul2]
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * ((γ • z : UpperHalfPlane) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hre : (2 * Real.pi * Complex.I * ((γ • z : UpperHalfPlane) : ℂ)).re =
        -2 * Real.pi * (γ • z).im := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, show ((2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * ((γ • z : UpperHalfPlane) : ℂ) =
          ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * ((γ • z : UpperHalfPlane) : ℂ)) by
            push_cast; ring]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      change 2 * Real.pi * -(γ • z).im = -2 * Real.pi * (γ • z).im
      ring
    rw [hre]
    have him : 0 < (γ • z).im := (γ • z).im_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  calc ‖(γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)‖⁻¹ ^ k *
        ‖Complex.exp (2 * Real.pi * Complex.I * ((γ • z : UpperHalfPlane) : ℂ))‖
      ≤ ‖(γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)‖⁻¹ ^ k * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ‖(γ.1 1 0 : ℂ) * (z : ℂ) + (γ.1 1 1 : ℂ)‖⁻¹ ^ k := mul_one _

private lemma summable_lattice (k : ℕ) (hk : 4 ≤ k) (z : UpperHalfPlane) :
    Summable (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦
      ‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖⁻¹ ^ k) := by
  have hk3 : (3 : ℤ) ≤ (k : ℤ) := by omega
  have h0 : Summable (fun v : Fin 2 → ℤ ↦ ‖EisensteinSeries.eisSummand (k : ℤ) v z‖) :=
    EisensteinSeries.summable_norm_eisSummand hk3 z
  let f : ℤ × ℤ → Fin 2 → ℤ := fun p ↦ ![p.1, p.2]
  have hf : Function.Injective f := fun p q h ↦ Prod.ext (congr_fun h 0) (congr_fun h 1)
  have h1 : Summable (fun p : ℤ × ℤ ↦ ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖⁻¹ ^ k) := by
    refine (h0.comp_injective hf).congr fun p ↦ ?_
    change ‖((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) ^ (-(k : ℤ))‖ =
      ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖⁻¹ ^ k
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, inv_pow]
  exact h1.subtype _

private lemma poincare_norm_summable_and_le (k : ℕ) (hk_even : Even k) (hk4 : 4 ≤ k)
    (S : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (hS : ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, (∃ n : ℤ, γ₁ = ModularGroup.T ^ n * γ₂) → γ₁ = γ₂)
    (z : UpperHalfPlane) :
    Summable (fun γ : S ↦ ‖poincareTerm k z γ.1‖) ∧
      ∑' γ : S, ‖poincareTerm k z γ.1‖ ≤
        ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, ‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖⁻¹ ^ k := by
  classical
  have hlat := summable_lattice k hk4 z
  let ι : S → {p : ℤ × ℤ // p ≠ (0, 0)} :=
    fun γ ↦ ⟨(γ.1.1 1 0, γ.1.1 1 1), bottom_row_ne_zero γ.1⟩
  have hι : Function.Injective ι := by
    intro γ₁ γ₂ h
    have hp : (γ₁.1.1 1 0, γ₁.1.1 1 1) = (γ₂.1.1 1 0, γ₂.1.1 1 1) := congr_arg Subtype.val h
    exact Subtype.ext (hS γ₁.1 γ₁.2 γ₂.1 γ₂.2
      (eq_T_zpow_mul_of_bottom_eq γ₁.1 γ₂.1 (congr_arg Prod.fst hp) (congr_arg Prod.snd hp)))
  have hsum_le : ∀ t : Finset S, ∑ γ ∈ t, ‖poincareTerm k z γ.1‖ ≤
      ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, ‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖⁻¹ ^ k := fun t ↦ by
    calc ∑ γ ∈ t, ‖poincareTerm k z γ.1‖
        ≤ ∑ γ ∈ t, ‖(γ.1.1 1 0 : ℂ) * (z : ℂ) + (γ.1.1 1 1 : ℂ)‖⁻¹ ^ k :=
          Finset.sum_le_sum fun γ _ ↦ norm_term_le k hk_even γ.1 z
      _ = ∑ p ∈ t.image ι, ‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖⁻¹ ^ k := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ hι hab)]
      _ ≤ ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, ‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖⁻¹ ^ k :=
          hlat.sum_le_tsum (t.image ι) (fun _ _ ↦ by positivity)
  have hnorm_sum : Summable (fun γ : S ↦ ‖poincareTerm k z γ.1‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hsum_le
  exact ⟨hnorm_sum, hnorm_sum.tsum_le_of_sum_le hsum_le⟩

private lemma norm_exp_pi_eq_one (z : UpperHalfPlane) (him : z.im = (1 / 2 : ℝ)) :
    ‖Complex.exp (Real.pi + 2 * Real.pi * Complex.I * (z : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (Real.pi + 2 * Real.pi * Complex.I * (z : ℂ)).re = 0 := by
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [Complex.add_re, Complex.ofReal_re, h2,
        show ((2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * (z : ℂ) =
          ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * (z : ℂ)) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    change Real.pi + 2 * Real.pi * -z.im = 0
    rw [him]; ring
  rw [hre, Real.exp_zero]

end OMA.P_mo_413898

theorem OMA.solution : type_of% @OMA.S_mo_413898.main := by
  intro k hk_even hk4 S hS z
  have hlat := OMA.P_mo_413898.summable_lattice k hk4 z
  obtain ⟨hnorm, hle⟩ := OMA.P_mo_413898.poincare_norm_summable_and_le k hk_even hk4 S hS z
  have hsum : Summable (fun γ : S ↦ OMA.P_mo_413898.poincareTerm k z γ.1) := hnorm.of_norm
  have hbd : ‖∑' γ : S, OMA.P_mo_413898.poincareTerm k z γ.1‖ ≤
      ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, ‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖⁻¹ ^ k :=
    (norm_tsum_le_tsum_norm hnorm).trans hle
  refine ⟨hlat, hsum, hbd, fun him ↦ ?_⟩
  rw [OMA.P_mo_413898.norm_exp_pi_eq_one z him, one_mul]
  exact hbd
