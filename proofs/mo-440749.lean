import OMAStatements.S_mo_440749
import Mathlib

open OMA.S_mo_440749

theorem OMA.solution : type_of% @OMA.S_mo_440749.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F Fp Fm
    have h1 : hodge4 (hodge4 F) = F := by
      funext i; fin_cases i <;> simp [hodge4]
    have h2 : hodge4 Fp = Fp := by
      funext i; fin_cases i <;> simp [hodge4, Fp] <;> ring
    have h3 : hodge4 Fm = -Fm := by
      funext i; fin_cases i <;> simp [hodge4, Fm] <;> ring
    have h4 : normSq6 F = normSq6 Fp + normSq6 Fm := by
      simp [normSq6, Fin.sum_univ_six, hodge4, Fp, Fm]; ring
    have h5 : instCharge F = normSq6 Fp - normSq6 Fm := by
      simp [instCharge, normSq6, Fin.sum_univ_six, hodge4, Fp, Fm]; ring
    have nn : ∀ G : Fin 6 → ℝ, 0 ≤ normSq6 G := fun G =>
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have z : ∀ G : Fin 6 → ℝ, normSq6 G = 0 ↔ G = 0 := by
      intro G
      unfold normSq6
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
      simp [funext_iff]
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
    · rw [abs_le, h4, h5]
      have := nn Fp
      have := nn Fm
      constructor <;> linarith
    · rw [← z Fm, h4, h5]
      constructor <;> intro h <;> linarith
    · rw [← z Fp, h4, h5]
      constructor <;> intro h <;> linarith
  · intro lam R hl hR
    have hd : ∀ r : ℝ, HasDerivAt (bpstAntideriv lam) (2 * Real.pi ^ 2 * r ^ 3 * (lam ^ 4 / (lam ^ 2 + r ^ 2) ^ 4)) r := by
      intro r
      have hp : 0 < lam ^ 2 + r ^ 2 := by positivity
      have a := ((hasDerivAt_pow 4 r).const_mul (Real.pi ^ 2)).mul ((hasDerivAt_pow 2 r).add_const (3 * lam ^ 2))
      have b := (((hasDerivAt_pow 2 r).const_add (lam ^ 2)).pow 3).const_mul 6
      have c := a.div b (show 6 * (lam ^ 2 + r ^ 2) ^ 3 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hp.ne'))
      refine c.congr_deriv ?_
      simp only [Pi.pow_apply, Pi.mul_apply]
      field_simp
      ring
    refine ⟨hd R, ?_, ?_⟩
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)]
      · simp [bpstAntideriv]
      · apply Continuous.intervalIntegrable
        have : ∀ r : ℝ, (lam ^ 2 + r ^ 2) ^ 4 ≠ 0 := fun r => by positivity
        fun_prop (disch := exact this _)
    · unfold bpstAntideriv
      have hp : 0 < lam ^ 2 + R ^ 2 := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have key : R ^ 4 * (R ^ 2 + 3 * lam ^ 2) < (lam ^ 2 + R ^ 2) ^ 3 := by
        have : 0 < 3 * lam ^ 4 * R ^ 2 + lam ^ 6 := by positivity
        nlinarith
      have hpi : 0 < Real.pi ^ 2 := by positivity
      have := mul_lt_mul_of_pos_left key (mul_pos hpi (by norm_num : (0:ℝ) < 6))
      linear_combination this
  · intro a b c cr
    constructor
    · funext i; fin_cases i <;> simp [cr] <;> ring
    · simp [cr, dotProduct, Fin.sum_univ_three]; ring
  · intro bm k h
    have h1 := le_trans (le_max_right _ _) h
    have h2 := le_trans (le_max_left _ _) h
    refine ⟨by exact_mod_cast h1, ?_⟩
    have : (4 * (bm:ℝ)) ≤ 3 * (k:ℝ) := by linarith
    exact_mod_cast this
