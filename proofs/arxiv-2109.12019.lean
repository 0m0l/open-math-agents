import OMAStatements.S_arxiv_2109_12019
import Mathlib

open MeasureTheory OMA.S_arxiv_2109_12019

lemma OMA.S2109.ent_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ entropyDensity x y := by
  unfold entropyDensity
  rcases hx.lt_or_eq with hx | hx
  · have h := Real.log_le_sub_one_of_pos (by positivity : 0 < y / x)
    have e : Real.log (x / y) = -Real.log (y / x) := by
      rw [← Real.log_inv, inv_div]
    rw [e]
    have : x * (y / x) = y := by field_simp
    nlinarith
  · subst hx; simp; linarith

lemma OMA.S2109.key (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : x ≤ 2 * entropyDensity x y + 2 * y := by
  unfold entropyDensity
  rcases hx.lt_or_eq with hx | hx
  · set t0 := Real.exp (1 / 2) with ht0
    have ht0pos : 0 < t0 := Real.exp_pos _
    have ht0lt : t0 < 2 := by
      have he := Real.exp_one_lt_d9
      have hsq : t0 ^ 2 = Real.exp 1 := by
        rw [ht0, ← Real.exp_nat_mul]; norm_num
      nlinarith
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < y * t0 / x)
    have e : Real.log (x / y) = -Real.log (y * t0 / x) + 1 / 2 := by
      rw [Real.log_div hx.ne' hy.ne', Real.log_div (by positivity) hx.ne',
        Real.log_mul hy.ne' ht0pos.ne', ht0, Real.log_exp]
      ring
    rw [e]
    have : x * (y * t0 / x) = y * t0 := by field_simp
    nlinarith
  · subst hx; simp; linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019.main := by
  intro X _ μ _ I _ u uInf hmeas hnn hpos hint i
  have hent : ∀ j, 0 ≤ ∫ x, entropyDensity (u j x) (uInf j) ∂μ := by
    intro j
    apply integral_nonneg_of_ae
    filter_upwards [hnn j] with x hx
    exact OMA.S2109.ent_nonneg _ _ hx (hpos j)
  refine ⟨?_, ?_⟩
  · apply integral_congr_ae
    filter_upwards [hnn i] with x hx
    simp [Real.norm_eq_abs, abs_of_nonneg hx]
  · have hsingle : ∫ x, entropyDensity (u i x) (uInf i) ∂μ ≤
        ∑ j, ∫ x, entropyDensity (u j x) (uInf j) ∂μ :=
      Finset.single_le_sum (f := fun j => ∫ x, entropyDensity (u j x) (uInf j) ∂μ)
        (fun j _ => hent j) (Finset.mem_univ i)
    have hsingle2 : uInf i ≤ ∑ j, uInf j :=
      Finset.single_le_sum (f := uInf) (fun j _ => (hpos j).le) (Finset.mem_univ i)
    have hmain : ∫ x, u i x ∂μ ≤ 2 * ∫ x, entropyDensity (u i x) (uInf i) ∂μ + 2 * uInf i := by
      by_cases hui : Integrable (u i) μ
      · have hrhs : Integrable (fun x => 2 * entropyDensity (u i x) (uInf i) + 2 * uInf i) μ :=
          ((hint i).const_mul 2).add (integrable_const _)
        calc ∫ x, u i x ∂μ ≤ ∫ x, (2 * entropyDensity (u i x) (uInf i) + 2 * uInf i) ∂μ := by
              apply integral_mono_ae hui hrhs
              filter_upwards [hnn i] with x hx
              exact OMA.S2109.key _ _ hx (hpos i)
          _ = 2 * ∫ x, entropyDensity (u i x) (uInf i) ∂μ + 2 * uInf i := by
              rw [integral_add ((hint i).const_mul 2) (integrable_const _), integral_const_mul,
                integral_const]
              simp
      · rw [integral_undef hui]
        have := hent i
        have := hpos i
        linarith
    linarith
