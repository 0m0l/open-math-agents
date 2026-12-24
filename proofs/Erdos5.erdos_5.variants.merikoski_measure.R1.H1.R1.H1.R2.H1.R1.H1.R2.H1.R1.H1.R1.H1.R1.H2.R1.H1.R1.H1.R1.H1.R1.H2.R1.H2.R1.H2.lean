import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 states the same proposition as OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2,
-- solved in proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean (LTS f29abc2). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29abc2d6fdc3966dfa14b0179017557d04b034c/proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)

-- Credit: @bigdegenenergy

/-!
Functional equation for L'/L on the line Re s = -1/2. With Lambda the completed L-function and
G the gamma factor, L = Lambda / G and Lambda(s) = d^(1/2 - s) eps Lambda(1 - s) (chi real), so
L'/L(s) + log d + G'/G(s) + G'/G(1 - s) = -L'/L(1 - s). On Re(1 - s) = 3/2 the right side is the
twisted von Mangoldt L-series, bounded by the sum of Lambda(n) n^(-3/2).
-/

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2

open Filter Function

lemma re_not_even (r : ℝ) (hr : r = -1 / 2 ∨ r = 1 / 2 ∨ r = 3 / 2 ∨ r = 5 / 2) :
    ∀ n : ℕ, r ≠ -(2 * (n : ℝ)) := by
  intro n h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hr with rfl | rfl | rfl | rfl
  · have h' : ((4 * n : ℕ) : ℝ) = 1 := by push_cast; linarith
    have h'' : 4 * n = 1 := by exact_mod_cast h'
    omega
  · linarith
  · linarith
  · linarith

lemma gammaR_good (z : ℂ) (hz : ∀ n : ℕ, z.re ≠ -(2 * (n : ℝ))) :
    Complex.Gammaℝ z ≠ 0 ∧ DifferentiableAt ℂ Complex.Gammaℝ z := by
  have h0 : Complex.Gammaℝ z ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    apply hz n
    rw [hn]
    simp
  refine ⟨h0, ?_⟩
  have h1 : DifferentiableAt ℂ (fun w => ((Complex.Gammaℝ w)⁻¹)⁻¹) z :=
    (Complex.differentiable_Gammaℝ_inv z).inv (inv_ne_zero h0)
  simpa only [inv_inv] using h1

lemma G_good {d : ℕ} (χ : DirichletCharacter ℂ d) (z : ℂ) (hz : z.re = -1 / 2 ∨ z.re = 3 / 2) :
    DirichletCharacter.gammaFactor χ z ≠ 0 ∧
      DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) z := by
  rcases χ.even_or_odd with he | ho
  · have hfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ :=
      funext fun w => he.gammaFactor_def w
    rw [hfun]
    exact gammaR_good z (re_not_even _ (by rcases hz with h | h <;> simp [h]))
  · have hfun : DirichletCharacter.gammaFactor χ = fun w => Complex.Gammaℝ (w + 1) :=
      funext fun w => ho.gammaFactor_def w
    have hre : (z + 1).re = z.re + 1 := by simp
    obtain ⟨h0, hd⟩ := gammaR_good (z + 1)
      (re_not_even _ (by rcases hz with h | h <;> rw [hre, h] <;> norm_num))
    rw [hfun]
    refine ⟨h0, ?_⟩
    exact hd.comp z (differentiableAt_id.add_const (1 : ℂ))

lemma lseries_bound (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖) (w : ℂ) (hw : w.re = 3 / 2) :
    ‖LSeries f w‖ ≤
      ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ := by
  have hs : (1 : ℝ) < (3 / 2 : ℂ).re := by norm_num
  have hsum : Summable fun n =>
      ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
  have hle : ∀ n, ‖LSeries.term f w n‖ ≤
      ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ := by
    intro n
    have h1 := LSeries.norm_term_le (f := f)
      (g := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w (hf n)
    have h2 : ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) w n‖ =
        ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (3 / 2 : ℂ) n‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hw]
      norm_num
    linarith
  have hsum2 : Summable fun n => ‖LSeries.term f w n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hsum
  calc ‖LSeries f w‖ = ‖∑' n, LSeries.term f w n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term f w n‖ := norm_tsum_le_tsum_norm hsum2
    _ ≤ _ := Summable.tsum_le_tsum hle hsum2 hsum

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2

open OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  set B0 : ℝ := ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
    (3 / 2 : ℂ) n‖ with hB0
  have hB0n : 0 ≤ B0 := tsum_nonneg fun n => norm_nonneg _
  refine ⟨B0 + 1, by linarith, ?_⟩
  intro d hNZ hd χ hprim hreal t
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I with hs
  have hsre : s.re = -1 / 2 := by simp [hs]
  have hwre : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  have hd1 : d ≠ 1 := by omega
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    have h := hprim
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at h
    omega
  have hinv : χ⁻¹ = χ := by
    have : χ * χ = 1 := by rw [← pow_two]; exact hreal
    exact inv_eq_of_mul_eq_one_right this
  set Λc := DirichletCharacter.completedLFunction χ with hΛc
  set G := DirichletCharacter.gammaFactor χ with hG
  set ε := DirichletCharacter.rootNumber χ with hε
  have hFE : ∀ z, Λc (1 - z) = (d : ℂ) ^ (z - 1 / 2) * ε * Λc z := by
    intro z
    have h := hprim.completedLFunction_one_sub z
    rw [hinv] at h
    exact h
  have hLdiv : χ.LFunction = fun z => Λc z / G z :=
    funext fun z => DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hd1)
  have hΛdiff : Differentiable ℂ Λc := DirichletCharacter.differentiable_completedLFunction hχ1
  obtain ⟨hGs0, hGsd⟩ := G_good χ s (Or.inl hsre)
  obtain ⟨hGw0, hGwd⟩ := G_good χ (1 - s) (Or.inr hwre)
  have hLw0 : χ.LFunction (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by rw [hwre]; norm_num)
  have hΛw0 : Λc (1 - s) ≠ 0 := by
    intro h
    apply hLw0
    rw [hLdiv]
    simp [h]
  have hΛs0 : Λc s ≠ 0 := by
    intro h
    apply hΛw0
    rw [hFE s, h, mul_zero]
  have hε0 : ε ≠ 0 := by
    intro h
    apply hΛw0
    rw [hFE s, h, mul_zero, zero_mul]
  have hdivlog : ∀ z, Λc z ≠ 0 → G z ≠ 0 → DifferentiableAt ℂ G z →
      logDeriv χ.LFunction z = logDeriv Λc z - logDeriv G z := by
    intro z h1 h2 h3
    rw [hLdiv]
    exact logDeriv_div z h1 h2 (hΛdiff z) h3
  -- the logarithmic derivative of the completed L-function at s
  have hΛfun : Λc = fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε * Λc (1 - z) := by
    funext z
    have h := hFE (1 - z)
    rw [sub_sub_cancel] at h
    exact h
  have hAder : HasDerivAt (fun z : ℂ => (d : ℂ) ^ ((1 - z) - 1 / 2))
      ((d : ℂ) ^ ((1 - s) - 1 / 2) * Complex.log (d : ℂ) * (-1)) s := by
    have h1 : HasDerivAt (fun z : ℂ => (1 - z) - 1 / 2) (-1) s := by
      simpa using ((hasDerivAt_id s).const_sub (1 : ℂ)).sub_const (1 / 2 : ℂ)
    exact h1.const_cpow (Or.inl hdC)
  have hA0 : (d : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hdC h.1
  have hlogA : logDeriv (fun z : ℂ => (d : ℂ) ^ ((1 - z) - 1 / 2)) s = -(Real.log d : ℂ) := by
    rw [logDeriv_apply, hAder.deriv, Complex.natCast_log,
      show ∀ a b : ℂ, a * b * (-1) / a = (a / a) * (-b) from fun a b => by ring,
      div_self hA0, one_mul]
  have hcomp : logDeriv (fun z => Λc (1 - z)) s = -logDeriv Λc (1 - s) := by
    have h := logDeriv_comp (f := Λc) (g := fun z : ℂ => 1 - z) (x := s) (hΛdiff (1 - s))
      ((differentiableAt_id).const_sub (1 : ℂ))
    have hd' : deriv (fun z : ℂ => 1 - z) s = -1 := by
      simp
    rw [show (fun z => Λc (1 - z)) = Λc ∘ (fun z : ℂ => 1 - z) from rfl, h, hd']
    ring
  have hlogΛs : logDeriv Λc s = -(Real.log d : ℂ) - logDeriv Λc (1 - s) := by
    have hprod : logDeriv (fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε * Λc (1 - z)) s =
        logDeriv (fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε) s + logDeriv (fun z => Λc (1 - z)) s :=
      logDeriv_mul (f := fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε) (g := fun z => Λc (1 - z)) s
        (mul_ne_zero hA0 hε0) hΛw0 (hAder.differentiableAt.mul_const ε)
        ((hΛdiff (1 - s)).comp s ((differentiableAt_id).const_sub (1 : ℂ)))
    have hconst : logDeriv (fun z => (d : ℂ) ^ ((1 - z) - 1 / 2) * ε) s =
        logDeriv (fun z : ℂ => (d : ℂ) ^ ((1 - z) - 1 / 2)) s :=
      logDeriv_mul_const s ε hε0
    conv_lhs => rw [hΛfun]
    rw [hprod, hconst, hlogA, hcomp]
    ring
  have hLs := hdivlog s hΛs0 hGs0 hGsd
  have hLw := hdivlog (1 - s) hΛw0 hGw0 hGwd
  have hkey : deriv χ.LFunction s / χ.LFunction s + (Real.log (d : ℝ) : ℂ) + logDeriv G s +
      logDeriv G (1 - s) = -(deriv χ.LFunction (1 - s) / χ.LFunction (1 - s)) := by
    rw [← logDeriv_apply, ← logDeriv_apply, hLs, hLw, hlogΛs]
    ring
  rw [hkey]
  have hw1 : 1 < (1 - s).re := by rw [hwre]; norm_num
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hw1,
    DirichletCharacter.LFunction_eq_LSeries χ hw1, ← neg_div,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hw1]
  refine le_trans (lseries_bound _ ?_ (1 - s) hwre) (by linarith)
  intro n
  simp only [Pi.mul_apply, norm_mul]
  have := DirichletCharacter.norm_le_one χ (n : ZMod d)
  have h0 : 0 ≤ ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ := norm_nonneg _
  nlinarith
