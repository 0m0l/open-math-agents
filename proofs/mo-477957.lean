import OMAStatements.S_mo_477957
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.P_mo_477957

open OMA.S_mo_477957

private lemma wkb_residual_identity (d : ℕ) (h : ℝ) (ω : Fin d → ℝ) (α : ℝ)
    (a0 at1 att : ℂ) (ax axx : Fin d → ℂ) (φ : ℝ)
    (hh : 0 < h) (hω : (∑ k : Fin d, ω k ^ 2) = 1) :
    let E : ℂ := ((Real.sqrt h)⁻¹ : ℝ) * Complex.exp (Complex.I * (φ : ℂ));
    let utt : ℂ := E * ((-(1 / h ^ 2 : ℝ) : ℂ) * a0 - (2 * Complex.I / (h : ℂ)) * at1 + att);
    let uxx : Fin d → ℂ := fun k => E * ((-(ω k ^ 2 / h ^ 2 : ℝ) : ℂ) * a0 + (2 * Complex.I * (ω k : ℂ) / (h : ℂ)) * ax k + axx k);
    -utt + (∑ k : Fin d, uxx k) - (α : ℂ) * ((‖E * a0‖ ^ 2 : ℝ) : ℂ) * (E * a0) =
      E * (((1 / (h : ℂ)) * (2 * Complex.I * (at1 + ∑ k : Fin d, (ω k : ℂ) * ax k) -
            (α : ℂ) * ((‖a0‖ ^ 2 : ℝ) : ℂ) * a0)) +
          (-att + ∑ k : Fin d, axx k)) := by
  intro E utt uxx
  have hnormE : ‖E‖ ^ 2 = 1 / h := by
    simp only [E, norm_mul, Complex.norm_real]
    have hexp : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I φ
    rw [hexp, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg h)),
      inv_pow, Real.sq_sqrt hh.le, one_div]
  have hnormEa : ‖E * a0‖ ^ 2 = (1 / h) * ‖a0‖ ^ 2 := by
    rw [norm_mul, mul_pow, hnormE]
  have hωC : (∑ k : Fin d, ((ω k ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hω, Complex.ofReal_one]
  have hsum_uxx : (∑ k : Fin d, uxx k) =
      E * ((-(1 / (h : ℂ) ^ 2) * a0) +
        (2 * Complex.I / (h : ℂ)) * (∑ k : Fin d, (ω k : ℂ) * ax k) +
        ∑ k : Fin d, axx k) := by
    simp only [uxx, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_add_distrib]
    congr 1
    · congr 1
      · calc
          (∑ k : Fin d, ((-(ω k ^ 2 / h ^ 2 : ℝ) : ℂ) * a0))
              = (∑ k : Fin d, ((ω k ^ 2 : ℝ) : ℂ)) * (-(1 / (h : ℂ) ^ 2) * a0) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro k _
                push_cast
                ring
          _ = -(1 / (h : ℂ) ^ 2) * a0 := by rw [hωC, one_mul]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
  rw [hsum_uxx, hnormEa]
  simp only [utt]
  push_cast
  ring

private lemma hasDerivAt_wkbOsc (h c : ℝ) (f f' : ℝ → ℂ) (s : ℝ)
    (hh : 0 < h) (hf : HasDerivAt f (f' s) s) :
    HasDerivAt (wkbOsc h c f)
      (((Real.sqrt h)⁻¹ : ℝ) * Complex.exp (Complex.I * ((c * s / h : ℝ) : ℂ)) *
        ((Complex.I * (c : ℂ) / (h : ℂ)) * f s + f' s)) s := by
  have _ : h ≠ 0 := hh.ne'
  have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((c * t / h : ℝ) : ℂ))
      (Complex.I * (c : ℂ) / (h : ℂ)) s := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (Complex.I * (c : ℂ) / (h : ℂ)) * (t : ℂ))
        ((Complex.I * (c : ℂ) / (h : ℂ)) * 1) s := h1.const_mul _
    rw [mul_one] at h2
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    push_cast
    ring
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((c * t / h : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((c * s / h : ℝ) : ℂ)) * (Complex.I * (c : ℂ) / (h : ℂ))) s :=
    (Complex.hasDerivAt_exp _).comp s hlin
  have hprod := (hexp.const_mul (((Real.sqrt h)⁻¹ : ℝ) : ℂ)).mul hf
  have hEq : ((fun y : ℝ => (((Real.sqrt h)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * y / h : ℝ) : ℂ))) * f) = wkbOsc h c f := rfl
  rw [hEq] at hprod
  have hval : (((Real.sqrt h)⁻¹ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((c * s / h : ℝ) : ℂ)) * (Complex.I * (c : ℂ) / (h : ℂ))) * f s +
      (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((c * s / h : ℝ) : ℂ)) * f' s =
      (((Real.sqrt h)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((c * s / h : ℝ) : ℂ)) *
        ((Complex.I * (c : ℂ) / (h : ℂ)) * f s + f' s) := by ring
  rwa [hval] at hprod

private lemma modulus_conserved (b : ℝ → ℂ) (α : ℝ → ℝ)
    (hb : ∀ s, HasDerivAt b (-(Complex.I / 2) * (α s : ℂ) * ((‖b s‖ ^ 2 : ℝ) : ℂ) * b s) s) :
    ∀ s, ‖b s‖ ^ 2 = ‖b 0‖ ^ 2 := by
  have hnorm_eq : (fun s : ℝ => ‖b s‖ ^ 2) = fun s => (b s).re * (b s).re + (b s).im * (b s).im := by
    funext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t => ‖b t‖ ^ 2) 0 s := by
    intro s
    rw [hnorm_eq]
    set d : ℂ := -(Complex.I / 2) * (α s : ℂ) * ((‖b s‖ ^ 2 : ℝ) : ℂ) * b s
    have hre : HasDerivAt (fun t => (b t).re) d.re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hb s)
    have him : HasDerivAt (fun t => (b t).im) d.im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hb s)
    have hsq := (hre.mul hre).add (him.mul him)
    have hzero : (d.re * (b s).re + (b s).re * d.re) + (d.im * (b s).im + (b s).im * d.im) = 0 := by
      have hdre : d.re = (1 / 2) * α s * ‖b s‖ ^ 2 * (b s).im := by
        simp [d, -Complex.ofReal_pow, Complex.mul_re, Complex.mul_im]
      have hdim : d.im = -(1 / 2) * α s * ‖b s‖ ^ 2 * (b s).re := by
        simp [d, -Complex.ofReal_pow, Complex.mul_re, Complex.mul_im]
      rw [hdre, hdim]
      ring
    rwa [hzero] at hsq
  have hconst : ∀ s t : ℝ, ‖b s‖ ^ 2 = ‖b t‖ ^ 2 :=
    is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv)
  intro s
  exact hconst s 0

private lemma global_transport_solution (b₀ : ℂ) (α A : ℝ → ℝ)
    (hA : ∀ s, HasDerivAt A (α s) s) :
    ∃ b : ℝ → ℂ,
      b 0 = b₀ ∧
      (∀ s, ‖b s‖ ^ 2 = ‖b₀‖ ^ 2) ∧
      (∀ s, HasDerivAt b (-(Complex.I / 2) * (α s : ℂ) * ((‖b s‖ ^ 2 : ℝ) : ℂ) * b s) s) := by
  let b : ℝ → ℂ := fun s =>
    b₀ * Complex.exp (-(Complex.I / 2) * ((‖b₀‖ ^ 2 : ℝ) : ℂ) * ((A s - A 0 : ℝ) : ℂ))
  have hnorm : ∀ s, ‖b s‖ ^ 2 = ‖b₀‖ ^ 2 := by
    intro s
    have harg : -(Complex.I / 2) * ((‖b₀‖ ^ 2 : ℝ) : ℂ) * ((A s - A 0 : ℝ) : ℂ) =
        (((-(1 / 2) * ‖b₀‖ ^ 2 * (A s - A 0) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    simp only [b, harg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨b, ?_, hnorm, ?_⟩
  · simp [b]
  · intro s
    have hAC : HasDerivAt (fun t : ℝ => ((A t - A 0 : ℝ) : ℂ)) (α s : ℂ) s := by
      have hsub : HasDerivAt (fun t : ℝ => A t - A 0) (α s) s := by
        simpa using (hA s).sub_const (A 0)
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hsub
    have hphase : HasDerivAt
        (fun t : ℝ => -(Complex.I / 2) * ((‖b₀‖ ^ 2 : ℝ) : ℂ) * ((A t - A 0 : ℝ) : ℂ))
        (-(Complex.I / 2) * ((‖b₀‖ ^ 2 : ℝ) : ℂ) * (α s : ℂ)) s :=
      hAC.const_mul _
    have hexp := (Complex.hasDerivAt_exp _).comp s hphase
    have hmul := hexp.const_mul b₀
    have hval : b₀ * (Complex.exp (-(Complex.I / 2) * ((‖b₀‖ ^ 2 : ℝ) : ℂ) * ((A s - A 0 : ℝ) : ℂ)) *
        (-(Complex.I / 2) * ((‖b₀‖ ^ 2 : ℝ) : ℂ) * (α s : ℂ))) =
        -(Complex.I / 2) * (α s : ℂ) * ((‖b s‖ ^ 2 : ℝ) : ℂ) * b s := by
      rw [hnorm s]
      dsimp only [b]
      ring
    rwa [hval] at hmul

end OMA.P_mo_477957

theorem OMA.solution : type_of% @OMA.S_mo_477957.main := by
  exact ⟨OMA.P_mo_477957.wkb_residual_identity,
    OMA.P_mo_477957.hasDerivAt_wkbOsc,
    OMA.P_mo_477957.modulus_conserved,
    OMA.P_mo_477957.global_transport_solution⟩
