import OMAStatements.S_mo_283385
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set

private lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

theorem OMA.solution : type_of% @OMA.S_mo_283385.main := by
  intro α lam R Φ hα hrobin ⟨r₁, r₂, hr₁, hr₂, hrne, hR₁, hR₂⟩
  have hbc : ∀ r : ℝ, 0 < r → R r ≠ 0 → -((r : ℂ)⁻¹) * deriv Φ 0 + α * Φ 0 = 0 := by
    intro r hr hRr
    have h := hrobin r hr
    have hfac : R r * (-((r : ℂ)⁻¹) * deriv Φ 0 + α * Φ 0) = 0 := by
      calc
        R r * (-((r : ℂ)⁻¹) * deriv Φ 0 + α * Φ 0)
            = -((r : ℂ)⁻¹) * (R r * deriv Φ 0) + α * (R r * Φ 0) := by ring
        _ = 0 := h
    exact (mul_eq_zero.mp hfac).resolve_left hRr
  have h1 := hbc r₁ hr₁ hR₁
  have h2 := hbc r₂ hr₂ hR₂
  have hinv_ne : ((r₁ : ℂ)⁻¹ - (r₂ : ℂ)⁻¹) ≠ 0 := by
    intro h
    have heq : (r₁ : ℂ)⁻¹ = (r₂ : ℂ)⁻¹ := sub_eq_zero.mp h
    have hc : (r₁ : ℂ) = (r₂ : ℂ) := inv_injective heq
    exact hrne (Complex.ofReal_injective hc)
  have hd0 : deriv Φ 0 = 0 := by
    have hsub : ((r₁ : ℂ)⁻¹ - (r₂ : ℂ)⁻¹) * deriv Φ 0 = 0 := by
      calc
        ((r₁ : ℂ)⁻¹ - (r₂ : ℂ)⁻¹) * deriv Φ 0
            = (-((r₂ : ℂ)⁻¹) * deriv Φ 0 + α * Φ 0) - (-((r₁ : ℂ)⁻¹) * deriv Φ 0 + α * Φ 0) := by
              ring
        _ = 0 - 0 := by rw [h2, h1]
        _ = 0 := sub_self 0
    exact (mul_eq_zero.mp hsub).resolve_left hinv_ne
  have hΦ0 : Φ 0 = 0 := by
    rw [hd0, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left hα
  refine ⟨hΦ0, hd0, ?_⟩
  intro hdiff hdiff' hode
  -- Energy function E(t) = ‖Φ(t)‖² + ‖Φ'(t)‖²
  let E : ℝ → ℝ := fun t =>
    (Φ t).re ^ 2 + (Φ t).im ^ 2 + (deriv Φ t).re ^ 2 + (deriv Φ t).im ^ 2
  set M : ℝ := 3 + lam.re ^ 2 + lam.im ^ 2
  have hE_nonneg : ∀ t : ℝ, 0 ≤ E t := fun t => by
    dsimp [E]
    positivity
  have hE0 : E 0 = 0 := by
    simp [E, hΦ0, hd0]
  have hE_deriv : ∀ t : ℝ, HasDerivAt E
      (2 * (Φ t).re * (deriv Φ t).re + 2 * (Φ t).im * (deriv Φ t).im +
       2 * (deriv Φ t).re * (deriv (deriv Φ) t).re +
       2 * (deriv Φ t).im * (deriv (deriv Φ) t).im) t := by
    intro t
    have h1 := ((hasDerivAt_re (hdiff t).hasDerivAt).mul (hasDerivAt_re (hdiff t).hasDerivAt))
    have h2 := ((hasDerivAt_im (hdiff t).hasDerivAt).mul (hasDerivAt_im (hdiff t).hasDerivAt))
    have h3 := ((hasDerivAt_re (hdiff' t).hasDerivAt).mul (hasDerivAt_re (hdiff' t).hasDerivAt))
    have h4 := ((hasDerivAt_im (hdiff' t).hasDerivAt).mul (hasDerivAt_im (hdiff' t).hasDerivAt))
    have hsum := ((h1.add h2).add h3).add h4
    have hE_eq : E = fun s =>
        (Φ s).re * (Φ s).re + (Φ s).im * (Φ s).im +
        (deriv Φ s).re * (deriv Φ s).re + (deriv Φ s).im * (deriv Φ s).im := by
      ext s
      simp only [E, sq]
    have hval : 2 * (Φ t).re * (deriv Φ t).re + 2 * (Φ t).im * (deriv Φ t).im +
        2 * (deriv Φ t).re * (deriv (deriv Φ) t).re +
        2 * (deriv Φ t).im * (deriv (deriv Φ) t).im =
        ((deriv Φ t).re * (Φ t).re + (Φ t).re * (deriv Φ t).re) +
        ((deriv Φ t).im * (Φ t).im + (Φ t).im * (deriv Φ t).im) +
        ((deriv (deriv Φ) t).re * (deriv Φ t).re + (deriv Φ t).re * (deriv (deriv Φ) t).re) +
        ((deriv (deriv Φ) t).im * (deriv Φ t).im + (deriv Φ t).im * (deriv (deriv Φ) t).im) := by
      ring
    rw [hE_eq, hval]
    exact hsum
  have hE_bound : ∀ t : ℝ, deriv E t ≤ M * E t ∧ -M * E t ≤ deriv E t := by
    intro t
    rw [(hE_deriv t).deriv]
    have hdd : deriv (deriv Φ) t = -(lam * Φ t) := eq_neg_of_add_eq_zero_left (hode t)
    have hdd_re : (deriv (deriv Φ) t).re = -(lam.re * (Φ t).re - lam.im * (Φ t).im) := by
      rw [hdd, Complex.neg_re, Complex.mul_re]
    have hdd_im : (deriv (deriv Φ) t).im = -(lam.re * (Φ t).im + lam.im * (Φ t).re) := by
      rw [hdd, Complex.neg_im, Complex.mul_im]
    rw [hdd_re, hdd_im]
    dsimp [E, M]
    set x := (Φ t).re
    set y := (Φ t).im
    set u := (deriv Φ t).re
    set v := (deriv Φ t).im
    set a := lam.re
    set b := lam.im
    constructor
    · nlinarith [sq_nonneg (x - u), sq_nonneg (y - v), sq_nonneg (a * x + u),
        sq_nonneg (b * y - u), sq_nonneg (a * y + v), sq_nonneg (b * x + v),
        sq_nonneg x, sq_nonneg y, sq_nonneg u, sq_nonneg v]
    · nlinarith [sq_nonneg (x + u), sq_nonneg (y + v), sq_nonneg (a * x - u),
        sq_nonneg (b * y + u), sq_nonneg (a * y - v), sq_nonneg (b * x - v),
        sq_nonneg x, sq_nonneg y, sq_nonneg u, sq_nonneg v]
  have hE_diff : Differentiable ℝ E := fun t => (hE_deriv t).differentiableAt
  -- For t ≥ 0: exp(-M t) * E(t) is antitone, hence ≤ 0
  have hE_zero_pos : ∀ t : ℝ, 0 ≤ t → E t = 0 := by
    intro t ht
    let F : ℝ → ℝ := fun s => Real.exp (-M * s) * E s
    have hF_deriv : ∀ s : ℝ, HasDerivAt F (Real.exp (-M * s) * (deriv E s - M * E s)) s := by
      intro s
      have he : HasDerivAt (fun s => Real.exp (-M * s)) (Real.exp (-M * s) * (-M * 1)) s :=
        ((hasDerivAt_id s).const_mul (-M)).exp
      have hmul := he.mul (hE_diff s).hasDerivAt
      have hval : Real.exp (-M * s) * (deriv E s - M * E s) =
          Real.exp (-M * s) * (-M * 1) * E s + Real.exp (-M * s) * deriv E s := by ring
      rw [hval]
      exact hmul
    have hF_anti : Antitone F := by
      apply antitone_of_deriv_nonpos (fun s => (hF_deriv s).differentiableAt)
      intro s
      rw [(hF_deriv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
        (sub_nonpos.mpr (hE_bound s).1)
    have hFle : F t ≤ F 0 := hF_anti ht
    have hF0 : F 0 = 0 := by simp [F, hE0]
    have hFnonneg : 0 ≤ F t := mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nonneg t)
    have hFt0 : F t = 0 := le_antisymm (hFle.trans_eq hF0) hFnonneg
    exact (mul_eq_zero.mp hFt0).resolve_left (ne_of_gt (Real.exp_pos _))
  -- For t ≤ 0: exp(M t) * E(t) is monotone, hence ≤ 0
  have hE_zero_neg : ∀ t : ℝ, t ≤ 0 → E t = 0 := by
    intro t ht
    let G : ℝ → ℝ := fun s => Real.exp (M * s) * E s
    have hG_deriv : ∀ s : ℝ, HasDerivAt G (Real.exp (M * s) * (deriv E s + M * E s)) s := by
      intro s
      have he : HasDerivAt (fun s => Real.exp (M * s)) (Real.exp (M * s) * (M * 1)) s :=
        ((hasDerivAt_id s).const_mul M).exp
      have hmul := he.mul (hE_diff s).hasDerivAt
      have hval : Real.exp (M * s) * (deriv E s + M * E s) =
          Real.exp (M * s) * (M * 1) * E s + Real.exp (M * s) * deriv E s := by ring
      rw [hval]
      exact hmul
    have hG_mono : Monotone G := by
      apply monotone_of_deriv_nonneg (fun s => (hG_deriv s).differentiableAt)
      intro s
      rw [(hG_deriv s).deriv]
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [(hE_bound s).2])
    have hGle : G t ≤ G 0 := hG_mono ht
    have hG0 : G 0 = 0 := by simp [G, hE0]
    have hGnonneg : 0 ≤ G t := mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nonneg t)
    have hGt0 : G t = 0 := le_antisymm (hGle.trans_eq hG0) hGnonneg
    exact (mul_eq_zero.mp hGt0).resolve_left (ne_of_gt (Real.exp_pos _))
  intro φ
  have hEφ : E φ = 0 := by
    rcases le_total 0 φ with h | h
    · exact hE_zero_pos φ h
    · exact hE_zero_neg φ h
  have hre : (Φ φ).re = 0 := by
    have : (Φ φ).re ^ 2 = 0 := by
      dsimp [E] at hEφ
      nlinarith [sq_nonneg (Φ φ).re, sq_nonneg (Φ φ).im,
        sq_nonneg (deriv Φ φ).re, sq_nonneg (deriv Φ φ).im]
    exact sq_eq_zero_iff.mp this
  have him : (Φ φ).im = 0 := by
    have : (Φ φ).im ^ 2 = 0 := by
      dsimp [E] at hEφ
      nlinarith [sq_nonneg (Φ φ).re, sq_nonneg (Φ φ).im,
        sq_nonneg (deriv Φ φ).re, sq_nonneg (deriv Φ φ).im]
    exact sq_eq_zero_iff.mp this
  exact Complex.ext hre him
