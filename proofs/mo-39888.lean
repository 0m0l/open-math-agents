import OMAStatements.S_mo_39888
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

open OMA.S_mo_39888

private lemma hasDerivAt_cx (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun z : ℂ => (z + (y : ℂ) * Complex.I) ^ n)
      ((n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (n - 1)) (x : ℂ) := by
  have h1 : HasDerivAt (fun z : ℂ => z + (y : ℂ) * Complex.I) 1 (x : ℂ) :=
    (hasDerivAt_id' (x : ℂ)).add_const ((y : ℂ) * Complex.I)
  have h2 := HasDerivAt.pow h1 n
  rw [mul_one] at h2
  exact h2

private lemma hasDerivAt_cy (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun z : ℂ => ((x : ℂ) + z * Complex.I) ^ n)
      ((n : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (n - 1) * Complex.I) (y : ℂ) := by
  have h1 : HasDerivAt (fun z : ℂ => (x : ℂ) + z * Complex.I) Complex.I (y : ℂ) := by
    have h0 := ((hasDerivAt_id' (y : ℂ)).mul_const Complex.I).const_add (x : ℂ)
    rw [one_mul] at h0
    exact h0
  exact HasDerivAt.pow h1 n

private lemma hasDerivAt_im_of_complex {e : ℂ → ℂ} {e' : ℂ} {z : ℝ} (h : HasDerivAt e e' z) :
    HasDerivAt (fun t : ℝ => (e t).im) e'.im z := by
  have h' : HasDerivAt (fun w : ℂ => (-Complex.I) * e w) ((-Complex.I) * e') z :=
    h.const_mul (-Complex.I)
  simpa [Complex.mul_re] using h'.real_of_complex

private lemma scale_zpow (n : ℕ) (t x y : ℝ) :
    (((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I) ^ n =
      ((t ^ n : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ n := by
  push_cast
  rw [mul_assoc, ← mul_add, mul_pow]

private lemma lap_zero (n : ℕ) (x y : ℝ) :
    (n : ℂ) * ((n - 1 : ℕ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (n - 1 - 1)) +
    (n : ℂ) * ((n - 1 : ℕ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (n - 1 - 1) * Complex.I) *
      Complex.I = 0 := by
  rw [mul_assoc ((n : ℂ)), mul_assoc _ Complex.I Complex.I, Complex.I_mul_I, mul_neg_one,
    mul_neg, add_neg_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_39888.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x y
    simp only [harmRe, scale_zpow, Complex.re_ofReal_mul]
  · intro t x y
    simp only [harmIm, scale_zpow, Complex.im_ofReal_mul]
  · intro x y
    have hx1 : (fun x' : ℝ => deriv (fun x'' : ℝ => harmRe n x'' y) x') =
        fun x' : ℝ => ((n : ℂ) * ((x' : ℂ) + (y : ℂ) * Complex.I) ^ (n - 1)).re := by
      funext x'
      exact (hasDerivAt_cx n x' y).real_of_complex.deriv
    have hy1 : (fun y' : ℝ => deriv (fun y'' : ℝ => harmRe n x y'') y') =
        fun y' : ℝ => ((n : ℂ) * ((x : ℂ) + (y' : ℂ) * Complex.I) ^ (n - 1) * Complex.I).re := by
      funext y'
      exact (hasDerivAt_cy n x y').real_of_complex.deriv
    rw [hx1, hy1]
    have hx2 := ((hasDerivAt_cx (n - 1) x y).const_mul (n : ℂ)).real_of_complex
    have hy2 := (((hasDerivAt_cy (n - 1) x y).const_mul (n : ℂ)).mul_const Complex.I).real_of_complex
    rw [hx2.deriv, hy2.deriv, ← Complex.add_re, lap_zero, Complex.zero_re]
  · intro x y
    have hx1 : (fun x' : ℝ => deriv (fun x'' : ℝ => harmIm n x'' y) x') =
        fun x' : ℝ => ((n : ℂ) * ((x' : ℂ) + (y : ℂ) * Complex.I) ^ (n - 1)).im := by
      funext x'
      exact (hasDerivAt_im_of_complex (hasDerivAt_cx n x' y)).deriv
    have hy1 : (fun y' : ℝ => deriv (fun y'' : ℝ => harmIm n x y'') y') =
        fun y' : ℝ => ((n : ℂ) * ((x : ℂ) + (y' : ℂ) * Complex.I) ^ (n - 1) * Complex.I).im := by
      funext y'
      exact (hasDerivAt_im_of_complex (hasDerivAt_cy n x y')).deriv
    rw [hx1, hy1]
    have hx2 := hasDerivAt_im_of_complex ((hasDerivAt_cx (n - 1) x y).const_mul (n : ℂ))
    have hy2 := hasDerivAt_im_of_complex
      (((hasDerivAt_cy (n - 1) x y).const_mul (n : ℂ)).mul_const Complex.I)
    rw [hx2.deriv, hy2.deriv, ← Complex.add_im, lap_zero, Complex.zero_im]
