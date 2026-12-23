import OMAStatements.S_mo_71455
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_71455

private lemma poisson_d2_x (a b x y : ℝ) (hD : (x - a) ^ 2 + (y - b) ^ 2 ≠ 0) :
    deriv (fun s => deriv (fun t => poissonKernel a b t y) s) x =
      ((-2 * ((x - a) ^ 2 + (y - b) ^ 2) - 2 * (1 - x ^ 2 - y ^ 2)) *
          ((x - a) ^ 2 + (y - b) ^ 2) -
        (-2 * x * ((x - a) ^ 2 + (y - b) ^ 2) - (1 - x ^ 2 - y ^ 2) * (2 * (x - a))) *
          (4 * (x - a))) / ((x - a) ^ 2 + (y - b) ^ 2) ^ 3 := by
  let N : ℝ → ℝ := fun t => 1 - t ^ 2 - y ^ 2
  let D : ℝ → ℝ := fun t => (t - a) ^ 2 + (y - b) ^ 2
  have hN : ∀ t : ℝ, HasDerivAt N (-2 * t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt N (0 - 2 * t - 0) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub h1).fun_sub (hasDerivAt_const t (y ^ 2))
    exact h2.congr_deriv (by ring)
  have hD' : ∀ t : ℝ, HasDerivAt D (2 * (t - a)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t - a) 1 t :=
      ((hasDerivAt_id t).fun_sub (hasDerivAt_const t a)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => (t - a) ^ 2) (2 * (t - a) ^ 1 * 1) t := h1.pow 2
    have h3 : HasDerivAt D (2 * (t - a) ^ 1 * 1 + 0) t :=
      h2.fun_add (hasDerivAt_const t ((y - b) ^ 2))
    exact h3.congr_deriv (by ring)
  have h1st : ∀ t : ℝ, D t ≠ 0 →
      HasDerivAt (fun u => poissonKernel a b u y)
        ((-2 * t * D t - N t * (2 * (t - a))) / (D t) ^ 2) t := by
    intro t ht
    exact (hN t).fun_div (hD' t) ht
  let F : ℝ → ℝ := fun s => (-2 * s * D s - N s * (2 * (s - a))) / (D s) ^ 2
  have hopen : IsOpen {s : ℝ | D s ≠ 0} :=
    isOpen_ne.preimage ((((continuous_id.sub continuous_const).pow 2).add continuous_const))
  have hev : (fun s => deriv (fun t => poissonKernel a b t y) s) =ᶠ[nhds x] F := by
    filter_upwards [hopen.mem_nhds hD] with s hs
    exact (h1st s hs).deriv
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun s => -2 * s * D s - N s * (2 * (s - a)))
      ((-2 * D x + -2 * x * (2 * (x - a))) -
       (-2 * x * (2 * (x - a)) + N x * 2)) x := by
    have ha1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) x :=
      ((hasDerivAt_id x).const_mul (-2 : ℝ)).congr_deriv (by ring)
    have ha2 : HasDerivAt (fun s : ℝ => 2 * (s - a)) 2 x :=
      (((hasDerivAt_id x).fun_sub (hasDerivAt_const x a)).const_mul (2 : ℝ)).congr_deriv (by ring)
    exact (ha1.fun_mul (hD' x)).fun_sub ((hN x).fun_mul ha2)
  have hden : HasDerivAt (fun s => (D s) ^ 2) (2 * D x * (2 * (x - a))) x :=
    ((hD' x).pow 2).congr_deriv (by ring)
  have hF : HasDerivAt F
      ((((-2 * D x + -2 * x * (2 * (x - a))) - (-2 * x * (2 * (x - a)) + N x * 2)) * (D x) ^ 2 -
        (-2 * x * D x - N x * (2 * (x - a))) * (2 * D x * (2 * (x - a)))) / ((D x) ^ 2) ^ 2) x :=
    hnum.fun_div hden (pow_ne_zero 2 hD)
  rw [hF.deriv]
  dsimp only [N, D]
  field_simp [hD]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_71455.main := by
  constructor
  · intro a b x y hab hne
    have hD : (x - a) ^ 2 + (y - b) ^ 2 ≠ 0 := by
      intro h0
      have hx : x - a = 0 := by nlinarith
      have hy : y - b = 0 := by nlinarith
      exact hne (Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))
    have hD_swap : (y - b) ^ 2 + (x - a) ^ 2 ≠ 0 := by
      rw [add_comm]; exact hD
    have hdx := poisson_d2_x a b x y hD
    have hdy_aux := poisson_d2_x b a y x hD_swap
    have hsym : ∀ s t : ℝ, poissonKernel a b x t = poissonKernel b a t x := by
      intro _ t
      simp only [poissonKernel]
      congr 1 <;> ring
    have hdy : deriv (fun s => deriv (fun t => poissonKernel a b x t) s) y =
        deriv (fun s => deriv (fun t => poissonKernel b a t x) s) y := by
      congr 1; ext s; congr 1; ext t; exact hsym s t
    rw [hdx, hdy, hdy_aux]
    have hcomm : (y - b) ^ 2 + (x - a) ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 := add_comm _ _
    rw [hcomm, ← add_div, div_eq_zero_iff]
    left
    linear_combination -4 * ((x - a) ^ 2 + (y - b) ^ 2) * hab
  · intro w u hw hu
    simp only [Complex.star_def]
    have hu_sq : u * (starRingEnd ℂ) u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      norm_num
    have hfac : 1 - (starRingEnd ℂ) w * u = u * (starRingEnd ℂ) (u - w) := by
      rw [map_sub, mul_sub, hu_sq, mul_comm ((starRingEnd ℂ) w) u]
    have hne : u - w ≠ 0 := by
      intro h0
      have : u = w := sub_eq_zero.mp h0
      rw [this] at hu
      linarith
    have hnorm : ‖1 - (starRingEnd ℂ) w * u‖ = ‖u - w‖ := by
      rw [hfac, norm_mul, hu, one_mul, Complex.norm_conj]
    rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hne)]
