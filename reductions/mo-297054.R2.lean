import OMAStatements.S_mo_297054
import Mathlib

/-!
Reduction to the finite first-order equations of the non-full-degree extremals.
The finite cases through seven and the analytic selection facts are separated
from the critical stratum with n-1 atoms and the lower-degree strata.
We additionally prove a uniform mass cutoff using Cauchy's estimate on the
circle of radius 1/2. No remaining hypothesis needs unbounded masses.
On paper the analytic part uses Wikström, arXiv:2610.15206v2, Theorems 1.3,
1.5, 4.2 and its full-degree reduction, and MacDonald, arXiv:2611.05363v2,
Theorems 1 and 2. This file does not assume those statements as axioms;
they are exposed as the first two independent proof obligations.
-/

namespace OMA.R_mo_297054_R2
open Metric Complex
open scoped BigOperators

private theorem atom_re (v : ℂ) (hv : ‖v‖ = 1/2) :
    (1:ℝ)/3 ≤ ((1+v)/(1-v)).re := by
  have hz : 1-v≠0 := by
    intro he
    have h : v=1 := by linear_combination -he
    rw [h,norm_one] at hv
    norm_num at hv
  have hq : normSq (1-v) > 0 := normSq_pos.mpr hz
  have hvs : normSq v = 1/4 := by
    rw [normSq_eq_norm_sq,hv]
    norm_num
  have hn : ‖1-v‖≤3/2 := by
    calc ‖1-v‖ ≤ ‖(1:ℂ)‖+‖v‖ := norm_sub_le _ _
         _ = 3/2 := by rw [norm_one,hv]; norm_num
  have hns : normSq (1-v) ≤ 9/4 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg (1-v:ℂ)]
  rw [div_re, ← add_div, le_div_iff₀ hq]
  simp only [add_re, one_re, sub_re, add_im, one_im, sub_im, zero_add, zero_sub]
  rw [normSq_apply] at hvs
  nlinarith

private theorem mass_limit (n m : ℕ) (w : Fin m → ℝ) (u : Fin m → ℂ)
    (hw : ∀ i, 0≤w i) (hu : ∀ i, ‖u i‖=1)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (he : ∀ z ∈ ball (0:ℂ) 1, f z=Complex.exp (-∑ i, (w i:ℂ)*((1+u i*z)/(1-u i*z))))
    (ht : (3:ℝ)*(n+1)≤∑ i,w i) :
    ‖iteratedDeriv n f 0 / n.factorial‖ ≤ 2 / Real.exp 1 := by
  have hdc : DiffContOnCl ℂ f (ball 0 (1/2)) := by
    apply DifferentiableOn.diffContOnCl
    apply hf.mono
    rw [closure_ball _ (by norm_num : (1/2:ℝ)≠0)]
    exact closedBall_subset_ball (by norm_num)
  have hbd : ∀ z ∈ sphere (0:ℂ) (1/2), ‖f z‖ ≤ Real.exp (-(∑ i,w i)/3) := by
    intro z hz
    have hz' : ‖z‖=1/2 := by simpa [mem_sphere_zero_iff_norm] using hz
    have hball : z∈ball (0:ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    rw [he z hball,Complex.norm_exp,neg_re,Complex.re_sum]
    apply Real.exp_le_exp.mpr
    have hh : ∑ i,w i*(1/3) ≤ ∑ i, ((w i:ℂ)*((1+u i*z)/(1-u i*z))).re := by
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_left (atom_re _ (by rw [norm_mul,hu,hz',one_mul])) (hw i)
    rw [←Finset.sum_mul] at hh
    linarith
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num : (0:ℝ)<1/2) hdc hbd
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ)<n.factorial)]
  have hp : (2:ℝ)^n≤Real.exp n := by
    calc
      (2:ℝ)^n ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = Real.exp n := by rw [← Real.exp_nat_mul,mul_one]
  have hexp : Real.exp (-(∑ i,w i)/3) ≤ Real.exp (-(n:ℝ)-1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow : (1/2:ℝ)^n=((2:ℝ)^n)⁻¹ := by rw [←inv_pow]; norm_num
  rw [hpow,div_inv_eq_mul] at hc
  have hmul := mul_le_mul hexp hp (by positivity) (by positivity)
  have hprod : Real.exp (-(n:ℝ)-1)*Real.exp n=1/Real.exp 1 := by
    rw [←Real.exp_add]
    rw [show -(n:ℝ)-1+n = -1 by ring,Real.exp_neg,one_div]
  rw [hprod] at hmul
  calc
    ‖iteratedDeriv n f 0‖ ≤ (n.factorial:ℝ)*Real.exp (-(∑ i,w i)/3)*2^n := hc
    _ ≤ (n.factorial:ℝ)*(1/Real.exp 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul (by positivity)
    _ ≤ 2 / Real.exp 1*n.factorial := by
      have hh : (1:ℝ)/Real.exp 1 ≤ 2/Real.exp 1 := div_le_div_of_nonneg_right (by norm_num) (Real.exp_pos 1).le
      rw [mul_comm (n.factorial:ℝ)]
      exact mul_le_mul_of_nonneg_right hh (by positivity)

def H1 : Prop :=
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) →
      ∀ n : ℕ, 1 ≤ n → n ≤ 7 → ‖iteratedDeriv n f 0 / n.factorial‖ ≤ 2 / Real.exp 1

/-- Analytical extremal selection, using the full-degree entropy theorem,
the atom/mass restrictions, and coefficient matching from the first variation. -/
def H2 : Prop :=
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) →
      ∀ n : ℕ, 8 ≤ n → 2 / Real.exp 1 < ‖iteratedDeriv n f 0 / n.factorial‖ →
      ∃ (g : ℂ → ℂ) (m : ℕ) (w : Fin m → ℝ) (u : Fin m → ℂ) (s : Fin (n-m) → ℂ),
        0 < m ∧ m < n ∧ DifferentiableOn ℂ g (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, g z=Complex.exp (-∑ i, (w i:ℂ)*((1+u i*z)/(1-u i*z)))) ∧
        ‖iteratedDeriv n f 0 / n.factorial‖ ≤ ‖iteratedDeriv n g 0 / n.factorial‖ ∧
        Function.Injective u ∧ (∀ i, ‖u i‖ = 1) ∧
      (∀ i, 1/(n:ℝ) ≤ w i) ∧ (n:ℝ)/m ≤ ∑ i,w i ∧
      (∀ i, 0 < ‖s i‖ ∧ ‖s i‖ ≤ 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        2 * ∑ i : Fin m, ((k:ℂ)*(w i:ℂ)-1)*(u i)^k =
          ∑ i : Fin (n-m), ((s i)^k + ((star (s i))⁻¹)^k)) ∧
        (let P := (∏ i : Fin m, (1 - Polynomial.C (u i) * Polynomial.X)^2) *
        (∏ i : Fin (n-m), (1 - Polynomial.C (s i) * Polynomial.X) *
          (1 - Polynomial.C ((star (s i))⁻¹) * Polynomial.X))
         iteratedDeriv n g 0 / n.factorial = (Real.exp (-(∑ i,w i)):ℂ) * P.coeff n)

def H3 : Prop :=
    ∀ (n m : ℕ), 8 ≤ n → 0 < m → m + 1 = n →
      ∀ (w : Fin m → ℝ) (u : Fin m → ℂ) (s : Fin (n-m) → ℂ),
      Function.Injective u → (∀ i, ‖u i‖ = 1) →
      (∀ i, 1/(n:ℝ) ≤ w i) → (n:ℝ)/m ≤ ∑ i,w i →
      (∑ i,w i) < 3*((n:ℝ)+1) →
      (∀ i, 0 < ‖s i‖ ∧ ‖s i‖ ≤ 1) →
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        2 * ∑ i : Fin m, ((k:ℂ)*(w i:ℂ)-1)*(u i)^k =
          ∑ i : Fin (n-m), ((s i)^k + ((star (s i))⁻¹)^k)) →
      (let P := (∏ i : Fin m, (1 - Polynomial.C (u i) * Polynomial.X)^2) *
        (∏ i : Fin (n-m), (1 - Polynomial.C (s i) * Polynomial.X) *
          (1 - Polynomial.C ((star (s i))⁻¹) * Polynomial.X))
       Real.exp (-(∑ i,w i)) * ‖P.coeff n‖ ≤ 2 / Real.exp 1)

def H4 : Prop :=
    ∀ (n m : ℕ), 8 ≤ n → 0 < m → m + 1 < n →
      ∀ (w : Fin m → ℝ) (u : Fin m → ℂ) (s : Fin (n-m) → ℂ),
      Function.Injective u → (∀ i, ‖u i‖ = 1) →
      (∀ i, 1/(n:ℝ) ≤ w i) → (n:ℝ)/m ≤ ∑ i,w i →
      (∑ i,w i) < 3*((n:ℝ)+1) →
      (∀ i, 0 < ‖s i‖ ∧ ‖s i‖ ≤ 1) →
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        2 * ∑ i : Fin m, ((k:ℂ)*(w i:ℂ)-1)*(u i)^k =
          ∑ i : Fin (n-m), ((s i)^k + ((star (s i))⁻¹)^k)) →
      (let P := (∏ i : Fin m, (1 - Polynomial.C (u i) * Polynomial.X)^2) *
        (∏ i : Fin (n-m), (1 - Polynomial.C (s i) * Polynomial.X) *
          (1 - Polynomial.C ((star (s i))⁻¹) * Polynomial.X))
       Real.exp (-(∑ i,w i)) * ‖P.coeff n‖ ≤ 2 / Real.exp 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_297054.main := by
  intro h1 h2 h3 h4 f hf hb n hn
  by_cases hsmall : n ≤ 7
  · exact h1 f hf hb n hn hsmall
  have hn8 : 8 ≤ n := by omega
  by_contra hbad
  push_neg at hbad
  obtain ⟨g,m,w,u,s,hm,hmn,hg,he,hdom,hinj,hu,hw,ht,hs,hmom,hjet⟩ :=
    h2 f hf hb n hn8 hbad
  have hwn : ∀ i, 0 ≤ w i := fun i => (by positivity : (0:ℝ) ≤ 1/(n:ℝ)).trans (hw i)
  by_cases hbig : 3*((n:ℝ)+1) ≤ ∑ i,w i
  · have hbd := mass_limit n m w u hwn hu g hg he hbig
    exact not_lt_of_ge (hdom.trans hbd) hbad
  have hcut : (∑ i,w i) < 3*((n:ℝ)+1) := lt_of_not_ge hbig
  have hbd : Real.exp (-(∑ i,w i)) * ‖(((∏ i : Fin m, (1 - Polynomial.C (u i) * Polynomial.X)^2) *
        (∏ i : Fin (n-m), (1 - Polynomial.C (s i) * Polynomial.X) *
          (1 - Polynomial.C ((star (s i))⁻¹) * Polynomial.X))) : Polynomial ℂ).coeff n‖ ≤ 2 / Real.exp 1 := by
    by_cases heq : m + 1 = n
    · exact h3 n m hn8 hm heq w u s hinj hu hw ht hcut hs hmom
    · exact h4 n m hn8 hm (by omega) w u s hinj hu hw ht hcut hs hmom
  dsimp at hjet
  rw [hjet, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hdom
  exact not_lt_of_ge (hdom.trans hbd) hbad

end OMA.R_mo_297054_R2
