import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the zero-free region for non-real zeros of real primitive characters
(the classical de la Vallee Poussin argument). Write F(s, psi) for the L-series of the
von Mangoldt function twisted by psi, that is -L'/L(s, psi) for Re s > 1.
- H1: the 3-4-1 positivity: 3 Re F(sigma, 1) + 4 Re F(sigma + it, chi) + Re F(sigma + 2it, 1) >= 0
  for a real character chi (chi^2 = 1) and sigma > 1. Each Dirichlet coefficient is
  Lambda(n) n^(-sigma) 2 (1 + chi(n) cos(t log n))^2 for n coprime to d.
- H2: the trivial character bound Re F(s, 1) <= Re 1/(s-1) + A log(d(|t|+2)) for 1 < Re s <= 2.
- H3: the zero-sum bound for a real primitive chi: for a non-real zero rho with
  1/2 <= Re rho < 1, Re F(s, chi) <= A log(d(|t|+2)) - Re 1/(s-rho) - Re 1/(s-conj rho).
The main proof takes sigma = 1 + delta / L with L = log(d(|gamma|+2)). If 2|gamma| >= sigma - 1
it uses the 3-4-1 combination at t = gamma; else it uses the pair rho, conj rho at t = 0.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Filter Real Finset Function Complex
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical


def H1 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ ^ 2 = 1 →
    ∀ σ : ℝ, 1 < σ → ∀ t : ℝ,
      0 ≤ 3 * (LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (Λ n : ℂ))
              (σ : ℂ)).re
        + 4 * (LSeries (fun n : ℕ => χ (n : ZMod d) * (Λ n : ℂ))
              ((σ : ℂ) + (t : ℂ) * Complex.I)).re
        + (LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (Λ n : ℂ))
              ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re

def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d → ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
    (LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (Λ n : ℂ)) s).re ≤
      (1 / (s - 1)).re + A * Real.log ((d : ℝ) * (|s.im| + 2))

def H3 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → ρ.im ≠ 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
        ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
          (LSeries (fun n : ℕ => χ (n : ZMod d) * (Λ n : ℂ)) s).re ≤
            A * Real.log ((d : ℝ) * (|s.im| + 2)) - (1 / (s - ρ)).re
              - (1 / (s - (starRingEnd ℂ) ρ)).re

lemma re_one_div (z : ℂ) : (1 / z).re = z.re / (z.re ^ 2 + z.im ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]; ring

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
  rintro hpos ⟨A2, hA2, hb1⟩ ⟨A3, hA3, hbχ⟩
  set A : ℝ := A2 + A3 with hAdef
  have hA : 0 < A := by positivity
  set δ : ℝ := 1 / (20 * A + 2) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hAδ : A * δ ≤ 1 / 20 := by
    rw [hδdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨δ / 100, by positivity, ?_⟩
  intro d _ hd χ hprim hreal ρ him hβ hzero
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set L : ℝ := Real.log ((d : ℝ) * (|ρ.im| + 2)) with hLdef
  have hg0 : 0 ≤ |ρ.im| := abs_nonneg _
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    nlinarith
  have hL0 : 0 < L := by linarith
  have hρ1 : ρ ≠ 1 := by
    intro h; apply him; rw [h]; simp
  have hβ1 : ρ.re < 1 := by
    by_contra h
    push Not at h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hρ1) h hzero
  have hcL : δ / 100 / L ≤ δ / 100 := div_le_self (by positivity) hL1
  have hβh : 1 / 2 ≤ ρ.re := by linarith
  set x : ℝ := δ / L with hxdef
  have hx0 : 0 < x := by positivity
  have hxL : x * L = δ := by rw [hxdef]; field_simp
  have hx1 : x ≤ 1 / 2 := le_trans (div_le_self hδ0.le hL1) hδ1
  set σ : ℝ := 1 + x with hσdef
  set y : ℝ := σ - ρ.re with hydef
  have hxy : x < y := by rw [hydef, hσdef]; linarith
  have hyL : y * L < δ + δ / 100 := by
    have h1 : y < x + δ / 100 / L := by rw [hydef, hσdef]; linarith
    have h2 := mul_lt_mul_of_pos_right h1 hL0
    have h3 : (x + δ / 100 / L) * L = δ + δ / 100 := by rw [add_mul, hxL]; field_simp
    linarith
  have hy0 : 0 < y := by linarith
  -- logarithm comparisons
  have hlog2 : Real.log ((d : ℝ) * (|(0:ℝ)| + 2)) ≤ L := by
    apply Real.log_le_log (by positivity); simp only [abs_zero, zero_add]; nlinarith
  have hlog3 : Real.log ((d : ℝ) * (|2 * ρ.im| + 2)) ≤ 2 * L := by
    have h1 : (d : ℝ) * (|2 * ρ.im| + 2) ≤ ((d : ℝ) * (|ρ.im| + 2)) ^ 2 := by
      rw [abs_mul, abs_two]; nlinarith
    calc Real.log ((d : ℝ) * (|2 * ρ.im| + 2)) ≤ Real.log (((d : ℝ) * (|ρ.im| + 2)) ^ 2) :=
          Real.log_le_log (by positivity) h1
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  have hlog1 : Real.log ((d : ℝ) * (|ρ.im| + 2)) ≤ L := le_rfl
  -- trivial-character bound at σ
  have hF1 := hb1 d hd (σ : ℂ) (by simp [hσdef]; linarith) (by simp [hσdef]; linarith)
  have e1 : (1 / ((σ : ℂ) - 1)).re = 1 / x := by
    rw [re_one_div]; simp [hσdef]; field_simp
  rw [e1] at hF1
  simp only [Complex.ofReal_im] at hF1
  by_cases hc : x ≤ 2 * |ρ.im|
  · -- three-four-one case
    have h1 := hpos d χ hreal σ (by linarith) ρ.im
    have hF2 := hb1 d hd ((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * Complex.I)
      (by simp [hσdef]; linarith) (by simp [hσdef]; linarith)
    have hFχ := hbχ d hd χ hprim hreal ρ hzero him hβh hβ1
      ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) (by simp [hσdef]; linarith) (by simp [hσdef]; linarith)
    have e2 : (1 / ((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * Complex.I - 1)).re
        = x / (x ^ 2 + (2 * ρ.im) ^ 2) := by
      rw [re_one_div]; simp [hσdef]
    have e3 : (1 / ((σ : ℂ) + (ρ.im : ℂ) * Complex.I - ρ)).re = 1 / y := by
      rw [re_one_div]; simp [hydef]; field_simp
    have e4 : 0 ≤ (1 / ((σ : ℂ) + (ρ.im : ℂ) * Complex.I - (starRingEnd ℂ) ρ)).re := by
      rw [re_one_div]
      apply div_nonneg
      · simp; linarith
      · positivity
    have him2 : ((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * Complex.I).im = 2 * ρ.im := by simp
    have him1 : ((σ : ℂ) + (ρ.im : ℂ) * Complex.I).im = ρ.im := by simp
    rw [e2, him2] at hF2
    rw [e3, him1] at hFχ
    have hpole : x / (x ^ 2 + (2 * ρ.im) ^ 2) ≤ 1 / (2 * x) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : x ^ 2 ≤ (2 * ρ.im) ^ 2 := by
        rw [← sq_abs (2 * ρ.im), abs_mul, abs_two]
        exact pow_le_pow_left₀ hx0.le hc 2
      nlinarith
    clear_value y σ x L δ A
    have hsum : 4 / y ≤ (7 / 2) / x + 5 * A * L := by
      have hA2L : A2 * Real.log ((d : ℝ) * (|(0:ℝ)| + 2)) ≤ A2 * L :=
        mul_le_mul_of_nonneg_left hlog2 hA2.le
      have hA2L' : A2 * Real.log ((d : ℝ) * (|2 * ρ.im| + 2)) ≤ A2 * (2 * L) :=
        mul_le_mul_of_nonneg_left hlog3 hA2.le
      have hA3L : A3 * Real.log ((d : ℝ) * (|ρ.im| + 2)) ≤ A3 * L := by rw [hLdef]
      have hx2 : 1 / (2 * x) = (1 / x) / 2 := by field_simp
      have s0 : 0 ≤ 3 * (1 / x + A2 * Real.log ((d : ℝ) * (|(0:ℝ)| + 2)))
          + 4 * (A3 * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / y
            - (1 / ((σ : ℂ) + (ρ.im : ℂ) * Complex.I - (starRingEnd ℂ) ρ)).re)
          + (x / (x ^ 2 + (2 * ρ.im) ^ 2) + A2 * Real.log ((d : ℝ) * (|2 * ρ.im| + 2))) := by
        linarith [h1, hF1, hF2, hFχ]
      have : 4 * (1 / y) ≤ (7 / 2) * (1 / x) + (5 * A2 + 4 * A3) * L := by
        have hq : 1 / (2 * x) = (1 / 2) * (1 / x) := by rw [hx2]; ring
        have e9 : (5 * A2 + 4 * A3) * L = 5 * (A2 * L) + 4 * (A3 * L) := by ring
        have e10 : A2 * (2 * L) = 2 * (A2 * L) := by ring
        rw [e9]; rw [e10] at hA2L'; rw [hq] at hpole
        clear h1 hF1 hF2 hFχ
        generalize Real.log ((d : ℝ) * (|(0:ℝ)| + 2)) = l0 at *
        generalize Real.log ((d : ℝ) * (|2 * ρ.im| + 2)) = l2 at *
        generalize Real.log ((d : ℝ) * (|ρ.im| + 2)) = l1 at *
        linarith only [s0, e4, hpole, hA2L, hA2L', hA3L]
      have h5 : (5 * A2 + 4 * A3) * L ≤ 5 * A * L := by
        rw [hAdef]; nlinarith
      have e5 : 4 / y = 4 * (1 / y) := by ring
      have e6 : (7 / 2) / x = (7 / 2) * (1 / x) := by ring
      linarith
    -- contradiction: 4 ≤ ((7 / 2)/x + 5AL) y < 4
    have h4 : 4 ≤ ((7 / 2) / x + 5 * A * L) * y := by
      rw [div_le_iff₀ hy0] at hsum; linarith
    have h6 : ((7 / 2) / x + 5 * A * L) * y = (7 / 2) * (y * L) / δ + 5 * A * (y * L) := by
      rw [← hxL]; field_simp
    have hyL0 : 0 < y * L := by positivity
    have h7 : (7 / 2) * (y * L) / δ < (7 / 2) * (δ + δ / 100) / δ := by
      apply div_lt_div_of_pos_right _ hδ0; linarith
    have h8 : (7 / 2) * (δ + δ / 100) / δ = (707 / 200) := by field_simp; ring
    have h9 : 5 * A * (y * L) < 5 * A * (δ + δ / 100) := by
      apply mul_lt_mul_of_pos_left hyL (by positivity)
    nlinarith
  · -- small imaginary part: use the conjugate pair at the real point σ
    push Not at hc
    have h1 := hpos d χ hreal σ (by linarith) 0
    have e0 : ((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = (σ : ℂ) := by simp
    have e0' : ((σ : ℂ) + ((2 * 0 : ℝ) : ℂ) * Complex.I) = (σ : ℂ) := by simp
    rw [e0, e0'] at h1
    have hFχ := hbχ d hd χ hprim hreal ρ hzero him hβh hβ1 (σ : ℂ)
      (by simp [hσdef]; linarith) (by simp [hσdef]; linarith)
    have e3 : (1 / ((σ : ℂ) - ρ)).re = y / (y ^ 2 + ρ.im ^ 2) := by
      rw [re_one_div]; simp [hydef]
    have e4 : (1 / ((σ : ℂ) - (starRingEnd ℂ) ρ)).re = y / (y ^ 2 + ρ.im ^ 2) := by
      rw [re_one_div]; simp [hydef]
    rw [e3, e4] at hFχ
    simp only [Complex.ofReal_im] at hFχ
    clear_value y σ x L δ A
    have hg2 : ρ.im ^ 2 < y ^ 2 / 4 := by
      have : (2 * |ρ.im|) ^ 2 < x ^ 2 := pow_lt_pow_left₀ hc (by positivity) (by norm_num)
      have : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx0.le (by norm_num)
      rw [← sq_abs ρ.im]; nlinarith
    have hlow : (8 / 5) / y < 2 * (y / (y ^ 2 + ρ.im ^ 2)) := by
      have hden : 0 < y ^ 2 + ρ.im ^ 2 := by positivity
      have e7 : 2 * (y / (y ^ 2 + ρ.im ^ 2)) = (2 * y) / (y ^ 2 + ρ.im ^ 2) := by ring
      rw [e7, div_lt_div_iff₀ hy0 hden]
      nlinarith
    have hA2L : A2 * Real.log ((d : ℝ) * (|(0:ℝ)| + 2)) ≤ A2 * L :=
      mul_le_mul_of_nonneg_left hlog2 hA2.le
    have hA3L : A3 * Real.log ((d : ℝ) * (|(0:ℝ)| + 2)) ≤ A3 * L :=
      mul_le_mul_of_nonneg_left hlog2 hA3.le
    have s0 : 0 ≤ 4 * (1 / x + A2 * Real.log ((d : ℝ) * (|(0:ℝ)| + 2)))
        + 4 * (A3 * Real.log ((d : ℝ) * (|(0:ℝ)| + 2)) - y / (y ^ 2 + ρ.im ^ 2)
          - y / (y ^ 2 + ρ.im ^ 2)) := by
      linarith [h1, hF1, hFχ]
    have hsum : (8 / 5) / y < 1 / x + 2 * A * L := by
      have e8 : 2 * A * L = 2 * (A2 * L) + 2 * (A3 * L) := by rw [hAdef]; ring
      have p1 : 0 ≤ A2 * L := by positivity
      have p2 : 0 ≤ A3 * L := by positivity
      rw [e8]
      clear h1 hF1 hFχ
      generalize Real.log ((d : ℝ) * (|(0:ℝ)| + 2)) = l0 at *
      linarith only [s0, hlow, hA2L, hA3L, p1, p2]
    have h4 : (8 / 5) < (1 / x + 2 * A * L) * y := by
      rw [div_lt_iff₀ hy0] at hsum; linarith
    have h6 : (1 / x + 2 * A * L) * y = (y * L) / δ + 2 * A * (y * L) := by
      rw [← hxL]; field_simp
    have h7 : (y * L) / δ < (δ + δ / 100) / δ := by
      apply div_lt_div_of_pos_right hyL hδ0
    have h8 : (δ + δ / 100) / δ = (101 / 100) := by field_simp; ring
    have h9 : 2 * A * (y * L) < 2 * A * (δ + δ / 100) := by
      apply mul_lt_mul_of_pos_left hyL (by positivity)
    nlinarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
