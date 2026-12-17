import OMAStatements.S_oeis_a121085
import Mathlib

/-!
Asymptotic count of primitive triples with a^2 + b^2 + 3 = c^2 (OEIS A121085),
proving a(n) / 10^n -> 1 / (2 * sqrt 3).

Proof structure:
1. Generic Weyl equidistribution on AddCircle 1, curved-sector transfer, exact
   d = 3 congruence parametrization with sector sandwich, and sector integral pi/8
   (antigravity:62c1c436).
2. Unimodular Eisenstein Gram descent for x^2 + x*y + y^2, even/odd root
   decomposition (W_3(2B) = 2 W_3(B), W_3(4k) = 0), Eisenstein sector lattice
   count, residue bijection mod 2M for primes p = 1 (mod 12), and Mobius
   dominated convergence giving the unit-AP mean value of W_3(A) (antigravity:62c1c436).
3. Split-prime CRT factorization, AP recurrence for p || A, local phase defect
   >= (p - 1)/4, and Dirichlet L-series prime divergence yielding exponential
   sum cancellation (codex:d6d80914).
-/

namespace A121085Team
open Finset Filter Real
open scoped Topology

/-- Roots u in [0, 2A) of u^2 + d = 0 (mod 2A). -/
def roots (d A : ℕ) : Finset ℕ :=
  (Finset.range (2 * A)).filter (fun u => 2 * A ∣ u ^ 2 + d)

/-- Number of roots of u^2 + d = 0 (mod 2A). -/
def W (d A : ℕ) : ℕ := (roots d A).card

/-- Integral of exp(2*pi*I*h*t) over [0, 1] is 1 if h = 0 and 0 otherwise. -/
private lemma integral_exp_two_pi_I_mul (h : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ))) =
      if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst hh
    simp
  · rw [if_neg hh]
    let c : ℂ := 2 * Real.pi * Complex.I * (h : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hh
    have hfun : (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ))) =
        (fun t : ℝ => Complex.exp (c * t)) := rfl
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp c = 1 := by
      dsimp only [c]
      rw [show (2 : ℂ) * Real.pi * Complex.I * (h : ℂ) = (h : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I h
    simp [h1]

/-- Weyl criterion for continuous 1-periodic functions on AddCircle 1. -/
theorem weyl_continuous (R : ℕ → Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h0 : Tendsto (fun X : ℕ => ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X) atTop (𝓝 C))
    (hexp : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun X : ℕ =>
        (∑ A ∈ Icc 1 X, ∑ u ∈ R A,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
        atTop (𝓝 0))
    (g : ContinuousMap (AddCircle (1 : ℝ)) ℂ) :
    Tendsto (fun X : ℕ =>
      (∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ))
      atTop (𝓝 ((C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)))) := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (4 * (C + 2))
  have hδpos : 0 < δ := by
    dsimp only [δ]
    positivity
  have hmem : g ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨P, hPspan, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδpos
  have hPclose : ∀ z : AddCircle (1 : ℝ), ‖g z - P z‖ ≤ δ := by
    intro z
    have h1 : ‖(g - P) z‖ ≤ ‖g - P‖ := ContinuousMap.norm_coe_le_norm (g - P) z
    have h2 : ‖g - P‖ < δ := by rwa [dist_eq_norm] at hdist
    exact h1.trans h2.le
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hPspan
  -- Value of P at any real t viewed in AddCircle 1
  have hPval : ∀ t : ℝ,
      P (t : AddCircle (1 : ℝ)) =
        ∑ h ∈ c.support, c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ)) := by
    intro t
    rw [← hc]
    change (c.sum (fun h a => a • @fourier (1 : ℝ) h)) (t : AddCircle (1 : ℝ)) = _
    rw [Finsupp.sum]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  -- Integral of P over [0, 1] equals c 0
  have hPint : (∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ))) = c 0 := by
    have hrewrite : (fun t : ℝ => P (t : AddCircle (1 : ℝ))) =
        (fun t : ℝ => ∑ h ∈ c.support,
          c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ))) :=
      funext hPval
    rw [hrewrite, intervalIntegral.integral_finsetSum]
    · trans ∑ h ∈ c.support, (if h = 0 then c h else 0)
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_mul]
        split_ifs <;> simp
      · rw [Finset.sum_ite_eq']
        by_cases h0s : (0 : ℤ) ∈ c.support
        · rw [if_pos h0s]
        · rw [if_neg h0s]
          exact (Finsupp.notMem_support_iff.mp h0s).symm
    · intro h _
      have hcont : Continuous (fun t : ℝ =>
          c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ))) := by
        fun_prop
      exact hcont.intervalIntegrable 0 1
  -- Bound |c 0 - integral g| <= δ
  have hc0_diff : ‖c 0 - ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ))‖ ≤ δ := by
    rw [← hPint, ← intervalIntegral.integral_sub]
    · have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := δ) (f := fun t : ℝ => P (t : AddCircle (1 : ℝ)) - g (t : AddCircle (1 : ℝ)))
        (fun t _ => by rw [norm_sub_rev]; exact hPclose (t : AddCircle (1 : ℝ)))
      simpa using hbd
    · exact (P.continuous.comp (QuotientAddGroup.continuous_mk)).intervalIntegrable 0 1
    · exact (g.continuous.comp (QuotientAddGroup.continuous_mk)).intervalIntegrable 0 1
  -- Convergence of S_P(X) / X to C * c 0
  have hP_tendsto : Tendsto (fun X : ℕ =>
      (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ))
      atTop (𝓝 ((C : ℂ) * c 0)) := by
    have hsum_eq : ∀ X : ℕ,
        (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) =
        ∑ h ∈ c.support, c h *
          ((∑ A ∈ Icc 1 X, ∑ u ∈ R A,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ)) := by
      intro X
      have h1 : (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) =
          ∑ h ∈ c.support, c h *
            ∑ A ∈ Icc 1 X, ∑ u ∈ R A,
              Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A))) := by
        simp_rw [hPval]
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        calc
          ∑ A ∈ Icc 1 X, ∑ u ∈ R A, ∑ h ∈ c.support,
              c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))
            = ∑ A ∈ Icc 1 X, ∑ h ∈ c.support, ∑ u ∈ R A,
                c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A))) :=
              Finset.sum_congr rfl fun A _ => Finset.sum_comm
          _ = ∑ h ∈ c.support, ∑ A ∈ Icc 1 X, ∑ u ∈ R A,
                c h * Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A))) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.mul_sum]
              simp only [Complex.ofReal_natCast]
      rw [h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    simp_rw [hsum_eq]
    have hlim_eq : (C : ℂ) * c 0 = ∑ h ∈ c.support, c h * (if h = 0 then (C : ℂ) else 0) := by
      have hite : ∀ h : ℤ, c h * (if h = 0 then (C : ℂ) else 0) = if h = 0 then c h * (C : ℂ) else 0 := by
        intro h; split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq']
      by_cases h0s : (0 : ℤ) ∈ c.support
      · rw [if_pos h0s, mul_comm]
      · rw [if_neg h0s, Finsupp.notMem_support_iff.mp h0s, mul_zero]
    rw [hlim_eq]
    refine tendsto_finsetSum c.support fun h _ => ?_
    refine Tendsto.const_mul (c h) ?_
    by_cases hh : h = 0
    · subst hh
      rw [if_pos rfl]
      have h0C : Tendsto (fun X : ℕ =>
          ((((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X : ℝ) : ℂ)) atTop (𝓝 (C : ℂ)) :=
        (Complex.continuous_ofReal.tendsto C).comp h0
      refine h0C.congr fun X => ?_
      simp
    · rw [if_neg hh]
      exact hexp h hh
  -- Combine P limit, pointwise approximation |g - P| <= δ, and integral error <= C * δ
  have hP_ev := (Metric.tendsto_nhds.mp hP_tendsto) (ε / 4) (by linarith)
  have h0_ev := (Metric.tendsto_nhds.mp h0) 1 one_pos
  filter_upwards [hP_ev, h0_ev, eventually_ge_atTop 1] with X hPX h0X hX1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have h0bnd : ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X ≤ C + 1 := by
    have h := (Real.dist_eq _ _ ▸ h0X)
    linarith [(abs_lt.mp h).2]
  have hdiff_gP :
      ‖(∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ)‖ ≤
      δ * (C + 1) := by
    rw [← sub_div, norm_div, Complex.norm_natCast, ← Finset.sum_sub_distrib]
    have hnum : ‖∑ A ∈ Icc 1 X,
        (∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ)) -
         ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ)))‖ ≤
        δ * ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ A ∈ Icc 1 X, ‖∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ)) -
              ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ A ∈ Icc 1 X, ∑ _u ∈ R A, δ := by
            refine Finset.sum_le_sum fun A _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => hPclose _)
        _ = δ * ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.mul_sum]
    calc
      _ ≤ (δ * ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ)) / X :=
        div_le_div_of_nonneg_right hnum hXpos.le
      _ = δ * (((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X) := by ring
      _ ≤ δ * (C + 1) := mul_le_mul_of_nonneg_left h0bnd hδpos.le
  have hdiff_int :
      ‖(C : ℂ) * c 0 - (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ))‖ ≤ C * δ := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left hc0_diff hC
  rw [dist_eq_norm] at hPX ⊢
  have htri :
      ‖(∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ))‖ ≤
      δ * (C + 1) +
      ‖(∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (C : ℂ) * c 0‖ + C * δ := by
    have hsplit :
        (∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
        (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)) =
        ((∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
         (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ)) +
        (((∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
         (C : ℂ) * c 0) +
        ((C : ℂ) * c 0 - (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)))) := by ring
    rw [hsplit]
    have h1 := norm_add_le
      ((∑ A ∈ Icc 1 X, ∑ u ∈ R A, g (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ))
      (((∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (C : ℂ) * c 0) +
      ((C : ℂ) * c 0 - (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ))))
    have h2 := norm_add_le
      ((∑ A ∈ Icc 1 X, ∑ u ∈ R A, P (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) / (X : ℂ) -
       (C : ℂ) * c 0)
      ((C : ℂ) * c 0 - (C : ℂ) * ∫ t in (0 : ℝ)..1, g (t : AddCircle (1 : ℝ)))
    linarith
  have hδbnd : δ * (C + 1) + C * δ ≤ ε / 2 := by
    dsimp only [δ]
    have hpos : 0 < C + 2 := by linarith
    have h1 : ε / (4 * (C + 2)) * (C + 1) + C * (ε / (4 * (C + 2))) =
        ε * (2 * C + 1) / (4 * (C + 2)) := by ring
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

/-- Real-valued version of weyl_continuous for continuous real functions with g 0 = g 1. -/
private lemma weyl_real_periodic (R : ℕ → Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ A, 1 ≤ A → ∀ u ∈ R A, u < 2 * A)
    (h0 : Tendsto (fun X : ℕ => ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X) atTop (𝓝 C))
    (hexp : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun X : ℕ =>
        (∑ A ∈ Icc 1 X, ∑ u ∈ R A,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
        atTop (𝓝 0))
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_eq : g 0 = g 1) :
    Tendsto (fun X : ℕ =>
      (∑ A ∈ Icc 1 X, ∑ u ∈ R A, g ((u : ℝ) / (2 * A))) / X)
      atTop (𝓝 (C * ∫ t in (0 : ℝ)..1, g t)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let gc : ℝ → ℂ := fun t => (g t : ℂ)
  have hgc_cont : Continuous gc := Complex.continuous_ofReal.comp hg_cont
  have hgc_eq : gc 0 = gc 1 := by simp [gc, hg_eq]
  let G : ContinuousMap (AddCircle (1 : ℝ)) ℂ :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 gc,
      AddCircle.liftIco_zero_continuous hgc_eq hgc_cont.continuousOn⟩
  have hwc := weyl_continuous R C hC h0 hexp G
  have hre := (Complex.continuous_re.tendsto _).comp hwc
  have hint_eq : (∫ t in (0 : ℝ)..1, G (t : AddCircle (1 : ℝ))) =
      ((∫ t in (0 : ℝ)..1, g t : ℝ) : ℂ) := by
    have hcongr : (∫ t in (0 : ℝ)..1, G (t : AddCircle (1 : ℝ))) = ∫ t in (0 : ℝ)..1, gc t := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht => ?_
      exact AddCircle.liftIco_zero_coe_apply (f := gc) (Set.Ioo_subset_Ico_self ht)
    rw [hcongr]
    exact intervalIntegral.integral_ofReal
  have hlim_re : (((C : ℂ) * ∫ t in (0 : ℝ)..1, G (t : AddCircle (1 : ℝ))).re) =
      C * ∫ t in (0 : ℝ)..1, g t := by
    rw [hint_eq]
    simp
  rw [hlim_re] at hre
  refine hre.congr fun X => ?_
  dsimp only [Function.comp_apply]
  have hXeq : ((∑ A ∈ Icc 1 X, ∑ u ∈ R A, G (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) /
      (X : ℂ)).re = (∑ A ∈ Icc 1 X, ∑ u ∈ R A, g ((u : ℝ) / (2 * A))) / X := by
    have hnum : (∑ A ∈ Icc 1 X, ∑ u ∈ R A, G (((u : ℝ) / (2 * A) : ℝ) : AddCircle (1 : ℝ))) =
        ((∑ A ∈ Icc 1 X, ∑ u ∈ R A, g ((u : ℝ) / (2 * A)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun A hA => ?_
      have hA1 : 1 ≤ A := (mem_Icc.mp hA).1
      refine Finset.sum_congr rfl fun u hu => ?_
      have huLt : u < 2 * A := hR A hA1 u hu
      have hmem : (u : ℝ) / (2 * A) ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by positivity : (0 : ℝ) < 2 * A)]
        exact_mod_cast huLt
      exact AddCircle.liftIco_zero_coe_apply (f := gc) hmem
    rw [hnum]
    rw [show ((X : ℕ) : ℂ) = (((X : ℕ) : ℝ) : ℂ) by simp, ← Complex.ofReal_div, Complex.ofReal_re]
  exact hXeq

/-- Weyl criterion for intervals [0, b) with 0 <= b <= 1. -/
theorem weyl_Ico_zero (R : ℕ → Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ A, 1 ≤ A → ∀ u ∈ R A, u < 2 * A)
    (h0 : Tendsto (fun X : ℕ => ((∑ A ∈ Icc 1 X, (R A).card : ℕ) : ℝ) / X) atTop (𝓝 C))
    (hexp : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun X : ℕ =>
        (∑ A ∈ Icc 1 X, ∑ u ∈ R A,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
        atTop (𝓝 0))
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Tendsto (fun X : ℕ =>
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X)
      atTop (𝓝 (C * b)) := by
  by_cases hbz : b = 0
  · subst hbz
    rw [mul_zero]
    have hzero : (fun X : ℕ =>
        ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < 0)).card : ℕ) : ℝ) / X) =
        fun _ => 0 := by
      ext X
      have hsum0 : ∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < 0)).card = 0 := by
        refine Finset.sum_eq_zero fun A _ => ?_
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _
        exact not_lt_of_ge (by positivity : (0 : ℝ) ≤ (u : ℝ) / (2 * A))
      simp [hsum0]
    rw [hzero]
    exact tendsto_const_nhds
  by_cases hbo : b = 1
  · subst hbo
    rw [mul_one]
    refine h0.congr fun X => ?_
    congr 2
    refine Finset.sum_congr rfl fun A hA => ?_
    have hA1 : 1 ≤ A := (mem_Icc.mp hA).1
    congr 1
    symm
    rw [Finset.filter_eq_self]
    intro u hu
    rw [div_lt_one (by positivity : (0 : ℝ) < 2 * A)]
    exact_mod_cast hR A hA1 u hu
  have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
  have hb_lt : b < 1 := lt_of_le_of_ne hb1 hbo
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (min (b / 4) ((1 - b) / 4)) (ε / (8 * (C + 1)))
  have hδpos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hδb : 2 * δ < b := by
    have : δ ≤ b / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ1b : 2 * δ < 1 - b := by
    have : δ ≤ (1 - b) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hCδ : 2 * C * δ < ε / 2 := by
    have h1 : δ ≤ ε / (8 * (C + 1)) := min_le_right _ _
    have h2 : 2 * C * δ ≤ 2 * C * (ε / (8 * (C + 1))) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 2 * C * (ε / (8 * (C + 1))) < ε / 2 := by
      have : 0 < C + 1 := by linarith
      rw [show 2 * C * (ε / (8 * (C + 1))) = (2 * C * ε) / (8 * (C + 1)) by ring,
        div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  -- Lower continuous 1-periodic bump gLo <= 1_{[0, b)}
  let gLo : ℝ → ℝ := fun t => max 0 (min 1 (min (t / δ) ((b - t) / δ)))
  have hgLo_cont : Continuous gLo := by fun_prop
  have hgLo_eq : gLo 0 = gLo 1 := by
    dsimp only [gLo]
    have h0' : min (0 / δ) ((b - 0) / δ) ≤ 0 := by simp
    have h1' : min (1 / δ) ((b - 1) / δ) ≤ 0 :=
      (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le)
    rw [max_eq_left ((min_le_right _ _).trans h0'), max_eq_left ((min_le_right _ _).trans h1')]
  have hgLo_nonneg : ∀ t, 0 ≤ gLo t := fun t => le_max_left _ _
  have hgLo_le_ind : ∀ t, 0 ≤ t → t < 1 → gLo t ≤ if t < b then 1 else 0 := by
    intro t _ _
    dsimp only [gLo]
    split_ifs with htb
    · exact max_le (by norm_num) (min_le_left _ _)
    · have hle : (b - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le
      exact max_le le_rfl ((min_le_right _ _).trans ((min_le_right _ _).trans hle))
  have hgLo_int : b - 2 * δ ≤ ∫ t in (0 : ℝ)..1, gLo t := by
    have hci : ∀ a c : ℝ, IntervalIntegrable gLo MeasureTheory.volume a c :=
      fun a c => hgLo_cont.intervalIntegrable a c
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci 0 δ) (hci δ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hci δ (b - δ)) (hci (b - δ) 1)]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..δ, gLo t :=
      intervalIntegral.integral_nonneg hδpos.le (fun t _ => hgLo_nonneg t)
    have h3 : 0 ≤ ∫ t in (b - δ)..1, gLo t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => hgLo_nonneg t)
    have h2 : b - 2 * δ ≤ ∫ t in δ..(b - δ), gLo t := by
      have hconst : (∫ _t in δ..(b - δ), (1 : ℝ)) = b - 2 * δ := by
        simp; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hci _ _) ?_
      intro t ht
      dsimp only [gLo]
      have ha : 1 ≤ t / δ := (one_le_div hδpos).mpr ht.1
      have hb' : 1 ≤ (b - t) / δ := (one_le_div hδpos).mpr (by linarith [ht.2])
      exact le_max_of_le_right (le_min le_rfl (le_min ha hb'))
    linarith
  -- Upper continuous 1-periodic bump 1_{[0, b)} <= gHi
  let gHi : ℝ → ℝ := fun t => max 0 (min 1 (max ((b + δ - t) / δ) ((t - (1 - δ)) / δ)))
  have hgHi_cont : Continuous gHi := by fun_prop
  have hgHi_eq : gHi 0 = gHi 1 := by
    dsimp only [gHi]
    have h0' : 1 ≤ max ((b + δ - 0) / δ) ((0 - (1 - δ)) / δ) :=
      le_max_of_le_left ((one_le_div hδpos).mpr (by linarith))
    have h1' : 1 ≤ max ((b + δ - 1) / δ) ((1 - (1 - δ)) / δ) :=
      le_max_of_le_right ((one_le_div hδpos).mpr (by linarith))
    rw [min_eq_left h0', min_eq_left h1']
  have hgHi_le_one : ∀ t, gHi t ≤ 1 := fun t => max_le (by norm_num) (min_le_left _ _)
  have hgHi_ge_ind : ∀ t, 0 ≤ t → t < 1 → (if t < b then (1 : ℝ) else 0) ≤ gHi t := by
    intro t _ _
    dsimp only [gHi]
    split_ifs with htb
    · have hge : 1 ≤ (b + δ - t) / δ := (one_le_div hδpos).mpr (by linarith)
      exact le_max_of_le_right (le_min le_rfl (le_max_of_le_left hge))
    · exact le_max_left _ _
  have hgHi_int : (∫ t in (0 : ℝ)..1, gHi t) ≤ b + 2 * δ := by
    have hci : ∀ a c : ℝ, IntervalIntegrable gHi MeasureTheory.volume a c :=
      fun a c => hgHi_cont.intervalIntegrable a c
    rw [← intervalIntegral.integral_add_adjacent_intervals (hci 0 (b + δ)) (hci (b + δ) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hci (b + δ) (1 - δ)) (hci (1 - δ) 1)]
    have h1 : (∫ t in (0 : ℝ)..(b + δ), gHi t) ≤ b + δ := by
      calc
        (∫ t in (0 : ℝ)..(b + δ), gHi t)
          ≤ ∫ _t in (0 : ℝ)..(b + δ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hci _ _) intervalIntegrable_const
              (fun t _ => hgHi_le_one t)
        _ = b + δ := by simp
    have h3 : (∫ t in (1 - δ)..1, gHi t) ≤ δ := by
      calc
        (∫ t in (1 - δ)..1, gHi t)
          ≤ ∫ _t in (1 - δ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hci _ _) intervalIntegrable_const
              (fun t _ => hgHi_le_one t)
        _ = δ := by simp
    have h2 : (∫ t in (b + δ)..(1 - δ), gHi t) ≤ 0 := by
      calc
        (∫ t in (b + δ)..(1 - δ), gHi t)
          ≤ ∫ _t in (b + δ)..(1 - δ), (0 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hci _ _) intervalIntegrable_const fun t ht => by
              dsimp only [gHi]
              have ha : (b + δ - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hδpos.le
              have hb' : (t - (1 - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hδpos.le
              exact max_le le_rfl ((min_le_right _ _).trans (max_le ha hb'))
        _ = 0 := by simp
    linarith
  have hLo_lim := (Metric.tendsto_nhds.mp (weyl_real_periodic R C hC hR h0 hexp gLo hgLo_cont hgLo_eq))
    (ε / 2) (by linarith)
  have hHi_lim := (Metric.tendsto_nhds.mp (weyl_real_periodic R C hC hR h0 hexp gHi hgHi_cont hgHi_eq))
    (ε / 2) (by linarith)
  filter_upwards [hLo_lim, hHi_lim, eventually_ge_atTop 1] with X hLoX hHiX hX1
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hsum_cast :
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) =
      ∑ A ∈ Icc 1 X, ∑ u ∈ R A, (if (u : ℝ) / (2 * A) < b then (1 : ℝ) else 0) := by
    push_cast
    refine Finset.sum_congr rfl fun A _ => ?_
    simp [Finset.sum_boole]
  have hLo_le :
      (∑ A ∈ Icc 1 X, ∑ u ∈ R A, gLo ((u : ℝ) / (2 * A))) / X ≤
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X := by
    rw [hsum_cast]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun u hu => ?_
    have hA1 : 1 ≤ A := (mem_Icc.mp hA).1
    exact hgLo_le_ind _ (by positivity) (by rw [div_lt_one (by positivity)]; exact_mod_cast hR A hA1 u hu)
  have hHi_ge :
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X ≤
      (∑ A ∈ Icc 1 X, ∑ u ∈ R A, gHi ((u : ℝ) / (2 * A))) / X := by
    rw [hsum_cast]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun u hu => ?_
    have hA1 : 1 ≤ A := (mem_Icc.mp hA).1
    exact hgHi_ge_ind _ (by positivity) (by rw [div_lt_one (by positivity)]; exact_mod_cast hR A hA1 u hu)
  rw [Real.dist_eq] at hLoX hHiX ⊢
  have h1 := (abs_lt.mp hLoX).1
  have h2 := (abs_lt.mp hHiX).2
  have hC1 : C * (b - 2 * δ) ≤ C * ∫ t in (0 : ℝ)..1, gLo t := mul_le_mul_of_nonneg_left hgLo_int hC
  have hC2 : C * ∫ t in (0 : ℝ)..1, gHi t ≤ C * (b + 2 * δ) := mul_le_mul_of_nonneg_left hgHi_int hC
  rw [abs_lt]
  constructor <;> linarith

/-- Interval equidistribution on [α, β) for 0 <= α <= β <= 1. -/
theorem weyl_Ico (R : ℕ → Finset ℕ) (C : ℝ)
    (hIco0 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      Tendsto (fun X : ℕ =>
        ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X)
        atTop (𝓝 (C * b)))
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Tendsto (fun X : ℕ =>
      ((∑ A ∈ Icc 1 X,
        ((R A).filter (fun u : ℕ => α ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < β)).card : ℕ) : ℝ) / X)
      atTop (𝓝 (C * (β - α))) := by
  have hsub := (hIco0 β (hα.trans hαβ) hβ).sub (hIco0 α hα (hαβ.trans hβ))
  rw [show C * β - C * α = C * (β - α) by ring] at hsub
  refine hsub.congr fun X => ?_
  rw [← sub_div]
  congr 1
  have hadd : ∀ A : ℕ,
      ((R A).filter (fun u : ℕ => α ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < β)).card +
      ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < α)).card =
      ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < β)).card := by
    intro A
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨hu, _, hlt⟩ | ⟨hu, hlt⟩)
        · exact ⟨hu, hlt⟩
        · exact ⟨hu, hlt.trans_le hαβ⟩
      · rintro ⟨hu, hlt⟩
        by_cases h : (u : ℝ) / (2 * A) < α
        · exact Or.inr ⟨hu, h⟩
        · exact Or.inl ⟨hu, not_lt.mp h, hlt⟩
    · refine disjoint_left.mpr fun u h1 h2 => ?_
      linarith [(mem_filter.mp h1).2.1, (mem_filter.mp h2).2]
  have hsum :
      (∑ A ∈ Icc 1 X,
        ((R A).filter (fun u : ℕ => α ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < β)).card) +
      (∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < α)).card) =
      ∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < β)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => hadd A
  have hcast :
      ((∑ A ∈ Icc 1 X,
        ((R A).filter (fun u : ℕ => α ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < β)).card : ℕ) : ℝ) +
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < α)).card : ℕ) : ℝ) =
      ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < β)).card : ℕ) : ℝ) := by
    exact_mod_cast hsum
  linarith

/-- Scaled rectangle limit: A in [1, floor(c*X)] and u/(2A) in [α, β). -/
private lemma rect_tendsto (R : ℕ → Finset ℕ) (C : ℝ)
    (hIco0 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      Tendsto (fun X : ℕ =>
        ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X)
        atTop (𝓝 (C * b)))
    (α β c : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) (hc0 : 0 ≤ c) :
    Tendsto (fun X : ℕ =>
      ((∑ A ∈ Icc 1 ⌊c * X⌋₊,
        ((R A).filter (fun u : ℕ => α ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < β)).card : ℕ) : ℝ) / X)
      atTop (𝓝 (C * c * (β - α))) := by
  by_cases hcz : c = 0
  · subst hcz
    simp
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcz)
  have hfloor_top : Tendsto (fun X : ℕ => ⌊c * X⌋₊) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / c)
    refine ⟨N, fun X hX => ?_⟩
    exact Nat.le_floor (by
      have h1 : (M : ℝ) / c < (X : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hX)
      have h2 := ((div_lt_iff₀ hcpos).mp h1).le
      linarith)
  have hratio : Tendsto (fun X : ℕ => (⌊c * X⌋₊ : ℝ) / X) atTop (𝓝 c) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop (max N 1)] with X hX
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast le_trans (le_max_right N 1) hX
    have hXN : (N : ℝ) ≤ X := by exact_mod_cast le_trans (le_max_left N 1) hX
    have hfl1 : (⌊c * X⌋₊ : ℝ) ≤ c * X := Nat.floor_le (by positivity)
    have hfl2 : c * X - 1 < (⌊c * X⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (c * X)
      linarith
    have hdiv1 : (⌊c * X⌋₊ : ℝ) / X ≤ c := by
      rw [div_le_iff₀ (by linarith)]
      exact hfl1
    have hdiv2 : c - 1 / X < (⌊c * X⌋₊ : ℝ) / X := by
      rw [lt_div_iff₀ (by linarith)]
      have : (c - 1 / X) * X = c * X - 1 := by field_simp
      linarith
    have h1X : 1 / (X : ℝ) < ε := by
      rw [div_lt_iff₀ (by linarith)]
      have h2 : 1 / ε < (X : ℝ) := lt_of_lt_of_le hN hXN
      have h3 := (div_lt_iff₀ hε).mp h2
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcomp := (weyl_Ico R C hIco0 α β hα hαβ hβ).comp hfloor_top
  have hmul := hcomp.mul hratio
  rw [show C * (β - α) * c = C * c * (β - α) by ring] at hmul
  refine hmul.congr' ?_
  filter_upwards [hfloor_top.eventually_ge_atTop 1] with X hfl
  have hfl_ne : (⌊c * X⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (show ⌊c * X⌋₊ ≠ 0 by omega)
  dsimp only [Function.comp_apply]
  field_simp [hfl_ne]

/-- Generic curved-sector transfer (Triples.tex Sec 5): from interval equidistribution
on [0, b) to the weighted curved region A < X * f(u / (2*A)). -/
theorem sector_transfer (R : ℕ → Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ A, 1 ≤ A → ∀ u ∈ R A, u < 2 * A)
    (hIco0 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      Tendsto (fun X : ℕ =>
        ((∑ A ∈ Icc 1 X, ((R A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X)
        atTop (𝓝 (C * b)))
    (d₀ : ℕ) (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (f : ℝ → ℝ) (hf_cont : Continuous f) (hf_bnd : ∀ y ∈ Set.Icc 0 b, 0 < f y ∧ f y ≤ 1) :
    Tendsto (fun X : ℕ =>
      (((Icc 1 X ×ˢ range (2 * X)).filter (fun z : ℕ × ℕ =>
        d₀ ≤ 2 * z.1 ∧ z.2 ∈ R z.1 ∧
        (z.2 : ℝ) / (2 * z.1) < b ∧
        (z.1 : ℝ) < X * f ((z.2 : ℝ) / (2 * z.1)))).card : ℝ) / X)
      atTop (𝓝 (C * ∫ y in (0 : ℝ)..b, f y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (8 * (C + 1) * (b + 1))
  have hηpos : 0 < η := by dsimp only [η]; positivity
  have huc : UniformContinuousOn f (Set.Icc 0 b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hηpos
  obtain ⟨N, hN⟩ := exists_nat_gt (b / δ)
  let M : ℕ := max N 1
  have hMpos : 0 < M := by dsimp only [M]; omega
  have hMposR : (0 : ℝ) < M := by exact_mod_cast hMpos
  let h : ℝ := b / M
  have hhpos : 0 < h := div_pos hb0 hMposR
  have hhδ : h < δ := by
    dsimp only [h]
    rw [div_lt_iff₀ hMposR]
    have h1 : b / δ < (M : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
    have h2 := (div_lt_iff₀ hδpos).mp h1
    linarith
  let y : ℕ → ℝ := fun j => (j : ℝ) * h
  have hy_mem : ∀ j ≤ M, y j ∈ Set.Icc (0 : ℝ) b := by
    intro j hj
    refine ⟨by dsimp only [y]; positivity, ?_⟩
    dsimp only [y, h]
    calc
      (j : ℝ) * (b / M) ≤ (M : ℝ) * (b / M) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hhpos.le
      _ = b := by field_simp [hMposR.ne']
  have hy_M : y M = b := by dsimp only [y, h]; field_simp [hMposR.ne']
  have hy_0 : y 0 = 0 := by simp [y]
  have hy_step : ∀ j, y (j + 1) - y j = h := by
    intro j; dsimp only [y]; push_cast; ring
  -- Oscillation bound on each subinterval [y j, y (j+1)]
  have hosc : ∀ j ∈ range M, ∀ t ∈ Set.Icc (y j) (y (j + 1)), |f t - f (y j)| < η := by
    intro j hj t ht
    have hjlt : j < M := mem_range.mp hj
    have htIcc : t ∈ Set.Icc (0 : ℝ) b :=
      ⟨(hy_mem j hjlt.le).1.trans ht.1, ht.2.trans (hy_mem (j + 1) hjlt).2⟩
    have hdist : dist t (y j) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      calc
        t - y j ≤ y (j + 1) - y j := sub_le_sub_right ht.2 _
        _ = h := hy_step j
        _ < δ := hhδ
    simpa [Real.dist_eq] using hδ t htIcc (y j) (hy_mem j hjlt.le) hdist
  let hi : ℕ → ℝ := fun j => min 1 (f (y j) + η)
  let lo : ℕ → ℝ := fun j => max 0 (f (y j) - 2 * η)
  have hhi_nonneg : ∀ j ∈ range M, 0 ≤ hi j := by
    intro j hj
    exact le_min (by norm_num) (by linarith [(hf_bnd (y j) (hy_mem j (mem_range.mp hj).le)).1])
  have hlo_nonneg : ∀ j, 0 ≤ lo j := fun j => le_max_left _ _
  -- Riemann sum bounds vs integral
  have hint_split : (∫ t in (0 : ℝ)..b, f t) = ∑ j ∈ range M, ∫ t in y j..y (j + 1), f t := by
    rw [← hy_0, ← hy_M]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ => hf_cont.intervalIntegrable (y j) (y (j + 1)))).symm
  have hhi_sum : ∑ j ∈ range M, hi j * h ≤ (∫ t in (0 : ℝ)..b, f t) + 2 * b * η := by
    rw [hint_split]
    have h1 : ∑ j ∈ range M, hi j * h ≤ ∑ j ∈ range M, ((∫ t in y j..y (j + 1), f t) + 2 * η * h) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hconst : (∫ _t in y j..y (j + 1), hi j) = hi j * h := by
        simp [hy_step j, mul_comm]
      have hconst2 : (∫ _t in y j..y (j + 1), (2 * η : ℝ)) = 2 * η * h := by
        simp [hy_step j]; ring
      rw [← hconst, ← hconst2, ← intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _)
        intervalIntegrable_const]
      refine intervalIntegral.integral_mono_on (by linarith [hy_step j])
        intervalIntegrable_const ((hf_cont.intervalIntegrable _ _).add intervalIntegrable_const) ?_
      intro t ht
      have ho := (abs_lt.mp (hosc j hj t ht)).1
      have hle : hi j ≤ f (y j) + η := min_le_right _ _
      linarith
    calc
      _ ≤ _ := h1
      _ = (∑ j ∈ range M, ∫ t in y j..y (j + 1), f t) + ∑ _j ∈ range M, (2 * η * h) :=
        Finset.sum_add_distrib
      _ = (∑ j ∈ range M, ∫ t in y j..y (j + 1), f t) + 2 * b * η := by
        simp [h]
        field_simp [hMposR.ne']
  have hlo_sum : (∫ t in (0 : ℝ)..b, f t) - 3 * b * η ≤ ∑ j ∈ range M, lo j * h := by
    rw [hint_split]
    have h1 : ∑ j ∈ range M, ((∫ t in y j..y (j + 1), f t) - 3 * η * h) ≤ ∑ j ∈ range M, lo j * h := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hconst : (∫ _t in y j..y (j + 1), lo j) = lo j * h := by
        simp [hy_step j, mul_comm]
      have hconst2 : (∫ _t in y j..y (j + 1), (3 * η : ℝ)) = 3 * η * h := by
        simp [hy_step j]; ring
      rw [← hconst, ← hconst2, ← intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
        intervalIntegrable_const]
      refine intervalIntegral.integral_mono_on (by linarith [hy_step j])
        ((hf_cont.intervalIntegrable _ _).sub intervalIntegrable_const) intervalIntegrable_const ?_
      intro t ht
      have ho := (abs_lt.mp (hosc j hj t ht)).2
      have hge : f (y j) - 2 * η ≤ lo j := le_max_right _ _
      linarith
    have h2 : ∑ j ∈ range M, ((∫ t in y j..y (j + 1), f t) - 3 * η * h) =
        (∑ j ∈ range M, ∫ t in y j..y (j + 1), f t) - 3 * b * η := by
      rw [Finset.sum_sub_distrib]
      simp [h]
      field_simp [hMposR.ne']
    linarith
  -- Limits of the upper and lower step-rectangle sums
  let Usum : ℕ → ℝ := fun X =>
    (∑ j ∈ range M,
      ((∑ A ∈ Icc 1 ⌊hi j * X⌋₊,
        ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card : ℕ) : ℝ)) / X
  let Lsum : ℕ → ℝ := fun X =>
    (∑ j ∈ range M,
      ((∑ A ∈ Icc 1 ⌊lo j * X⌋₊,
        ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card : ℕ) : ℝ)) / X
  have hU_tendsto : Tendsto Usum atTop (𝓝 (C * ∑ j ∈ range M, hi j * h)) := by
    have h1 : Tendsto (fun X : ℕ => ∑ j ∈ range M,
        ((∑ A ∈ Icc 1 ⌊hi j * X⌋₊,
          ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card : ℕ) : ℝ) / X)
        atTop (𝓝 (∑ j ∈ range M, C * hi j * (y (j + 1) - y j))) := by
      refine tendsto_finsetSum (range M) fun j hj => ?_
      have hjlt : j < M := mem_range.mp hj
      exact rect_tendsto R C hIco0 (y j) (y (j + 1)) (hi j)
        (hy_mem j hjlt.le).1 (by linarith [hy_step j]) ((hy_mem (j + 1) hjlt).2.trans hb1)
        (hhi_nonneg j hj)
    have hlim : ∑ j ∈ range M, C * hi j * (y (j + 1) - y j) = C * ∑ j ∈ range M, hi j * h := by
      simp_rw [hy_step, mul_assoc, ← Finset.mul_sum]
    rw [hlim] at h1
    refine h1.congr fun X => ?_
    dsimp only [Usum]
    rw [Finset.sum_div]
  have hL_tendsto : Tendsto Lsum atTop (𝓝 (C * ∑ j ∈ range M, lo j * h)) := by
    have h1 : Tendsto (fun X : ℕ => ∑ j ∈ range M,
        ((∑ A ∈ Icc 1 ⌊lo j * X⌋₊,
          ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card : ℕ) : ℝ) / X)
        atTop (𝓝 (∑ j ∈ range M, C * lo j * (y (j + 1) - y j))) := by
      refine tendsto_finsetSum (range M) fun j hj => ?_
      have hjlt : j < M := mem_range.mp hj
      exact rect_tendsto R C hIco0 (y j) (y (j + 1)) (lo j)
        (hy_mem j hjlt.le).1 (by linarith [hy_step j]) ((hy_mem (j + 1) hjlt).2.trans hb1)
        (hlo_nonneg j)
    have hlim : ∑ j ∈ range M, C * lo j * (y (j + 1) - y j) = C * ∑ j ∈ range M, lo j * h := by
      simp_rw [hy_step, mul_assoc, ← Finset.mul_sum]
    rw [hlim] at h1
    refine h1.congr fun X => ?_
    dsimp only [Lsum]
    rw [Finset.sum_div]
  -- Finite small-A tail bound (2*A < d₀)
  let smallCap : ℕ := ∑ A ∈ Icc 1 d₀, (R A).card
  obtain ⟨X_tail, hX_tail⟩ := exists_nat_gt ((smallCap : ℝ) / (ε / 4))
  obtain ⟨X_eta, hX_eta⟩ := exists_nat_gt (1 / η)
  have hU_ev := (Metric.tendsto_nhds.mp hU_tendsto) (ε / 4) (by linarith)
  have hL_ev := (Metric.tendsto_nhds.mp hL_tendsto) (ε / 4) (by linarith)
  filter_upwards [hU_ev, hL_ev, eventually_ge_atTop (max (max X_tail X_eta) 1)] with X hUX hLX hXbig
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hXbig
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hX_eta' : 1 / η < (X : ℝ) :=
    lt_of_lt_of_le hX_eta (by exact_mod_cast le_trans (le_max_right X_tail X_eta) (le_trans (le_max_left _ _) hXbig))
  have hX_tail' : (smallCap : ℝ) / X < ε / 4 := by
    have h1 : (smallCap : ℝ) / (ε / 4) < (X : ℝ) :=
      lt_of_lt_of_le hX_tail (by exact_mod_cast le_trans (le_max_left X_tail X_eta) (le_trans (le_max_left _ _) hXbig))
    have h2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 4)).mp h1
    exact (div_lt_iff₀ hXpos).mpr (by linarith)
  let S_tgt := (Icc 1 X ×ˢ range (2 * X)).filter (fun z : ℕ × ℕ =>
    d₀ ≤ 2 * z.1 ∧ z.2 ∈ R z.1 ∧
    (z.2 : ℝ) / (2 * z.1) < b ∧
    (z.1 : ℝ) < X * f ((z.2 : ℝ) / (2 * z.1)))
  -- Upper comparison: S_tgt.card <= Usum numerator
  have hU_le : (S_tgt.card : ℝ) / X ≤ Usum X := by
    dsimp only [Usum]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    rw [← Nat.cast_sum]
    refine Nat.cast_le.mpr ?_
    let PieceU : ℕ → Finset (ℕ × ℕ) := fun j =>
      (Icc 1 ⌊hi j * X⌋₊).biUnion fun A =>
        ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).image
          (fun u => (A, u))
    have hsub : S_tgt ⊆ (range M).biUnion PieceU := by
      rintro ⟨A, u⟩ hz
      simp only [S_tgt, mem_filter, mem_product, mem_Icc, mem_range] at hz
      obtain ⟨⟨⟨hA1, hAX⟩, _⟩, _, huR, hub, hAf⟩ := hz
      let t : ℝ := (u : ℝ) / (2 * A)
      have ht0 : 0 ≤ t := by dsimp only [t]; positivity
      have htb : t < b := hub
      let j : ℕ := ⌊t / h⌋₊
      have hjM : j < M := by
        have h1 : t / h < (M : ℝ) := by
          dsimp only [h]
          rw [div_div_eq_mul_div, div_lt_iff₀ hb0]
          nlinarith
        exact (Nat.floor_lt (div_nonneg ht0 hhpos.le)).mpr h1
      have hyj_le : y j ≤ t := by
        dsimp only [y, j]
        exact (le_div_iff₀ hhpos).mp (Nat.floor_le (div_nonneg ht0 hhpos.le))
      have ht_lt : t < y (j + 1) := by
        dsimp only [y, j]
        have := Nat.lt_floor_add_one (t / h)
        have h2 := (div_lt_iff₀ hhpos).mp this
        push_cast
        linarith
      have hosc_t := (abs_lt.mp (hosc j (mem_range.mpr hjM) t ⟨hyj_le, ht_lt.le⟩)).2
      have hAhi : A ≤ ⌊hi j * X⌋₊ := by
        refine Nat.le_floor ?_
        have h1 : (A : ℝ) ≤ (X : ℝ) := by exact_mod_cast hAX
        have h2 : (A : ℝ) ≤ (f (y j) + η) * X := by
          have : f t < f (y j) + η := by linarith
          nlinarith
        dsimp only [hi]
        by_cases hmin : (1 : ℝ) ≤ f (y j) + η
        · rw [min_eq_left hmin]; linarith
        · rw [min_eq_right (le_of_not_ge hmin)]; exact h2
      refine mem_biUnion.mpr ⟨j, mem_range.mpr hjM, mem_biUnion.mpr ⟨A, mem_Icc.mpr ⟨hA1, hAhi⟩, ?_⟩⟩
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨huR, hyj_le, ht_lt⟩, rfl⟩
    calc
      S_tgt.card ≤ ((range M).biUnion PieceU).card := card_le_card hsub
      _ ≤ ∑ j ∈ range M, (PieceU j).card := card_biUnion_le
      _ ≤ ∑ j ∈ range M, ∑ A ∈ Icc 1 ⌊hi j * X⌋₊,
            ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact card_biUnion_le.trans (Finset.sum_le_sum fun A _ => card_image_le)
  -- Lower comparison: Lsum numerator <= S_tgt.card + smallCap
  have hL_le : Lsum X ≤ (S_tgt.card : ℝ) / X + (smallCap : ℝ) / X := by
    dsimp only [Lsum]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    rw [← Nat.cast_sum, ← Nat.cast_add]
    refine Nat.cast_le.mpr ?_
    let PieceL : ℕ → Finset (ℕ × ℕ) := fun j =>
      (Icc 1 ⌊lo j * X⌋₊).biUnion fun A =>
        ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).image
          (fun u => (A, u))
    let SmallSet : Finset (ℕ × ℕ) :=
      (Icc 1 d₀).biUnion fun A => (R A).image (fun u => (A, u))
    have hSmallCard : SmallSet.card ≤ smallCap :=
      card_biUnion_le.trans (Finset.sum_le_sum fun A _ => card_image_le)
    have hPieceCard : ∀ j ∈ range M,
        (PieceL j).card = ∑ A ∈ Icc 1 ⌊lo j * X⌋₊,
          ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card := by
      intro j _
      rw [card_biUnion]
      · refine Finset.sum_congr rfl fun A _ => ?_
        exact card_image_of_injective _ (fun u₁ u₂ h => congrArg Prod.snd h)
      · intro A₁ _ A₂ _ hne
        refine disjoint_left.mpr fun z h1 h2 => ?_
        obtain ⟨u₁, _, rfl⟩ := mem_image.mp h1
        obtain ⟨u₂, _, heq⟩ := mem_image.mp h2
        exact hne (congrArg Prod.fst heq.symm)
    have hDisjL : Set.PairwiseDisjoint (↑(range M) : Set ℕ) PieceL := by
      intro j₁ hj₁ j₂ hj₂ hne
      refine disjoint_left.mpr fun z h1 h2 => ?_
      obtain ⟨A₁, _, hz1⟩ := mem_biUnion.mp h1
      obtain ⟨u₁, hu₁, rfl⟩ := mem_image.mp hz1
      obtain ⟨A₂, _, hz2⟩ := mem_biUnion.mp h2
      obtain ⟨u₂, hu₂, heq⟩ := mem_image.mp hz2
      have hAeq : A₁ = A₂ := congrArg Prod.fst heq.symm
      have hueq : u₁ = u₂ := congrArg Prod.snd heq.symm
      subst hAeq; subst hueq
      have ht1 := (mem_filter.mp hu₁).2
      have ht2 := (mem_filter.mp hu₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : y (j₁ + 1) ≤ y j₂ := by
          dsimp only [y]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hhpos.le
        linarith
      · have hle : y (j₂ + 1) ≤ y j₁ := by
          dsimp only [y]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hhpos.le
        linarith
    have hsubL : (range M).biUnion PieceL ⊆ S_tgt ∪ SmallSet := by
      intro z hz
      obtain ⟨j, hj, hzp⟩ := mem_biUnion.mp hz
      obtain ⟨A, hA, hzi⟩ := mem_biUnion.mp hzp
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hzi
      obtain ⟨hA1, hAlo⟩ := mem_Icc.mp hA
      obtain ⟨huR, hyj_le, ht_lt⟩ := mem_filter.mp hu
      by_cases hd0 : d₀ ≤ 2 * A
      · refine mem_union.mpr (.inl ?_)
        have hjlt : j < M := mem_range.mp hj
        have hlo_le_one : lo j ≤ 1 := by
          have hf1 := (hf_bnd (y j) (hy_mem j hjlt.le)).2
          exact max_le (by norm_num) (by linarith)
        have hAX : A ≤ X := by
          have hAloR : (A : ℝ) ≤ (⌊lo j * X⌋₊ : ℝ) := by exact_mod_cast hAlo
          have h1 : (A : ℝ) ≤ lo j * X := hAloR.trans (Nat.floor_le (by positivity))
          have h2 : lo j * X ≤ 1 * X := mul_le_mul_of_nonneg_right hlo_le_one hXpos.le
          exact Nat.cast_le.mp (h1.trans (by linarith))
        have huRange : u < 2 * X := lt_of_lt_of_le (hR A hA1 u huR) (by omega)
        have htb : (u : ℝ) / (2 * A) < b := by
          calc
            (u : ℝ) / (2 * A) < y (j + 1) := ht_lt
            _ ≤ b := (hy_mem (j + 1) hjlt).2
        have hAf : (A : ℝ) < X * f ((u : ℝ) / (2 * A)) := by
          have hAloR : (A : ℝ) ≤ (⌊lo j * X⌋₊ : ℝ) := by exact_mod_cast hAlo
          have hA_le_lo : (A : ℝ) ≤ lo j * X := hAloR.trans (Nat.floor_le (by positivity))
          have hlo_pos : 0 < lo j := by
            by_contra hle
            have hlo0 : lo j = 0 := le_antisymm (not_lt.mp hle) (hlo_nonneg j)
            rw [hlo0, zero_mul] at hA_le_lo
            have : (1 : ℝ) ≤ A := by exact_mod_cast hA1
            linarith
          have hlo_eq : lo j = f (y j) - 2 * η := by
            dsimp only [lo] at hlo_pos ⊢
            exact max_eq_right (by by_contra hle; simp [max_eq_left (le_of_not_ge hle)] at hlo_pos)
          have hosc_t := (abs_lt.mp (hosc j hj ((u : ℝ) / (2 * A)) ⟨hyj_le, ht_lt.le⟩)).1
          have hlt_f : lo j < f ((u : ℝ) / (2 * A)) := by linarith
          calc
            (A : ℝ) ≤ lo j * X := hA_le_lo
            _ < f ((u : ℝ) / (2 * A)) * X := mul_lt_mul_of_pos_right hlt_f hXpos
            _ = X * f ((u : ℝ) / (2 * A)) := mul_comm _ _
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hA1, hAX⟩, mem_range.mpr huRange⟩,
          hd0, huR, htb, hAf⟩
      · refine mem_union.mpr (.inr ?_)
        have hAd0 : A ≤ d₀ := by omega
        exact mem_biUnion.mpr ⟨A, mem_Icc.mpr ⟨hA1, hAd0⟩, mem_image.mpr ⟨u, huR, rfl⟩⟩
    calc
      ∑ j ∈ range M, ∑ A ∈ Icc 1 ⌊lo j * X⌋₊,
          ((R A).filter (fun u : ℕ => y j ≤ (u : ℝ) / (2 * A) ∧ (u : ℝ) / (2 * A) < y (j + 1))).card
        = ∑ j ∈ range M, (PieceL j).card := Finset.sum_congr rfl (fun j hj => (hPieceCard j hj).symm)
      _ = ((range M).biUnion PieceL).card := (card_biUnion hDisjL).symm
      _ ≤ (S_tgt ∪ SmallSet).card := card_le_card hsubL
      _ ≤ S_tgt.card + SmallSet.card := card_union_le _ _
      _ ≤ S_tgt.card + smallCap := Nat.add_le_add_left hSmallCard _
  -- Combine all bounds
  rw [Real.dist_eq] at hUX hLX ⊢
  have h1 := (abs_lt.mp hUX).2
  have h2 := (abs_lt.mp hLX).1
  have hC1 : C * ∑ j ∈ range M, hi j * h ≤ C * ((∫ t in (0 : ℝ)..b, f t) + 2 * b * η) :=
    mul_le_mul_of_nonneg_left hhi_sum hC
  have hC2 : C * ((∫ t in (0 : ℝ)..b, f t) - 3 * b * η) ≤ C * ∑ j ∈ range M, lo j * h :=
    mul_le_mul_of_nonneg_left hlo_sum hC
  have hηerr : 3 * C * b * η ≤ ε / 2 := by
    dsimp only [η]
    have : 0 < (C + 1) * (b + 1) := by positivity
    rw [show 3 * C * b * (ε / (8 * (C + 1) * (b + 1))) =
        (3 * C * b * ε) / (8 * ((C + 1) * (b + 1))) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  rw [abs_lt]
  constructor <;> linarith

/-! === Exact congruence parametrization for d = 1 (adapted from oeis-a121083.R1) === -/

private lemma angular_iff (A u : ℕ) (h : 0 < A) :
    (u : ℝ) / (2 * A) < √2 / 2 ↔ u ^ 2 < 2 * A ^ 2 := by
  have eq : (u : ℝ) / (2 * A) = (u / A : ℝ) / 2 := by field_simp
  rw [eq, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    Real.lt_sqrt (by positivity), div_pow, div_lt_iff₀ (by positivity)]
  norm_cast

private lemma radial_iff (A u X : ℕ) (h : 0 < A) :
    (A : ℝ) < X * (2 / (1 + (2 * ((u : ℝ) / (2 * A)) + 1) ^ 2)) ↔
    2 * A ^ 2 + 2 * A * u + u ^ 2 < 2 * A * X := by
  have hA : 0 < (A : ℝ) := by exact_mod_cast h
  have eq : 2 * ((u : ℝ) / (2 * A)) + 1 = ((u : ℝ) + A) / A := by field_simp
  rw [eq, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  have he : (A : ℝ) * (1 + (((u : ℝ) + A) / A) ^ 2) =
      (2 * (A : ℝ) ^ 2 + 2 * A * u + (u : ℝ) ^ 2) / A := by field_simp; ring
  rw [he, div_lt_iff₀ hA, show (X : ℝ) * 2 * A = 2 * A * X by ring]
  norm_cast

private lemma primitive_of_sq_add_one (a b c : ℕ) (e : a ^ 2 + b ^ 2 + 1 = c ^ 2) :
    Nat.gcd (Nat.gcd a b) c = 1 := by
  let g := Nat.gcd (Nat.gcd a b) c
  have ha : g ∣ a := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hb : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hc : g ∣ c := Nat.gcd_dvd_right _ _
  have hx : g ^ 2 ∣ 1 := by
    apply (Nat.dvd_add_iff_right (dvd_add (pow_dvd_pow_of_dvd ha 2)
      (pow_dvd_pow_of_dvd hb 2))).mpr
    rw [e]
    exact pow_dvd_pow_of_dvd hc 2
  have hl := Nat.le_of_dvd one_pos hx
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_pow_self g (by decide : 2 ≠ 0)) hx) one_pos
  change g = 1
  nlinarith

/-- The height-function sector integral equals pi / 8. -/
theorem sector_integral :
    (∫ y in (0 : ℝ)..√2 / 2, 2 / (1 + (2 * y + 1) ^ 2)) = Real.pi / 8 := by
  have der (y : ℝ) : HasDerivAt (fun t => arctan (2 * t + 1))
      (2 / (1 + (2 * y + 1) ^ 2)) y := by
    have d : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 y := by
      simpa using ((hasDerivAt_id' y).const_mul 2).add_const 1
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_comm] using
      (hasDerivAt_arctan (2 * y + 1)).comp y d
  have cont : Continuous (fun y : ℝ => 2 / (1 + (2 * y + 1) ^ 2)) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => der y)
    (cont.intervalIntegrable _ _)]
  rw [show (2 : ℝ) * (√2 / 2) + 1 = √2 + 1 by ring, mul_zero, zero_add, arctan_one]
  have sq := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have lo : 1 < √2 := by norm_num [lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  have sum := arctan_add (show (√2 - 1) * (√2 - 1) < 1 by nlinarith)
  rw [show (√2 - 1 + (√2 - 1)) / (1 - (√2 - 1) * (√2 - 1)) = 1 by
    apply (div_eq_iff (by nlinarith : 1 - (√2 - 1) * (√2 - 1) ≠ 0)).2
    nlinarith, arctan_one] at sum
  have inv := arctan_inv_of_pos (sub_pos.mpr lo)
  rw [show (√2 - 1)⁻¹ = √2 + 1 by
    apply inv_eq_of_mul_eq_one_right
    nlinarith] at inv
  linarith

/-- Exact d = 3 bijection between A121085 triples up to B and roots u in [0, 2A)
with 2A | u^2 + 3, 2 <= A, u^2 < 2*A^2, and 2*A^2 + 2*A*u + u^2 + 3 <= 2*A*B. -/
private lemma tripleCount3_eq_exact (B : ℕ) :
    ((Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter
      (fun t : ℕ × ℕ × ℕ => t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 3 = t.2.2 ^ 2 ∧
        Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)).card =
    ∑ A ∈ Finset.Icc 1 B,
      ((roots 3 A).filter (fun u : ℕ =>
        3 ≤ 2 * A ∧ u ^ 2 < 2 * A ^ 2 ∧ 2 * A ^ 2 + 2 * A * u + u ^ 2 + 3 ≤ 2 * A * B)).card := by
  let S := (Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter
    (fun t : ℕ × ℕ × ℕ => t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 3 = t.2.2 ^ 2 ∧
      Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)
  let T := (Finset.Icc 1 B).sigma fun A =>
    (roots 3 A).filter (fun u : ℕ =>
      3 ≤ 2 * A ∧ u ^ 2 < 2 * A ^ 2 ∧ 2 * A ^ 2 + 2 * A * u + u ^ 2 + 3 ≤ 2 * A * B)
  change S.card = _
  rw [← Finset.card_sigma]
  refine Finset.card_bij'
    (fun t _ => (⟨t.2.2 - t.1, t.2.1 - (t.2.2 - t.1)⟩ : Σ _ : ℕ, ℕ))
    (fun p _ =>
      let A := p.1
      let u := p.2
      let t := (u ^ 2 + 3) / (2 * A)
      (u + t, u + A, u + A + t))
    ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ ht
    simp only [S, mem_filter, mem_product, mem_Icc] at ht
    obtain ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨_, hcB⟩⟩, hab, heq, _⟩ := ht
    have hac : a < c := by nlinarith
    have hbc : b < c := by nlinarith
    have hab_gt : c < a + b := by
      have h1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
      have hne : ¬ (a = 1 ∧ b = 1) := by
        rintro ⟨rfl, rfl⟩
        have h5 : c ^ 2 = 5 := by linarith
        have hlt : c < 3 := by nlinarith
        have hgt : 2 < c := by nlinarith
        omega
      have hab2 : 2 ≤ a * b := by
        by_contra hlt
        have h1' : a * b = 1 := by omega
        exact hne ⟨by nlinarith, by nlinarith⟩
      nlinarith
    set A := c - a
    set u := b - A
    set t := c - b
    have hA1 : 1 ≤ A := by omega
    have hAB : A ≤ B := by omega
    have hu_eq : a + b = c + u := by omega
    have ha_eq : a = u + t := by omega
    have hb_eq : b = u + A := by omega
    have hc_eq : c = u + A + t := by omega
    have hAt : u ^ 2 + 3 = 2 * A * t := by
      have hsq : (u + t) ^ 2 + (u + A) ^ 2 + 3 = (u + A + t) ^ 2 := by
        rw [← hc_eq, ← hb_eq, ← ha_eq]; exact heq
      nlinarith
    have htA : t ≤ A := by omega
    have hu2 : u ^ 2 < 2 * A ^ 2 := by nlinarith
    have hA2 : 3 ≤ 2 * A := by
      by_contra hlt
      have hA_one : A = 1 := by omega
      rw [hA_one] at hu2 hAt
      have hu_lt : u ≤ 1 := by nlinarith
      have hu_pos : 1 ≤ u := by omega
      have hu_one : u = 1 := by omega
      rw [hu_one] at hAt
      omega
    have hu2A : u < 2 * A := by
      by_contra hge
      push Not at hge
      have hpow : (2 * A) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hge 2
      have : 2 * A ^ 2 ≤ (2 * A) ^ 2 := by ring_nf; omega
      omega
    have hc_ineq : 2 * A ^ 2 + 2 * A * u + u ^ 2 + 3 ≤ 2 * A * B := by
      have hmul : 2 * A * (u + A + t) ≤ 2 * A * B := by
        rw [← hc_eq]; exact Nat.mul_le_mul_left _ hcB
      have hexp : 2 * A * (u + A + t) = 2 * A ^ 2 + 2 * A * u + 2 * A * t := by ring
      omega
    simp only [mem_sigma, mem_Icc, mem_filter, roots, mem_range]
    exact ⟨⟨hA1, hAB⟩, ⟨hu2A, ⟨t, hAt⟩⟩, hA2, hu2, hc_ineq⟩
  · rintro ⟨A, u⟩ hp
    simp only [mem_sigma, mem_Icc, mem_filter, roots, mem_range] at hp
    obtain ⟨⟨hA1, _⟩, ⟨_, ⟨t, hAt⟩⟩, hA2, hu2, hc_ineq⟩ := hp
    have hdiv : (u ^ 2 + 3) / (2 * A) = t := by
      rw [hAt, Nat.mul_div_cancel_left t (by omega)]
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0] at hAt
      omega
    have htA : t ≤ A := by
      by_contra hgt
      have h1 : A + 1 ≤ t := by omega
      have hmul : 2 * A * (A + 1) ≤ 2 * A * t := Nat.mul_le_mul_left _ h1
      have hexp : 2 * A * (A + 1) = 2 * A ^ 2 + 2 * A := by ring
      omega
    have hcB : u + A + t ≤ B := by
      have hexp : 2 * A * (u + A + t) = 2 * A ^ 2 + 2 * A * u + 2 * A * t := by ring
      have hmul : 2 * A * (u + A + t) ≤ 2 * A * B := by omega
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have heq : (u + t) ^ 2 + (u + A) ^ 2 + 3 = (u + A + t) ^ 2 := by
      zify
      have hAtZ : (u : ℤ) ^ 2 + 3 = 2 * (A : ℤ) * (t : ℤ) := by exact_mod_cast hAt
      linear_combination hAtZ
    have hgcd : Nat.gcd (Nat.gcd (u + t) (u + A)) (u + A + t) = 1 := by
      set g := Nat.gcd (Nat.gcd (u + t) (u + A)) (u + A + t)
      have hga : g ∣ u + t := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hgb : g ∣ u + A := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hgc : g ∣ u + A + t := Nat.gcd_dvd_right _ _
      have hg2 : g ^ 2 ∣ 3 := by
        have h1 : g ^ 2 ∣ (u + t) ^ 2 := pow_dvd_pow_of_dvd hga 2
        have h2 : g ^ 2 ∣ (u + A) ^ 2 := pow_dvd_pow_of_dvd hgb 2
        have h3 : g ^ 2 ∣ (u + A + t) ^ 2 := pow_dvd_pow_of_dvd hgc 2
        have hsum : g ^ 2 ∣ (u + t) ^ 2 + (u + A) ^ 2 := dvd_add h1 h2
        exact (Nat.dvd_add_right hsum).mp (by rw [heq]; exact h3)
      have hg_le : g ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hg2
      have hg_pos : 0 < g := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0] at hg2
        simp at hg2
      have hg_lt : g < 2 := by
        by_contra hge
        push Not at hge
        have : 2 ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left hge 2
        omega
      omega
    simp only [S, mem_filter, mem_product, mem_Icc, hdiv]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, hcB⟩⟩,
      by omega, heq, hgcd⟩
  · rintro ⟨a, b, c⟩ ht
    simp only [S, mem_filter, mem_product, mem_Icc] at ht
    obtain ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, _⟩, _, heq, _⟩ := ht
    have hac : a < c := by
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_left hge 2
      have : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb1
      omega
    have hbc : b < c := by
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_left hge 2
      have : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha1
      omega
    have hab_gt : c < a + b := by
      have hne : ¬ (a = 1 ∧ b = 1) := by
        rintro ⟨rfl, rfl⟩
        have h5 : c ^ 2 = 5 := by omega
        have hlt : c < 3 := by
          by_contra hge; push Not at hge
          have := Nat.pow_le_pow_left hge 2; omega
        have hgt : 2 < c := by
          by_contra hle; push Not at hle
          have := Nat.pow_le_pow_left hle 2; omega
        omega
      have hab2 : 2 ≤ a * b := by
        by_contra hlt
        have ha1' : a = 1 := by
          by_contra hne1
          have ha2 : 2 ≤ a := by omega
          have : 2 * 1 ≤ a * b := Nat.mul_le_mul ha2 hb1
          omega
        have hb1' : b = 1 := by
          by_contra hne1
          have hb2 : 2 ≤ b := by omega
          have : 1 * 2 ≤ a * b := Nat.mul_le_mul ha1 hb2
          omega
        exact hne ⟨ha1', hb1'⟩
      by_contra hge; push Not at hge
      have hsq : (a + b) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hge 2
      have hexp : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
      omega
    set A := c - a
    set u := b - A
    set t := c - b
    have hAt : u ^ 2 + 3 = 2 * A * t := by
      have ha_eq : a = u + t := by omega
      have hb_eq : b = u + A := by omega
      have hc_eq : c = u + A + t := by omega
      have hsq : (u + t) ^ 2 + (u + A) ^ 2 + 3 = (u + A + t) ^ 2 := by
        rw [← hc_eq, ← hb_eq, ← ha_eq]; exact heq
      zify at hsq ⊢
      linear_combination hsq
    have hdiv : (u ^ 2 + 3) / (2 * A) = t := by
      rw [hAt, Nat.mul_div_cancel_left t (by omega)]
    dsimp only
    rw [hdiv]
    refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  · rintro ⟨A, u⟩ hp
    simp only [mem_sigma, mem_Icc, mem_filter, roots, mem_range] at hp
    obtain ⟨⟨hA1, _⟩, ⟨_, ⟨t, hAt⟩⟩, _, _, _⟩ := hp
    have hdiv : (u ^ 2 + 3) / (2 * A) = t := by
      rw [hAt, Nat.mul_div_cancel_left t (by omega)]
    dsimp only
    rw [hdiv]
    refine Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))

/-- Real-arithmetic equivalence of the curved sector condition at cutoff M. -/
private lemma sector_cond_iff {A u M : ℕ} (hA : 1 ≤ A) :
    (2 * A ^ 2 + 2 * A * u + u ^ 2 ≤ 2 * A * M) ↔
      (A : ℝ) ≤ (M : ℝ) * (2 / (1 + (2 * ((u : ℝ) / (2 * A)) + 1) ^ 2)) := by
  have hApos : (0 : ℝ) < A := by positivity
  have hden : (0 : ℝ) < 1 + (2 * ((u : ℝ) / (2 * A)) + 1) ^ 2 := by positivity
  rw [mul_div_assoc', le_div_iff₀ hden]
  have hrewrite :
      (A : ℝ) * (1 + (2 * ((u : ℝ) / (2 * A)) + 1) ^ 2) * (A : ℝ) =
        2 * (A : ℝ) ^ 2 + 2 * (A : ℝ) * (u : ℝ) + (u : ℝ) ^ 2 := by
    field_simp [hApos.ne']
    ring
  constructor
  · intro h
    have hR : (2 * (A : ℝ) ^ 2 + 2 * (A : ℝ) * (u : ℝ) + (u : ℝ) ^ 2) ≤ 2 * (A : ℝ) * (M : ℝ) := by
      exact_mod_cast h
    nlinarith [hrewrite, hApos]
  · intro h
    have hR : (2 * (A : ℝ) ^ 2 + 2 * (A : ℝ) * (u : ℝ) + (u : ℝ) ^ 2) ≤ 2 * (A : ℝ) * (M : ℝ) := by
      nlinarith [hrewrite, hApos]
    exact_mod_cast hR

/-- Real-arithmetic equivalence of u^2 < 2 * A^2 with u / (2 * A) < sqrt(2) / 2. -/
private lemma angle_cond_iff {A u : ℕ} (hA : 1 ≤ A) :
    u ^ 2 < 2 * A ^ 2 ↔ (u : ℝ) / (2 * A) < √2 / 2 := by
  have hApos : (0 : ℝ) < A := by positivity
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √2 := by positivity
  constructor
  · intro h
    have hR : ((u : ℝ)) ^ 2 < 2 * (A : ℝ) ^ 2 := by exact_mod_cast h
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hlt : (u : ℝ) < √2 * (A : ℝ) := by
      by_contra hge
      push Not at hge
      have hsqle : (√2 * (A : ℝ)) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
      rw [mul_pow, hsq] at hsqle
      linarith
    linarith
  · intro h
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
    have hR : (u : ℝ) < √2 * (A : ℝ) := by linarith
    have hsqR : ((u : ℝ)) ^ 2 < 2 * (A : ℝ) ^ 2 := by
      have : ((u : ℝ)) ^ 2 < (√2 * (A : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) u]
      nlinarith [hsq]
    exact_mod_cast hsqR

/-- Real-arithmetic equivalence of strict curved sector condition at cutoff M. -/
private lemma sector_cond_lt_iff {A u M : ℕ} (hA : 1 ≤ A) :
    (2 * A ^ 2 + 2 * A * u + u ^ 2 < 2 * A * M) ↔
      (A : ℝ) < (M : ℝ) * (2 / (1 + (2 * ((u : ℝ) / (2 * A)) + 1) ^ 2)) := by
  have hApos : (0 : ℝ) < A := by positivity
  have hden : (0 : ℝ) < 1 + (2 * ((u : ℝ) / (2 * A)) + 1) ^ 2 := by positivity
  rw [mul_div_assoc', lt_div_iff₀ hden]
  have hrewrite :
      (A : ℝ) * (1 + (2 * ((u : ℝ) / (2 * A)) + 1) ^ 2) * (A : ℝ) =
        2 * (A : ℝ) ^ 2 + 2 * (A : ℝ) * (u : ℝ) + (u : ℝ) ^ 2 := by
    field_simp [hApos.ne']
    ring
  constructor
  · intro h
    have hR : (2 * (A : ℝ) ^ 2 + 2 * (A : ℝ) * (u : ℝ) + (u : ℝ) ^ 2) < 2 * (A : ℝ) * (M : ℝ) := by
      exact_mod_cast h
    nlinarith [hrewrite, hApos]
  · intro h
    have hR : (2 * (A : ℝ) ^ 2 + 2 * (A : ℝ) * (u : ℝ) + (u : ℝ) ^ 2) < 2 * (A : ℝ) * (M : ℝ) := by
      nlinarith [hrewrite, hApos]
    exact_mod_cast hR

/-- Convert product-form curved-sector count to fiber sum over A in Icc 1 M. -/
private lemma prod_sector_eq_sum (M : ℕ) (f : ℝ → ℝ) :
    ((Finset.Icc 1 M ×ˢ Finset.range (2 * M)).filter fun z : ℕ × ℕ =>
      3 ≤ 2 * z.1 ∧ z.2 ∈ roots 3 z.1 ∧ (z.2 : ℝ) / (2 * z.1) < √2 / 2 ∧
      (z.1 : ℝ) < (M : ℝ) * f ((z.2 : ℝ) / (2 * z.1))).card =
    ∑ A ∈ Finset.Icc 1 M,
      ((roots 3 A).filter (fun u : ℕ =>
        3 ≤ 2 * A ∧ (u : ℝ) / (2 * A) < √2 / 2 ∧
        (A : ℝ) < (M : ℝ) * f ((u : ℝ) / (2 * A)))).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij'
    (fun z _ => (⟨z.1, z.2⟩ : Σ _ : ℕ, ℕ))
    (fun p _ => (p.1, p.2))
    ?_ ?_ ?_ ?_
  · rintro ⟨A, u⟩ hz
    simp only [mem_filter, mem_product, mem_Icc, mem_range, mem_sigma] at hz ⊢
    exact ⟨hz.1.1, hz.2.2.1, hz.2.1, hz.2.2.2.1, hz.2.2.2.2⟩
  · rintro ⟨A, u⟩ hp
    simp only [mem_sigma, mem_Icc, mem_filter, mem_product, mem_range] at hp ⊢
    have hu_lt : u < 2 * A := mem_range.mp (mem_filter.mp hp.2.1).1
    exact ⟨⟨hp.1, by omega⟩, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  · rintro ⟨A, u⟩ _; rfl
  · rintro ⟨A, u⟩ _; rfl

/-- Sandwich A121085 triple count between strict curved-sector counts at B - 2 and B + 1. -/
private lemma tripleCount3_sandwich (B : ℕ) (hB : 2 ≤ B) :
    let f : ℝ → ℝ := fun y => 2 / (1 + (2 * y + 1) ^ 2)
    ((Finset.Icc 1 (B - 2) ×ˢ Finset.range (2 * (B - 2))).filter fun z : ℕ × ℕ =>
      3 ≤ 2 * z.1 ∧ z.2 ∈ roots 3 z.1 ∧ (z.2 : ℝ) / (2 * z.1) < √2 / 2 ∧
      (z.1 : ℝ) < ((B - 2 : ℕ) : ℝ) * f ((z.2 : ℝ) / (2 * z.1))).card ≤
    ((Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter
      (fun t : ℕ × ℕ × ℕ => t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 3 = t.2.2 ^ 2 ∧
        Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)).card ∧
    ((Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter
      (fun t : ℕ × ℕ × ℕ => t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 3 = t.2.2 ^ 2 ∧
        Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)).card ≤
    ((Finset.Icc 1 (B + 1) ×ˢ Finset.range (2 * (B + 1))).filter fun z : ℕ × ℕ =>
      3 ≤ 2 * z.1 ∧ z.2 ∈ roots 3 z.1 ∧ (z.2 : ℝ) / (2 * z.1) < √2 / 2 ∧
      (z.1 : ℝ) < ((B + 1 : ℕ) : ℝ) * f ((z.2 : ℝ) / (2 * z.1))).card := by
  intro f
  rw [tripleCount3_eq_exact B, prod_sector_eq_sum (B - 2) f, prod_sector_eq_sum (B + 1) f]
  constructor
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega : B - 2 ≤ B)))
    refine Finset.sum_le_sum fun A hA => Finset.card_le_card fun u hu => ?_
    have hA1 : 1 ≤ A := (Finset.mem_Icc.mp hA).1
    simp only [mem_filter] at hu ⊢
    obtain ⟨hur, h3, hang, hsec⟩ := hu
    refine ⟨hur, h3, (angle_cond_iff hA1).mpr hang, ?_⟩
    have hlt := (sector_cond_lt_iff hA1).mpr hsec
    have hsub : 2 * A * (B - 2) + 4 * A = 2 * A * B := by
      have : (B - 2) + 2 = B := by omega
      calc 2 * A * (B - 2) + 4 * A = 2 * A * ((B - 2) + 2) := by ring
        _ = 2 * A * B := by rw [this]
    omega
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega : B ≤ B + 1)))
    refine Finset.sum_le_sum fun A hA => Finset.card_le_card fun u hu => ?_
    have hA1 : 1 ≤ A := (Finset.mem_Icc.mp hA).1
    simp only [mem_filter] at hu ⊢
    obtain ⟨hur, h3, hang, hsec⟩ := hu
    refine ⟨hur, h3, (angle_cond_iff hA1).mp hang, (sector_cond_lt_iff hA1).mp ?_⟩
    have hadd : 2 * A * (B + 1) = 2 * A * B + 2 * A := by ring
    omega

/-- Final A121085 assembly wrapper: takes mean value 4/(pi*sqrt 3) and exp sum vanishing
-> OMA.S_oeis_a121085.main limit 1/(2*sqrt 3). -/
theorem finish_a121085
    (h0 : Tendsto (fun X : ℕ => ((∑ A ∈ Icc 1 X, W 3 A : ℕ) : ℝ) / X)
      atTop (𝓝 (4 / (Real.pi * Real.sqrt 3))))
    (hexp : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun X : ℕ =>
        (∑ A ∈ Icc 1 X, ∑ u ∈ roots 3 A,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
        atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (OMA.S_oeis_a121085.a n : ℝ) / (10 : ℝ) ^ n)
      atTop (𝓝 (1 / (2 * Real.sqrt 3))) := by
  have hC : 0 ≤ 4 / (Real.pi * Real.sqrt 3) := by positivity
  have hR : ∀ A, 1 ≤ A → ∀ u ∈ roots 3 A, u < 2 * A :=
    fun A _ u hu => mem_range.mp (mem_filter.mp hu).1
  have hIco0 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      Tendsto (fun X : ℕ =>
        ((∑ A ∈ Icc 1 X, ((roots 3 A).filter (fun u : ℕ => (u : ℝ) / (2 * A) < b)).card : ℕ) : ℝ) / X)
        atTop (𝓝 ((4 / (Real.pi * Real.sqrt 3)) * b)) :=
    weyl_Ico_zero (roots 3) (4 / (Real.pi * Real.sqrt 3)) hC hR h0 hexp
  let f : ℝ → ℝ := fun y => 2 / (1 + (2 * y + 1) ^ 2)
  have hf_cont : Continuous f := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x; positivity
  have sq := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hf_bnd : ∀ y ∈ Set.Icc (0 : ℝ) (√2 / 2), 0 < f y ∧ f y ≤ 1 := by
    intro y hy
    dsimp only [f]
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith [hy.1]
  have hsec := sector_transfer (roots 3) (4 / (Real.pi * Real.sqrt 3)) hC hR hIco0
    3 (√2 / 2) (by positivity) (by nlinarith) f hf_cont hf_bnd
  have hmass : (4 / (Real.pi * Real.sqrt 3)) * (∫ y in (0 : ℝ)..√2 / 2, f y) =
      1 / (2 * Real.sqrt 3) := by
    dsimp only [f]
    rw [sector_integral]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    ring
  rw [hmass] at hsec
  let G : ℕ → ℕ := fun M =>
    ((Finset.Icc 1 M ×ˢ Finset.range (2 * M)).filter fun z : ℕ × ℕ =>
      3 ≤ 2 * z.1 ∧ z.2 ∈ roots 3 z.1 ∧ (z.2 : ℝ) / (2 * z.1) < √2 / 2 ∧
      (z.1 : ℝ) < (M : ℝ) * f ((z.2 : ℝ) / (2 * z.1))).card
  have hG_lim : Tendsto (fun B : ℕ => (G B : ℝ) / B) atTop (𝓝 (1 / (2 * Real.sqrt 3))) := hsec
  have hsub_atTop : Tendsto (fun B : ℕ => B - 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 2, fun a ha => by omega⟩
  have hadd_atTop : Tendsto (fun B : ℕ => B + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hratio_lo : Tendsto (fun B : ℕ => ((B - 2 : ℕ) : ℝ) / (B : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun B : ℕ => 1 - (2 : ℝ) / (B : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with B hB
    have hBp : (0 : ℝ) < B := by positivity
    rw [Nat.cast_sub hB, Nat.cast_ofNat, sub_div, div_self hBp.ne']
  have hratio_hi : Tendsto (fun B : ℕ => ((B + 1 : ℕ) : ℝ) / (B : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun B : ℕ => 1 + (1 : ℝ) / (B : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with B hB
    have hBp : (0 : ℝ) < B := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hBp.ne']
  have hG_lo : Tendsto (fun B : ℕ => (G (B - 2) : ℝ) / B) atTop (𝓝 (1 / (2 * Real.sqrt 3))) := by
    have hmul := (hG_lim.comp hsub_atTop).mul hratio_lo
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with B hB
    have hne : ((B - 2 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < B - 2 := by omega
      positivity
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ hne]
  have hG_hi : Tendsto (fun B : ℕ => (G (B + 1) : ℝ) / B) atTop (𝓝 (1 / (2 * Real.sqrt 3))) := by
    have hmul := (hG_lim.comp hadd_atTop).mul hratio_hi
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with B hB
    have hne : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ hne]
  have hB_lim : Tendsto (fun B : ℕ =>
      (((Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter
        (fun t : ℕ × ℕ × ℕ => t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 3 = t.2.2 ^ 2 ∧
          Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)).card : ℝ) / B)
      atTop (𝓝 (1 / (2 * Real.sqrt 3))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hG_lo hG_hi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with B hB
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (tripleCount3_sandwich B hB).1) (by positivity)
    · filter_upwards [eventually_ge_atTop 2] with B hB
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (tripleCount3_sandwich B hB).2) (by positivity)
  have hcomp := hB_lim.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 10))
  refine hcomp.congr fun n => ?_
  simp only [Function.comp_apply, OMA.S_oeis_a121085.a, Nat.cast_pow, Nat.cast_ofNat]

end A121085Team

namespace A121085Team
open Finset Filter

/-- Primitive representations A = x^2 + x*y + y^2 in the fundamental Eisenstein sector x > 0, y >= 0. -/
def primEisen (A : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 A) ×ˢ (Icc 0 A)).filter fun z =>
    z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = A ∧ z.1.Coprime z.2

namespace EisenGram

/-- Two rows of a determinant-one integer matrix representing A = x^2 + xy + y^2 with root v. -/
def Rows (A v x y : ℤ) : Prop :=
  x ^ 2 + x * y + y ^ 2 = A ∧ ∃ c d : ℤ, x * d - y * c = 1 ∧ x * c + y * c + y * d = v

private lemma identity (x y c d : ℤ) (h : x * d - y * c = 1) :
    (x ^ 2 + x * y + y ^ 2) * (c ^ 2 + c * d + d ^ 2) =
      (x * c + y * c + y * d) ^ 2 + (x * c + y * c + y * d) + 1 := by
  linear_combination (x * c + y * c + y * d + x * d - y * c + 1) * h

/-- Unimodular Gram descent for the Eisenstein form x^2 + x*y + y^2. -/
theorem descent (A v D : ℤ) (ha : 0 < A) (he : A * D = v ^ 2 + v + 1) :
    ∃ x y c d : ℤ, x ^ 2 + x * y + y ^ 2 = A ∧ x * d - y * c = 1 ∧
      x * c + y * c + y * d = v ∧ c ^ 2 + c * d + d ^ 2 = D := by
  by_cases h1 : A = 1
  · subst h1
    exact ⟨1, 0, v, 1, by norm_num, by ring, by ring, by nlinarith⟩
  let n := v / A
  let s := v % A
  let E := D - (2 * v + 1) * n + n ^ 2 * A
  have hs : s = v - n * A := by
    unfold s n
    rw [Int.emod_def, mul_comm A]
  have hs0 : 0 ≤ s := Int.emod_nonneg v (by omega)
  have hs1 : s ≤ A - 1 := by
    have := Int.emod_lt_of_pos v ha
    unfold s
    omega
  have hEA : E * A = (-s - 1) ^ 2 + (-s - 1) + 1 := by
    unfold E
    rw [hs]
    linear_combination he
  have hEA' : E * A = s ^ 2 + s + 1 := by linarith
  have hEpos : 0 < E := by
    by_contra! hle
    have : E * A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle ha.le
    nlinarith
  have hA2 : 2 ≤ A := by omega
  have hElt : E < A := by
    have hsq : s ^ 2 + s + 1 < A ^ 2 := by nlinarith
    have : E * A < A * A := by nlinarith
    nlinarith
  have hdec : E.toNat < A.toNat := by omega
  obtain ⟨x', y', c', d', hE', hdet', hv', hA'⟩ := descent E (-s - 1) A hEpos hEA
  refine ⟨c', d', -x' + n * c', -y' + n * d', hA', ?_, ?_, ?_⟩
  · linear_combination hdet'
  · linear_combination -hv' - hdet' + n * hA' + hs
  · have hid := identity c' d' (-x' + n * c') (-y' + n * d') (by linear_combination hdet')
    have hv2 : c' * (-x' + n * c') + d' * (-x' + n * c') + d' * (-y' + n * d') = v := by
      linear_combination -hv' - hdet' + n * hA' + hs
    rw [hA', hv2, ← he] at hid
    exact mul_left_cancel₀ ha.ne' hid
termination_by A.toNat
decreasing_by exact hdec

private lemma rotate {A v x y : ℤ} (h : Rows A v x y) : Rows A v (-y) (x + y) := by
  obtain ⟨hA, c, d, hdet, hv⟩ := h
  refine ⟨by linear_combination hA, -d, c + d, by linear_combination hdet, by linear_combination hv⟩

private lemma rotate_sector {A v x y : ℤ} (ha : 0 < A) (h : Rows A v x y) :
    ∃ x' y' : ℤ, 0 < x' ∧ 0 ≤ y' ∧ Rows A v x' y' := by
  have hnz : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨hx, hy⟩ := h0
    have := h.1
    rw [hx, hy] at this
    omega
  have r1 := rotate h
  have r2 := rotate r1
  have r3 := rotate r2
  have r4 := rotate r3
  have r5 := rotate r4
  by_cases h1 : 0 < x ∧ 0 ≤ y
  · exact ⟨x, y, h1.1, h1.2, h⟩
  by_cases h2 : 0 < -y ∧ 0 ≤ x + y
  · exact ⟨-y, x + y, h2.1, h2.2, r1⟩
  by_cases h3 : 0 < -(x + y) ∧ 0 ≤ -y + (x + y)
  · exact ⟨-(x + y), -y + (x + y), h3.1, h3.2, r2⟩
  by_cases h4 : 0 < -(-y + (x + y)) ∧ 0 ≤ -(x + y) + (-y + (x + y))
  · exact ⟨-(-y + (x + y)), -(x + y) + (-y + (x + y)), h4.1, h4.2, r3⟩
  by_cases h5 : 0 < -(-(x + y) + (-y + (x + y))) ∧
      0 ≤ -(-y + (x + y)) + (-(x + y) + (-y + (x + y)))
  · exact ⟨-(-(x + y) + (-y + (x + y))), -(-y + (x + y)) + (-(x + y) + (-y + (x + y))),
      h5.1, h5.2, r4⟩
  · refine ⟨-(-(-y + (x + y)) + (-(x + y) + (-y + (x + y)))),
      -(-(x + y) + (-y + (x + y))) + (-(-y + (x + y)) + (-(x + y) + (-y + (x + y)))),
      ?_, ?_, r5⟩ <;> omega

private lemma unique_sector {A v x y a b : ℤ} (ha : 0 < A)
    (hx : 0 < x) (hy : 0 ≤ y) (ha0 : 0 < a) (hb0 : 0 ≤ b)
    (h1 : Rows A v x y) (h2 : Rows A v a b) : x = a ∧ y = b := by
  obtain ⟨hA1, c, d, hdet1, hv1⟩ := h1
  obtain ⟨hA2, f, e, hdet2, hv2⟩ := h2
  have hAc : A * c = x * v - y := by linear_combination -c * hA1 + x * hv1 - y * hdet1
  have hAf : A * f = a * v - b := by linear_combination -f * hA2 + a * hv2 - b * hdet2
  let k : ℤ := a * c - x * f
  have hxb : x * b - y * a = A * k := by
    unfold k
    linear_combination -a * hAc + x * hAf
  have hbrah : (2 * x * a + x * b + y * a + 2 * y * b) ^ 2 + 3 * (x * b - y * a) ^ 2 =
      4 * A ^ 2 := by
    linear_combination 4 * (a ^ 2 + a * b + b ^ 2) * hA1 + 4 * A * hA2
  have hpos : 2 ≤ 2 * x * a + x * b + y * a + 2 * y * b := by nlinarith
  have hk_sq : k ^ 2 ≤ 1 := by
    rw [hxb] at hbrah
    have : 3 * A ^ 2 * k ^ 2 < 4 * A ^ 2 := by nlinarith
    have : 3 * k ^ 2 < 4 := by nlinarith
    nlinarith
  have hk_bnd : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
  have hxa_pos : 0 < x * a := mul_pos hx ha0
  have hxb_nn : 0 ≤ x * b := mul_nonneg hx.le hb0
  have hya_nn : 0 ≤ y * a := mul_nonneg hy ha0.le
  have hyb_nn : 0 ≤ y * b := mul_nonneg hy hb0
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hk_cases : k = 1 ∨ k = -1 := by omega
    rcases hk_cases with hk1 | hk1
    · rw [hk1, mul_one] at hxb
      rw [hxb] at hbrah
      have hsum_sq : (2 * x * a + x * b + y * a + 2 * y * b) ^ 2 = A ^ 2 := by linarith
      have hsum_eq : 2 * x * a + x * b + y * a + 2 * y * b = A := by
        have hfac : ((2 * x * a + x * b + y * a + 2 * y * b) - A) *
            ((2 * x * a + x * b + y * a + 2 * y * b) + A) = 0 := by linear_combination hsum_sq
        rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
      linarith
    · rw [hk1, mul_neg_one] at hxb
      rw [hxb] at hbrah
      have hsum_sq : (2 * x * a + x * b + y * a + 2 * y * b) ^ 2 = A ^ 2 := by linarith
      have hsum_eq : 2 * x * a + x * b + y * a + 2 * y * b = A := by
        have hfac : ((2 * x * a + x * b + y * a + 2 * y * b) - A) *
            ((2 * x * a + x * b + y * a + 2 * y * b) + A) = 0 := by linear_combination hsum_sq
        rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
      linarith
  have hcross : x * b = y * a := by
    rw [hk0, mul_zero] at hxb
    linarith
  have hcop1 : x.natAbs.Coprime y.natAbs := by
    rw [← Int.isCoprime_iff_nat_coprime]
    exact ⟨d, -c, by linear_combination hdet1⟩
  have hcop2 : a.natAbs.Coprime b.natAbs := by
    rw [← Int.isCoprime_iff_nat_coprime]
    exact ⟨e, -f, by linear_combination hdet2⟩
  have hx_eq : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx.le
  have hy_eq : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
  have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha0.le
  have hb_eq : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb0
  have hnat : x.natAbs * b.natAbs = y.natAbs * a.natAbs := by
    apply Int.ofNat.inj
    change ((x.natAbs * b.natAbs : ℕ) : ℤ) = ((y.natAbs * a.natAbs : ℕ) : ℤ)
    rw [Nat.cast_mul, Nat.cast_mul, hx_eq, hy_eq, ha_eq, hb_eq]
    exact hcross
  have hx_dvd : x.natAbs ∣ a.natAbs :=
    hcop1.dvd_of_dvd_mul_left ⟨b.natAbs, by linarith⟩
  have ha_dvd : a.natAbs ∣ x.natAbs :=
    hcop2.dvd_of_dvd_mul_left ⟨y.natAbs, by linarith⟩
  have hxa : x.natAbs = a.natAbs := Nat.dvd_antisymm hx_dvd ha_dvd
  have hxa' : x = a := by omega
  have hyb' : y = b := by
    rw [hxa'] at hcross
    exact mul_left_cancel₀ ha0.ne' (by linarith : a * y = a * b)
  exact ⟨hxa', hyb'⟩

private lemma root_unique {A x y v₁ v₂ : ℤ} (h1 : Rows A v₁ x y) (h2 : Rows A v₂ x y) :
    A ∣ v₁ - v₂ := by
  obtain ⟨hA, c₁, d₁, hdet₁, hv₁⟩ := h1
  obtain ⟨_, c₂, d₂, hdet₂, hv₂⟩ := h2
  have hAc₁ : A * c₁ = x * v₁ - y := by linear_combination -c₁ * hA + x * hv₁ - y * hdet₁
  have hAc₂ : A * c₂ = x * v₂ - y := by linear_combination -c₂ * hA + x * hv₂ - y * hdet₂
  have hAd₁ : A * d₁ = y * v₁ + x + y := by linear_combination -d₁ * hA + y * hv₁ + (x + y) * hdet₁
  have hAd₂ : A * d₂ = y * v₂ + x + y := by linear_combination -d₂ * hA + y * hv₂ + (x + y) * hdet₂
  refine ⟨d₁ * (c₁ - c₂) - c₁ * (d₁ - d₂), ?_⟩
  linear_combination -d₁ * (hAc₁ - hAc₂) + c₁ * (hAd₁ - hAd₂) - (v₁ - v₂) * hdet₁

private lemma from_prim {A x y : ℕ} (hA : x ^ 2 + x * y + y ^ 2 = A) (hcop : x.Coprime y) :
    ∃ v : ℕ, v < A ∧ A ∣ v ^ 2 + v + 1 ∧ Rows A v x y := by
  have hApos : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    rw [hA0] at hA
    have hx0 : x = 0 := by nlinarith
    have hy0 : y = 0 := by nlinarith
    rw [hx0, hy0] at hcop
    norm_num at hcop
  obtain ⟨d, c', hbez⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  let c : ℤ := -c'
  have hdet : (x : ℤ) * d - (y : ℤ) * c = 1 := by
    unfold c
    linear_combination hbez
  let v₀ : ℤ := (x : ℤ) * c + (y : ℤ) * c + (y : ℤ) * d
  let q : ℤ := v₀ / (A : ℤ)
  let r : ℤ := v₀ % (A : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg v₀ (by positivity)
  have hrlt : r < A := Int.emod_lt_of_pos v₀ (by positivity)
  have hr_eq : r = v₀ - q * A := by
    unfold r q
    rw [Int.emod_def, mul_comm (A : ℤ)]
  let v : ℕ := r.toNat
  have hv_cast : (v : ℤ) = r := Int.toNat_of_nonneg hr0
  have hA_int : (x : ℤ) ^ 2 + (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 = A := by exact_mod_cast hA
  have hrows : Rows A v x y := by
    refine ⟨hA_int, c - q * (x : ℤ), d - q * (y : ℤ), ?_, ?_⟩
    · linear_combination hdet
    · rw [hv_cast, hr_eq]
      unfold v₀
      linear_combination -q * hA_int
  have hdvd_int : (A : ℤ) ∣ (v : ℤ) ^ 2 + (v : ℤ) + 1 := by
    obtain ⟨_, c₁, d₁, hd₁, hv₁⟩ := hrows
    refine ⟨c₁ ^ 2 + c₁ * d₁ + d₁ ^ 2, ?_⟩
    have hid := identity x y c₁ d₁ hd₁
    rw [hA_int, hv₁] at hid
    exact hid.symm
  have hdvd : A ∣ v ^ 2 + v + 1 := by
    have : ((A : ℕ) : ℤ) ∣ ((v ^ 2 + v + 1 : ℕ) : ℤ) := by
      push_cast
      exact hdvd_int
    exact Int.ofNat_dvd.mp this
  exact ⟨v, by omega, hdvd, hrows⟩

/-- For odd A, roots of u^2 + 3 = 0 (mod 2A) correspond bijectively to primitive Eisenstein pairs. -/
theorem W_three_odd_eq (A : ℕ) (hA : Odd A) : W 3 A = (primEisen A).card := by
  have hApos : 0 < A := by
    obtain ⟨k, rfl⟩ := hA
    omega
  let V := (Finset.range A).filter fun v => A ∣ v ^ 2 + v + 1
  have hRV : (roots 3 A).card = V.card := by
    refine Finset.card_bij'
      (fun u _ => u / 2)
      (fun v _ => 2 * v + 1)
      ?_ ?_ ?_ ?_
    · intro u hu
      simp only [roots, mem_filter, mem_range] at hu
      obtain ⟨hult, ⟨k, hk⟩⟩ := hu
      have hu_odd : u % 2 = 1 := by
        have hmod : (u ^ 2 + 3) % 2 = 0 := by
          rw [hk, show 2 * A * k = 2 * (A * k) by ring, Nat.mul_mod_right]
        rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod] at hmod
        have hlt : u % 2 < 2 := Nat.mod_lt u (by decide)
        interval_cases (u % 2) <;> norm_num at hmod
        rfl
      have hu_eq : u = 2 * (u / 2) + 1 := by omega
      have h4 : 4 * ((u / 2) ^ 2 + u / 2 + 1) = 2 * A * k := by
        have : (2 * (u / 2) + 1) ^ 2 + 3 = 2 * A * k := by rw [← hu_eq]; exact hk
        linarith
      have hAk : 2 ∣ A * k := ⟨(u / 2) ^ 2 + u / 2 + 1, by linarith⟩
      have h2A : Nat.Coprime 2 A := Nat.coprime_two_left.mpr hA
      have h2dvd : 2 ∣ k := h2A.dvd_of_dvd_mul_left hAk
      obtain ⟨t, rfl⟩ := h2dvd
      simp only [V, mem_filter, mem_range]
      exact ⟨by omega, ⟨t, by linarith⟩⟩
    · intro v hv
      simp only [V, mem_filter, mem_range] at hv
      obtain ⟨hvlt, ⟨t, ht⟩⟩ := hv
      simp only [roots, mem_filter, mem_range]
      exact ⟨by omega, ⟨2 * t, by linarith⟩⟩
    · intro u hu
      simp only [roots, mem_filter, mem_range] at hu
      obtain ⟨_, ⟨k, hk⟩⟩ := hu
      have hu_odd : u % 2 = 1 := by
        have hmod : (u ^ 2 + 3) % 2 = 0 := by
          rw [hk, show 2 * A * k = 2 * (A * k) by ring, Nat.mul_mod_right]
        rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod] at hmod
        have hlt : u % 2 < 2 := Nat.mod_lt u (by decide)
        interval_cases (u % 2) <;> norm_num at hmod
        rfl
      omega
    · intro v _
      omega
  unfold W
  rw [hRV]
  classical
  have hex : ∀ v ∈ V, ∃ z ∈ primEisen A, Rows A v z.1 z.2 := by
    intro v hv
    simp only [V, mem_filter, mem_range] at hv
    obtain ⟨_, ⟨D, hD⟩⟩ := hv
    have hD_int : (A : ℤ) * (D : ℤ) = (v : ℤ) ^ 2 + (v : ℤ) + 1 := by exact_mod_cast hD.symm
    obtain ⟨x0, y0, c0, d0, h1, h2, h3, _⟩ := descent A v D (by positivity) hD_int
    obtain ⟨x, y, hx, hy, hrows⟩ := rotate_sector (by positivity) ⟨h1, c0, d0, h2, h3⟩
    have hx_eq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
    have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy
    have hnorm : x.toNat ^ 2 + x.toNat * y.toNat + y.toNat ^ 2 = A := by
      zify
      rw [hx_eq, hy_eq]
      exact hrows.1
    have hcop : x.toNat.Coprime y.toNat := by
      obtain ⟨_, c, d, hdet, _⟩ := hrows
      rw [← Int.natAbs_natCast x.toNat, ← Int.natAbs_natCast y.toNat,
        ← Int.isCoprime_iff_nat_coprime, hx_eq, hy_eq]
      exact ⟨d, -c, by linear_combination hdet⟩
    refine ⟨(x.toNat, y.toNat), ?_, by rw [hx_eq, hy_eq]; exact hrows⟩
    simp only [primEisen, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, hnorm, hcop⟩
  have hmap : ∀ z ∈ primEisen A, ∃ v ∈ V, Rows A v z.1 z.2 := by
    intro z hz
    simp only [primEisen, mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨_, hnorm, hcop⟩ := hz
    obtain ⟨v, hvlt, hdvd, hrows⟩ := from_prim hnorm hcop
    exact ⟨v, mem_filter.mpr ⟨mem_range.mpr hvlt, hdvd⟩, hrows⟩
  refine Finset.card_bij'
    (fun v hv => (hex v hv).choose)
    (fun z hz => (hmap z hz).choose)
    (fun v hv => (hex v hv).choose_spec.1)
    (fun z hz => (hmap z hz).choose_spec.1)
    ?_ ?_
  · intro v hv
    set z := (hex v hv).choose
    have hz_mem : z ∈ primEisen A := (hex v hv).choose_spec.1
    have hz_row : Rows A v z.1 z.2 := (hex v hv).choose_spec.2
    set v' := (hmap z hz_mem).choose
    have hv'_mem : v' ∈ V := (hmap z hz_mem).choose_spec.1
    have hv'_row : Rows A v' z.1 z.2 := (hmap z hz_mem).choose_spec.2
    have hdvd : (A : ℤ) ∣ (v' : ℤ) - (v : ℤ) := root_unique hv'_row hz_row
    have hvlt : v < A := mem_range.mp (mem_filter.mp hv).1
    have hv'lt : v' < A := mem_range.mp (mem_filter.mp hv'_mem).1
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  · intro z hz
    set v := (hmap z hz).choose
    have hv_mem : v ∈ V := (hmap z hz).choose_spec.1
    have hv_row : Rows A v z.1 z.2 := (hmap z hz).choose_spec.2
    set z' := (hex v hv_mem).choose
    have hz'_mem : z' ∈ primEisen A := (hex v hv_mem).choose_spec.1
    have hz'_row : Rows A v z'.1 z'.2 := (hex v hv_mem).choose_spec.2
    have hz1 : 0 < (z.1 : ℤ) := by
      have := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).1
      omega
    have hz'1 : 0 < (z'.1 : ℤ) := by
      have := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz'_mem).1).1).1
      omega
    have heq := unique_sector (by positivity) hz'1 (by positivity) hz1 (by positivity) hz'_row hv_row
    exact Prod.ext (by exact_mod_cast heq.1) (by exact_mod_cast heq.2)

private lemma odd_of_sq_add_three_even {u n : ℕ} (h : 2 * n ∣ u ^ 2 + 3) : u % 2 = 1 := by
  obtain ⟨k, hk⟩ := h
  have hmod : (u ^ 2 + 3) % 2 = 0 := by
    rw [hk, show 2 * n * k = 2 * (n * k) by ring, Nat.mul_mod_right]
  rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod] at hmod
  have hlt : u % 2 < 2 := Nat.mod_lt u (by decide)
  interval_cases (u % 2) <;> norm_num at hmod
  rfl

/-- For odd B, roots of u^2 + 3 = 0 (mod 4B) split into two shifted copies of roots mod 2B. -/
theorem W_three_two_mul (B : ℕ) (hB : Odd B) : W 3 (2 * B) = 2 * W 3 B := by
  have h2B : Nat.Coprime 2 B := Nat.coprime_two_left.mpr hB
  have hroots : roots 3 (2 * B) = roots 3 B ∪ (roots 3 B).image (· + 2 * B) := by
    ext u
    simp only [roots, mem_union, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨hult, hdiv⟩
      have hu_odd : u % 2 = 1 := odd_of_sq_add_three_even hdiv
      obtain ⟨k, hk⟩ := hdiv
      by_cases hlt : u < 2 * B
      · left
        exact ⟨hlt, ⟨2 * k, by linarith⟩⟩
      · right
        refine ⟨u - 2 * B, ⟨by omega, ?_⟩, by omega⟩
        have hsub : (u - 2 * B) ^ 2 + 3 + 4 * B * (u - B) = u ^ 2 + 3 := by
          zify [show 2 * B ≤ u by omega, show B ≤ u by omega]
          ring
        have heven : 2 ∣ (u - B) := by
          obtain ⟨m, hm⟩ := hB
          omega
        obtain ⟨t, ht⟩ := heven
        have hle : 4 * t ≤ 2 * k := by
          have hBpos : 0 < B := by obtain ⟨m, hm⟩ := hB; omega
          nlinarith
        refine ⟨2 * k - 4 * t, ?_⟩
        zify [show 2 * B ≤ u by omega, hle]
        have h2 : (u : ℤ) ^ 2 + 3 = 4 * (B : ℤ) * (k : ℤ) := by
          have : u ^ 2 + 3 = 4 * B * k := by linarith
          exact_mod_cast this
        have h3 : (u : ℤ) - (B : ℤ) = 2 * (t : ℤ) := by
          have : ((u - B : ℕ) : ℤ) = 2 * (t : ℤ) := by exact_mod_cast ht
          omega
        linear_combination h2 - 4 * (B : ℤ) * h3
    · rintro (⟨hult, hdiv⟩ | ⟨w, ⟨hwlt, hdiv⟩, rfl⟩)
      · have hu_odd : u % 2 = 1 := odd_of_sq_add_three_even hdiv
        obtain ⟨k, hk⟩ := hdiv
        have h4 : 4 ∣ u ^ 2 + 3 := by
          have : u = 2 * (u / 2) + 1 := by omega
          refine ⟨(u / 2) ^ 2 + u / 2 + 1, ?_⟩
          nlinarith
        obtain ⟨q, hq⟩ := h4
        have hBk : 2 ∣ B * k := ⟨q, by linarith⟩
        obtain ⟨t, rfl⟩ := h2B.dvd_of_dvd_mul_left hBk
        exact ⟨by omega, ⟨t, by linarith⟩⟩
      · have hw_odd : w % 2 = 1 := odd_of_sq_add_three_even hdiv
        obtain ⟨k, hk⟩ := hdiv
        have h4 : 4 ∣ w ^ 2 + 3 := by
          have : w = 2 * (w / 2) + 1 := by omega
          refine ⟨(w / 2) ^ 2 + w / 2 + 1, ?_⟩
          nlinarith
        obtain ⟨q, hq⟩ := h4
        have hBk : 2 ∣ B * k := ⟨q, by linarith⟩
        obtain ⟨t, rfl⟩ := h2B.dvd_of_dvd_mul_left hBk
        have heven : 2 ∣ w + B := by
          obtain ⟨m, hm⟩ := hB
          omega
        obtain ⟨s, hs⟩ := heven
        refine ⟨by omega, ⟨t + 2 * s, ?_⟩⟩
        nlinarith
  have hdisj : Disjoint (roots 3 B) ((roots 3 B).image (· + 2 * B)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨w, _, rfl⟩ := mem_image.mp hu2
    have := mem_range.mp (mem_filter.mp hu1).1
    omega
  unfold W
  rw [hroots, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h => by omega)]
  ring

/-- If 4 | A then u^2 + 3 = 0 (mod 2A) has no solutions. -/
theorem W_three_four_dvd (A : ℕ) (h4 : 4 ∣ A) : W 3 A = 0 := by
  unfold W
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨k, rfl⟩ := h4
  obtain ⟨t, ht⟩ := (mem_filter.mp hu).2
  have h8 : (u ^ 2 + 3) % 8 = 0 := by
    rw [ht, show 2 * (4 * k) * t = 8 * (k * t) by ring, Nat.mul_mod_right]
  have hmod : (u ^ 2 + 3) % 8 = ((u % 8) ^ 2 + 3) % 8 := by
    rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod]
  rw [hmod] at h8
  have hlt : u % 8 < 8 := Nat.mod_lt u (by decide)
  interval_cases (u % 8) <;> norm_num at h8

end EisenGram

/-! ### Part B: Eisenstein sector lattice point counting -/

def eisenClass (L a b X : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 X) ×ˢ (Finset.Icc 0 X)).filter fun z =>
    z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 ≤ X ∧ z.1 % L = a ∧ z.2 % L = b

namespace EisenDisc
open Real MeasureTheory

private noncomputable def earc (R x : ℝ) : ℝ :=
  if x ≤ R then (√(4 * R ^ 2 - 3 * x ^ 2) - x) / 2 else 0

private lemma earc_nonneg {R x : ℝ} (hx : 0 ≤ x) : 0 ≤ earc R x := by
  unfold earc
  split_ifs with h
  · have h1 : x ^ 2 ≤ 4 * R ^ 2 - 3 * x ^ 2 := by nlinarith
    have h2 : x ≤ √(4 * R ^ 2 - 3 * x ^ 2) := Real.le_sqrt_of_sq_le h1
    linarith
  · exact le_rfl

private lemma earc_zero {R : ℝ} (hR : 0 ≤ R) : earc R 0 = R := by
  unfold earc
  rw [if_pos hR]
  have h4 : √(4 * R ^ 2 - 3 * 0 ^ 2) = 2 * R := by
    rw [show 4 * R ^ 2 - 3 * (0 : ℝ) ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [h4]
  ring

private lemma earc_self {R : ℝ} (hR : 0 ≤ R) : earc R R = 0 := by
  unfold earc
  rw [if_pos le_rfl]
  have h1 : √(4 * R ^ 2 - 3 * R ^ 2) = R := by
    rw [show 4 * R ^ 2 - 3 * R ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR]
  rw [h1]
  ring

private lemma earc_continuous (R : ℝ) (hR : 0 ≤ R) : Continuous (earc R) := by
  unfold earc
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  intro x hx
  rw [hx, show 4 * R ^ 2 - 3 * R ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR]
  ring

private lemma earc_antitone {R : ℝ} (_hR : 0 ≤ R) : AntitoneOn (earc R) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  by_cases hyR : y ≤ R
  · have hxR : x ≤ R := hxy.trans hyR
    unfold earc
    rw [if_pos hxR, if_pos hyR]
    have hsq : 4 * R ^ 2 - 3 * y ^ 2 ≤ 4 * R ^ 2 - 3 * x ^ 2 := by nlinarith
    have hrt := Real.sqrt_le_sqrt hsq
    linarith
  · unfold earc
    rw [if_neg hyR]
    exact earc_nonneg hx0

private lemma earc_unit : (∫ x in (0 : ℝ)..1, earc 1 x) = π / (3 * √3) := by
  have heq : Set.EqOn (earc 1) (fun x => (√(4 - 3 * x ^ 2) - x) / 2) (Set.uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    simp [earc, hx.2]
  rw [intervalIntegral.integral_congr heq]
  let F : ℝ → ℝ := fun x =>
    x * √(4 - 3 * x ^ 2) / 4 + Real.arcsin (√3 / 2 * x) / √3 - x ^ 2 / 4
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((√(4 - 3 * x ^ 2) - x) / 2) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hpos : 0 < 4 - 3 * x ^ 2 := by nlinarith
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_pos : 0 < √(4 - 3 * x ^ 2) := Real.sqrt_pos.mpr hpos
    have hrt3_pos : (0 : ℝ) < √3 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => 4 - 3 * t ^ 2) (-6 * x) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hsub := (hasDerivAt_const x (4 : ℝ)).sub (hp.const_mul 3)
      exact hsub.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => √(4 - 3 * t ^ 2)) ((-6 * x) / (2 * √(4 - 3 * x ^ 2))) x :=
      h1.sqrt hpos.ne'
    have h3 : HasDerivAt (fun t : ℝ => t * √(4 - 3 * t ^ 2) / 4)
        ((1 * √(4 - 3 * x ^ 2) + x * ((-6 * x) / (2 * √(4 - 3 * x ^ 2)))) / 4) x :=
      ((hasDerivAt_id x).mul h2).div_const 4
    have hlin : HasDerivAt (fun t : ℝ => √3 / 2 * t) (√3 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (√3 / 2)
    have hne1 : √3 / 2 * x ≠ -1 := by
      have : 0 ≤ √3 / 2 * x := by positivity
      linarith
    have hne2 : √3 / 2 * x ≠ 1 := by
      have : (√3 / 2 * x) ^ 2 ≤ 3 / 4 := by nlinarith [hsq3]
      nlinarith
    have harc : HasDerivAt (fun t : ℝ => Real.arcsin (√3 / 2 * t))
        ((√3 / 2) / √(1 - (√3 / 2 * x) ^ 2)) x := by
      have hc := (Real.hasDerivAt_arcsin hne1 hne2).comp x hlin
      exact hc.congr_deriv (by ring)
    have h4 : HasDerivAt (fun t : ℝ => Real.arcsin (√3 / 2 * t) / √3)
        (((√3 / 2) / √(1 - (√3 / 2 * x) ^ 2)) / √3) x := harc.div_const √3
    have h5 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (2 * x / 4) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 4
    have hF := (h3.add h4).sub h5
    refine hF.congr_deriv ?_
    have hsqrt_id : √(1 - (√3 / 2 * x) ^ 2) = √(4 - 3 * x ^ 2) / 2 := by
      have harg : 1 - (√3 / 2 * x) ^ 2 = (4 - 3 * x ^ 2) / 4 := by
        calc 1 - (√3 / 2 * x) ^ 2 = 1 - (√3) ^ 2 / 4 * x ^ 2 := by ring
          _ = 1 - 3 / 4 * x ^ 2 := by rw [hsq3]
          _ = (4 - 3 * x ^ 2) / 4 := by ring
      rw [harg, Real.sqrt_div hpos.le, show √(4 : ℝ) = 2 by norm_num]
    rw [hsqrt_id]
    have hsq_rt : √(4 - 3 * x ^ 2) ^ 2 = 4 - 3 * x ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hsqrt_pos.ne', hrt3_pos.ne']
    nlinarith [hsq_rt]
  have hcont : Continuous (fun x : ℝ => (√(4 - 3 * x ^ 2) - x) / 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  dsimp only [F]
  have harc1 : Real.arcsin (√3 / 2 * 1) = π / 3 := by
    rw [mul_one, ← Real.sin_pi_div_three]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [harc1, mul_zero, Real.arcsin_zero]
  norm_num
  ring

private lemma earc_integral {R : ℝ} (hR : 0 < R) (n : ℕ) (hn : R ≤ n) :
    (∫ x in (0 : ℝ)..n, earc R x) = π / (3 * √3) * R ^ 2 := by
  have hc := earc_continuous R hR.le
  have hz : (∫ x in R..n, earc R x) = 0 := by
    have h : Set.EqOn (earc R) (fun _ => 0) (Set.uIcc R n) := by
      rw [Set.uIcc_of_le hn]
      intro x hx
      by_cases hEq : x = R
      · subst hEq; exact earc_self hR.le
      · have hgt : ¬ x ≤ R := fun hle => hEq (le_antisymm hle hx.1)
        simp [earc, hgt]
    rw [intervalIntegral.integral_congr h]
    simp
  have he : Set.EqOn (earc R) (fun x => R * earc 1 (x / R)) (Set.uIcc 0 R) := by
    intro x hx
    rw [Set.uIcc_of_le hR.le] at hx
    have h1 : x / R ≤ 1 := (div_le_one hR).mpr hx.2
    dsimp only
    unfold earc
    rw [if_pos hx.2, if_pos h1]
    have hsq : 4 * R ^ 2 - 3 * x ^ 2 = R ^ 2 * (4 * 1 ^ 2 - 3 * (x / R) ^ 2) := by
      field_simp [hR.ne']
    rw [hsq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    field_simp [hR.ne']
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 R) (hc.intervalIntegrable R n), hz, add_zero,
    intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (earc 1) hR.ne', zero_div, div_self hR.ne',
    earc_unit, smul_eq_mul]
  ring

private lemma earc_sums {R : ℝ} (hR : 0 < R) (n : ℕ) (hn : R ≤ n) :
    π / (3 * √3) * R ^ 2 - R ≤ ∑ i ∈ range n, earc R (↑(i + 1 : ℕ)) ∧
    ∑ i ∈ range n, earc R i ≤ π / (3 * √3) * R ^ 2 + R := by
  have ha : AntitoneOn (earc R) (Set.Icc (0 : ℝ) (0 + (n : ℝ))) :=
    (earc_antitone hR.le).mono (fun _ hx => hx.1)
  have hl := ha.sum_le_integral
  have hu := ha.integral_le_sum
  simp only [zero_add, earc_integral hR n hn] at hl hu
  have he := Finset.sum_range_sub (fun i : ℕ => earc R i) n
  rw [Finset.sum_sub_distrib, Nat.cast_zero, earc_zero hR.le] at he
  have hn' : 0 ≤ earc R n := earc_nonneg (Nat.cast_nonneg n)
  constructor <;> linarith

private lemma eisen_lower {L a b X : ℕ} (hL : 0 < L) (ha : a < L) (hb : b < L)
    (n : ℕ) {R : ℝ} (_hRpos : 0 < R) (hR : R ^ 2 * L ^ 2 = X) :
    (∑ i ∈ range n, earc R (↑(i + 1 : ℕ))) - n ≤ ((eisenClass L a b X).card : ℝ) := by
  let A := if a = 0 then L else a
  have hA : 1 ≤ A ∧ A ≤ L ∧ A % L = a := by
    unfold A
    split_ifs with h
    · simp [h]; omega
    · exact ⟨by omega, ha.le, Nat.mod_eq_of_lt ha⟩
  let f : ℕ → ℝ := fun i => earc R (↑(i + 1 : ℕ))
  let s := (range n).sigma (fun i => range ⌊f i⌋₊)
  have hc : s.card ≤ (eisenClass L a b X).card := by
    apply Finset.card_le_card_of_injOn
      (fun z : Σ _ : ℕ, ℕ => (A + L * z.1, b + L * z.2))
    · rintro ⟨i, j⟩ hz
      have hj : j < ⌊f i⌋₊ := mem_range.mp (mem_sigma.mp hz).2
      have hj' : ((j + 1 : ℕ) : ℝ) ≤ earc R (↑(i + 1 : ℕ)) :=
        (Nat.le_floor_iff' (by omega : j + 1 ≠ 0)).mp hj
      have hfi_pos : 0 < earc R (↑(i + 1 : ℕ)) := lt_of_lt_of_le (by positivity) hj'
      have hiR : ((i + 1 : ℕ) : ℝ) ≤ R := by
        by_contra hgt
        unfold earc at hfi_pos
        rw [if_neg hgt] at hfi_pos
        linarith
      have hj_eq : earc R (↑(i + 1 : ℕ)) =
          (√(4 * R ^ 2 - 3 * ((i + 1 : ℕ) : ℝ) ^ 2) - ((i + 1 : ℕ) : ℝ)) / 2 := by
        unfold earc
        rw [if_pos hiR]
      rw [hj_eq] at hj'
      have h2j : 2 * ((j + 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) ≤
          √(4 * R ^ 2 - 3 * ((i + 1 : ℕ) : ℝ) ^ 2) := by linarith
      have hsq : (2 * ((j + 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ 2 ≤
          4 * R ^ 2 - 3 * ((i + 1 : ℕ) : ℝ) ^ 2 := by
        have hpos2 : 0 < 2 * ((j + 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) := by positivity
        exact (Real.le_sqrt' hpos2).mp h2j
      have hs' : ((i + 1 : ℕ) : ℝ) ^ 2 + ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) +
          ((j + 1 : ℕ) : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith
      have ht : (L * (i + 1)) ^ 2 + (L * (i + 1)) * (L * (j + 1)) + (L * (j + 1)) ^ 2 ≤ X := by
        have h := mul_le_mul_of_nonneg_right hs' (sq_nonneg (L : ℝ))
        rw [hR] at h
        exact_mod_cast (show ((L : ℝ) * ↑(i + 1 : ℕ)) ^ 2 +
            ((L : ℝ) * ↑(i + 1 : ℕ)) * ((L : ℝ) * ↑(j + 1 : ℕ)) +
            ((L : ℝ) * ↑(j + 1 : ℕ)) ^ 2 ≤ X by linarith)
      have hd : (A + L * i) ^ 2 + (A + L * i) * (b + L * j) + (b + L * j) ^ 2 ≤ X := by
        apply le_trans _ ht
        have hx : A + L * i ≤ L * (i + 1) := by rw [mul_add, mul_one]; omega
        have hy : b + L * j ≤ L * (j + 1) := by rw [mul_add, mul_one]; omega
        gcongr
      have hx : A + L * i ≤ X := by
        have hsqx : A + L * i ≤ (A + L * i) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
        omega
      have hy : b + L * j ≤ X := by
        have hsqy : b + L * j ≤ (b + L * j) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
        omega
      simp only [Finset.mem_coe, eisenClass, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨by omega, hx⟩, Nat.zero_le _, hy⟩, hd,
        by simpa [Nat.add_mul_mod_self_left] using hA.2.2,
        by simpa [Nat.add_mul_mod_self_left] using Nat.mod_eq_of_lt hb⟩
    · rintro ⟨i, j⟩ _ ⟨k, l⟩ _ he
      simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at he
      have hik := Nat.eq_of_mul_eq_mul_left hL he.1
      have hjl := Nat.eq_of_mul_eq_mul_left hL he.2
      cases hik
      cases hjl
      rfl
  change (∑ i ∈ range n, f i) - n ≤ _
  apply le_trans _ (Nat.cast_le.mpr hc)
  simp only [s, card_sigma, card_range, Nat.cast_sum]
  have hu := Finset.sum_le_sum (s := range n)
    (fun i _ => (Nat.sub_one_lt_floor (f i)).le)
  simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] using hu

private lemma eisen_upper {L a b X : ℕ} (hL : 0 < L)
    (n : ℕ) {R : ℝ} (hR : R ^ 2 * L ^ 2 = X) (hpos : 0 ≤ R) (hn : R < n) :
    ((eisenClass L a b X).card : ℝ) ≤ (∑ i ∈ range n, earc R i) + n := by
  let f : ℕ → ℝ := fun i => earc R i
  let s := (range n).sigma (fun i => range (⌊f i⌋₊ + 1))
  have hc : (eisenClass L a b X).card ≤ s.card := by
    apply Finset.card_le_card_of_injOn
      (fun z : ℕ × ℕ => (⟨z.1 / L, z.2 / L⟩ : Σ _ : ℕ, ℕ))
    · rintro ⟨i, j⟩ hz
      have hd : i ^ 2 + i * j + j ^ 2 ≤ X := (mem_filter.mp hz).2.1
      have ht : (i / L * L) ^ 2 + (i / L * L) * (j / L * L) + (j / L * L) ^ 2 ≤ X := by
        apply le_trans _ hd
        have hx := Nat.div_mul_le_self i L
        have hy := Nat.div_mul_le_self j L
        gcongr
      have hs : ((i / L : ℕ) : ℝ) ^ 2 + ((i / L : ℕ) : ℝ) * ((j / L : ℕ) : ℝ) +
          ((j / L : ℕ) : ℝ) ^ 2 ≤ R ^ 2 := by
        apply le_of_mul_le_mul_right _ (by positivity : 0 < (L : ℝ) ^ 2)
        rw [hR]
        have hcast : (((i / L * L) ^ 2 + (i / L * L) * (j / L * L) + (j / L * L) ^ 2 : ℕ) : ℝ) ≤ X := by
          exact_mod_cast ht
        push_cast at hcast
        linarith
      have hi : ((i / L : ℕ) : ℝ) ≤ R :=
        le_of_sq_le_sq (by nlinarith [Nat.cast_nonneg (α := ℝ) (i / L), Nat.cast_nonneg (α := ℝ) (j / L)]) hpos
      have hj : ((j / L : ℕ) : ℝ) ≤ f (i / L) := by
        dsimp only [f]
        unfold earc
        rw [if_pos hi]
        have hsq : (2 * ((j / L : ℕ) : ℝ) + ((i / L : ℕ) : ℝ)) ^ 2 ≤
            4 * R ^ 2 - 3 * ((i / L : ℕ) : ℝ) ^ 2 := by nlinarith
        have hrt := Real.le_sqrt_of_sq_le hsq
        linarith
      exact mem_sigma.mpr ⟨mem_range.mpr (by exact_mod_cast hi.trans_lt hn),
        mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hj))⟩
    · rintro ⟨i, j⟩ hz ⟨k, l⟩ hw he
      have hi : i % L = a ∧ j % L = b := (mem_filter.mp hz).2.2
      have hk : k % L = a ∧ l % L = b := (mem_filter.mp hw).2.2
      have hik : i / L = k / L := congrArg Sigma.fst he
      have hjl : j / L = l / L := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
      congr 1
      · have h := Nat.mod_add_div i L
        rw [hi.1, hik, ← hk.1, Nat.mod_add_div] at h
        exact h.symm
      · have h := Nat.mod_add_div j L
        rw [hi.2, hjl, ← hk.2, Nat.mod_add_div] at h
        exact h.symm
  apply le_trans (Nat.cast_le.mpr hc)
  simp only [s, card_sigma, card_range, Nat.cast_sum, Nat.cast_add,
    sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  gcongr with i
  exact Nat.floor_le (earc_nonneg (Nat.cast_nonneg i))
  simp

private lemma eisen_bound (L a b X : ℕ) (hL : 0 < L) (ha : a < L) (hb : b < L)
    (hX : 0 < X) :
    |((eisenClass L a b X).card : ℝ) / X - Real.pi / (3 * √3 * (L : ℝ) ^ 2)| ≤
      3 * (√(X : ℝ))⁻¹ := by
  let R := √(X : ℝ) / L
  let n := ⌊R⌋₊ + 1
  have hp : 0 < R := by unfold R; positivity
  have hn : R < n := Nat.lt_succ_floor R
  have hR : R ^ 2 * L ^ 2 = X := by
    unfold R
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_mul_cancel₀ _ (by positivity)]
  have he : π / (3 * √3 * (L : ℝ) ^ 2) * X = π / (3 * √3) * R ^ 2 := by
    rw [← hR]
    have hrt3 : √3 ≠ 0 := by positivity
    field_simp
  have hl := eisen_lower (X := X) hL ha hb n hp hR
  have hu := eisen_upper (a := a) (b := b) (X := X) hL n hR hp.le hn
  have hs := earc_sums hp n hn.le
  have hn' : (n : ℝ) ≤ R + 1 := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le hp.le) _
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx' : (1 : ℝ) ≤ √(X : ℝ) := Real.one_le_sqrt.mpr hx
  have hr : R ≤ √(X : ℝ) :=
    div_le_self (Real.sqrt_nonneg _) (by exact_mod_cast hL)
  have he' : 3 * (√(X : ℝ))⁻¹ * X = 3 * √(X : ℝ) := by
    conv_lhs =>
      arg 2
      rw [← Real.sq_sqrt (Nat.cast_nonneg X)]
    field_simp
  have hxp : (0 : ℝ) < X := by positivity
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hxp, div_le_iff₀ hxp,
    add_mul, add_mul, neg_mul, he, he']
  constructor <;> linarith

theorem eisenClass_limit (L a b : ℕ) (hL : 0 < L) (ha : a < L) (hb : b < L) :
    Filter.Tendsto (fun X : ℕ => ((eisenClass L a b X).card : ℝ) / X)
      Filter.atTop (nhds (Real.pi / (3 * √3 * (L : ℝ) ^ 2))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hi : Tendsto (fun X : ℕ => (√(X : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun X : ℕ => 3 * (√(X : ℝ))⁻¹) atTop (nhds 0) := by
    simpa using hi.const_mul 3
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [Real.norm_eq_abs]
  exact eisen_bound L a b X hL ha hb hX

end EisenDisc

/-! ### Part C: Good residue classes mod 2*M for Eisenstein norm -/

def goodClasses3 (M b : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 * M)) ×ˢ (Finset.range (2 * M))).filter fun z =>
    (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2) % 2 = 1 ∧ (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2) % M = b % M

namespace EisenResidue

private lemma exists_sq_neg_three_prime {p : ℕ} (hp : p.Prime) (hmod : p % 12 = 1) :
    ∃ s : ZMod p, s * s = -3 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  have hu3 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hune : (u : ZMod p) ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    rw [this, orderOf_one] at hu
    omega
  have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
    linear_combination hu3
  have hcyc : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hune)
  refine ⟨2 * (u : ZMod p) + 1, ?_⟩
  linear_combination 4 * hcyc

private lemma exists_sq_neg_three (M : ℕ) (hM_pos : 0 < M) (hM_sf : Squarefree M)
    (hM_primes : ∀ p ∈ M.primeFactors, p % 12 = 1) :
    ∃ s : ZMod M, s * s = -3 := by
  by_cases h1 : M = 1
  · subst h1
    exact ⟨0, Subsingleton.elim _ _⟩
  let p := M.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  have hpdvd : p ∣ M := Nat.minFac_dvd M
  obtain ⟨K, hK⟩ := hpdvd
  have hKpos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, mul_zero] at hK
    omega
  have hp_mem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hK ▸ dvd_mul_right p K, hM_pos.ne'⟩
  have hcop : p.Coprime K := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have hp2 : p * p ∣ M := by
      obtain ⟨t, rfl⟩ := hdvd
      exact ⟨t, by linarith⟩
    exact hp.not_isUnit (hM_sf p hp2)
  have hKsf : Squarefree K := (Nat.squarefree_mul hcop).mp (hK ▸ hM_sf) |>.2
  have hKprimes : ∀ q ∈ K.primeFactors, q % 12 = 1 := fun q hq => by
    apply hM_primes q
    rw [hK, Nat.primeFactors_mul hp.ne_zero hKpos.ne']
    exact mem_union_right _ hq
  have _ : K < M := by
    have := hp.two_le
    nlinarith
  obtain ⟨sp, hsp⟩ := exists_sq_neg_three_prime hp (hM_primes p hp_mem)
  obtain ⟨sK, hsK⟩ := exists_sq_neg_three K hKpos hKsf hKprimes
  have e := ZMod.chineseRemainder hcop
  let s : ZMod (p * K) := e.symm (sp, sK)
  have hs : s * s = -3 := by
    apply e.injective
    rw [map_mul, map_neg, map_ofNat]
    have he : e s = (sp, sK) := e.apply_symm_apply (sp, sK)
    rw [he]
    ext
    · simpa using hsp
    · simpa using hsK
  rw [hK]
  exact ⟨s, hs⟩
termination_by M
decreasing_by
  have := hp.two_le
  nlinarith

private lemma parity3 (x y : ℕ) :
    (x ^ 2 + x * y + y ^ 2) % 2 = 1 ↔
      (x : ZMod 2) + (x : ZMod 2) * (y : ZMod 2) + (y : ZMod 2) = 1 := by
  have sq : ∀ a : ZMod 2, a ^ 2 = a := by decide
  change (x ^ 2 + x * y + y ^ 2) % 2 = 1 % 2 ↔ _
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, Nat.cast_add, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_one, sq, sq]

private lemma residue_iff3 {M : ℕ} {w : ZMod M} (hw : w * (1 - w) = 1) (b : ℕ)
    (z : ℕ × ℕ) :
    z ∈ goodClasses3 M b ↔
      z.1 < 2 * M ∧ z.2 < 2 * M ∧
      (z.1 : ZMod 2) + (z.1 : ZMod 2) * (z.2 : ZMod 2) + (z.2 : ZMod 2) = 1 ∧
      ((z.1 : ZMod M) + w * z.2) * ((z.1 : ZMod M) + (1 - w) * z.2) = b := by
  simp only [goodClasses3, mem_filter, mem_product, mem_range, parity3, and_assoc]
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, Nat.cast_add, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_pow]
  have e (x y : ZMod M) : (x + w * y) * (x + (1 - w) * y) = x ^ 2 + x * y + y ^ 2 := by
    linear_combination y ^ 2 * hw
  rw [e]

private lemma inject {M : ℕ} (co : Nat.Coprime 2 M) {x y : ℕ}
    (hx : x < 2 * M) (hy : y < 2 * M) (h2 : (x : ZMod 2) = y) (hm : (x : ZMod M) = y) :
    x = y := by
  rw [ZMod.natCast_eq_natCast_iff] at h2 hm
  have h := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h2, hm⟩
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h

private lemma lift_pair {M : ℕ} [NeZero M] (co : Nat.Coprime 2 M)
    (p : ZMod 2) (u : ZMod M) :
    ∃ x : ℕ, x < 2 * M ∧ (x : ZMod 2) = p ∧ (x : ZMod M) = u := by
  let z := Nat.chineseRemainder co p.val u.val
  refine ⟨z.val, Nat.chineseRemainder_lt_mul co _ _ (by decide) (NeZero.ne _), ?_, ?_⟩
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr z.property.1, ZMod.natCast_zmod_val]
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr z.property.2, ZMod.natCast_zmod_val]

theorem card_goodClasses3 (M : ℕ) (hM_pos : 0 < M) (hM_sf : Squarefree M)
    (hM_primes : ∀ p ∈ M.primeFactors, p % 12 = 1) (b : ℕ) (hb : Nat.Coprime b M) :
    (goodClasses3 M b).card = 3 * Nat.totient M := by
  classical
  let _ : NeZero M := ⟨hM_pos.ne'⟩
  have co2 : Nat.Coprime 2 M := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    intro hd
    have e := hM_primes 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hM_pos.ne'⟩)
    norm_num at e
  have co3 : Nat.Coprime 3 M := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
    intro hd
    have e := hM_primes 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hM_pos.ne'⟩)
    norm_num at e
  have h2u : IsUnit (2 : ZMod M) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 M).mpr co2
  have h3u : IsUnit (3 : ZMod M) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 3 M).mpr co3
  obtain ⟨s, hs⟩ := exists_sq_neg_three M hM_pos hM_sf hM_primes
  have hsu : IsUnit s := isUnit_of_mul_isUnit_left (y := s) (by rw [hs]; exact h3u.neg)
  let inv2 : ZMod M := (h2u.unit⁻¹ : (ZMod M)ˣ)
  have h2inv : (2 : ZMod M) * inv2 = 1 := h2u.mul_val_inv
  let w : ZMod M := (1 + s) * inv2
  have hw_diff : 2 * w - 1 = s := by
    unfold w
    linear_combination (1 + s) * h2inv
  have hw : w * (1 - w) = 1 := by
    have h4 : 4 * (w * (1 - w) - 1) = -((2 * w - 1) ^ 2 + 3) := by ring
    rw [hw_diff, pow_two, hs] at h4
    have h4z : (2 : ZMod M) * ((2 : ZMod M) * (w * (1 - w) - 1)) = 0 := by
      linear_combination h4
    have h2z : (2 : ZMod M) * (w * (1 - w) - 1) = 0 :=
      h2u.mul_left_cancel (by simpa [mul_zero] using h4z)
    have h1z : w * (1 - w) - 1 = 0 :=
      h2u.mul_left_cancel (by simpa [mul_zero] using h2z)
    exact sub_eq_zero.mp h1z
  have hc : ∀ z ∈ goodClasses3 M b, IsUnit ((z.1 : ZMod M) + w * z.2) := by
    intro z hz
    apply isUnit_of_mul_isUnit_left (y := (z.1 : ZMod M) + (1 - w) * z.2)
    rw [((residue_iff3 hw b z).mp hz).2.2.2]
    exact (ZMod.isUnit_iff_coprime b M).mpr hb
  let P2 : Finset (ZMod 2 × ZMod 2) :=
    univ.filter fun p => p.1 + p.1 * p.2 + p.2 = 1
  have hP2card : P2.card = 3 := by decide
  have hcard : (P2 ×ˢ (univ : Finset (ZMod M)ˣ)).card = 3 * Nat.totient M := by
    rw [card_product, hP2card, card_univ, ZMod.card_units_eq_totient]
  rw [← hcard]
  refine Finset.card_bij
    (fun z hz => (((z.1 : ZMod 2), (z.2 : ZMod 2)), (hc z hz).unit))
    ?_ ?_ ?_
  · intro z hz
    have hmem := (residue_iff3 hw b z).mp hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmem.2.2.1⟩, mem_univ _⟩
  · intro z hz w' hw' h
    obtain ⟨zx, zy, _, zm⟩ := (residue_iff3 hw b z).mp hz
    obtain ⟨wx, wy, _, wm⟩ := (residue_iff3 hw b w').mp hw'
    have hp : ((z.1 : ZMod 2), (z.2 : ZMod 2)) = ((w'.1 : ZMod 2), (w'.2 : ZMod 2)) :=
      congrArg Prod.fst h
    have e1 : (z.1 : ZMod 2) = w'.1 := congrArg Prod.fst hp
    have e2 : (z.2 : ZMod 2) = w'.2 := congrArg Prod.snd hp
    have hplus : (z.1 : ZMod M) + w * z.2 = w'.1 + w * w'.2 :=
      congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) (congrArg Prod.snd h)
    have hminus : (z.1 : ZMod M) + (1 - w) * z.2 = w'.1 + (1 - w) * w'.2 := by
      apply (hc z hz).mul_left_cancel
      rw [zm, hplus, wm]
    have hyM : (z.2 : ZMod M) = w'.2 := by
      apply hsu.mul_left_cancel
      linear_combination hplus - hminus - ((z.2 : ZMod M) - w'.2) * hw_diff
    have hxM : (z.1 : ZMod M) = w'.1 := by
      linear_combination hplus - w * hyM
    exact Prod.ext (inject co2 zx wx e1 hxM) (inject co2 zy wy e2 hyM)
  · rintro ⟨⟨p1, p2⟩, u⟩ hpu
    have hp2 : p1 + p1 * p2 + p2 = 1 := (mem_filter.mp (mem_product.mp hpu).1).2
    obtain ⟨v, hv⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp u.isUnit).2 (b : ZMod M)
    obtain ⟨y, hy⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp hsu).2 ((u : ZMod M) - v)
    let x : ZMod M := (u : ZMod M) - w * y
    have hplus : x + w * y = (u : ZMod M) := by dsimp only [x]; ring
    have hminus : x + (1 - w) * y = v := by
      change s * y = (u : ZMod M) - v at hy
      dsimp only [x]
      linear_combination -hy - y * hw_diff
    obtain ⟨a, ha, ha2, haM⟩ := lift_pair co2 p1 x
    obtain ⟨c, hc', hc2, hcM⟩ := lift_pair co2 p2 y
    have hg : (a, c) ∈ goodClasses3 M b := by
      refine (residue_iff3 hw b _).mpr ⟨ha, hc', ?_, ?_⟩
      · change (a : ZMod 2) + (a : ZMod 2) * (c : ZMod 2) + (c : ZMod 2) = 1
        rw [ha2, hc2]; exact hp2
      · change ((a : ZMod M) + w * c) * ((a : ZMod M) + (1 - w) * c) = b
        rw [haM, hcM, hplus, hminus]; exact hv
    refine ⟨(a, c), hg, Prod.ext (Prod.ext ha2 hc2) (Units.ext ?_)⟩
    change (a : ZMod M) + w * c = (u : ZMod M)
    rw [haM, hcM, hplus]

end EisenResidue

/-! ### Part D: Mobius inversion, constant, and full AP mean value for d = 3 -/

namespace EisenAP
open ArithmeticFunction
open scoped Moebius

def E (z : ℕ × ℕ) : ℕ := z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2

def edisc (M b X : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 X) ×ˢ (Icc 0 X)).filter fun z =>
    E z ≤ X ∧ E z % 2 = 1 ∧ E z % M = b % M

private lemma mem_edisc {M b X : ℕ} {z : ℕ × ℕ} :
    z ∈ edisc M b X ↔ 0 < z.1 ∧ E z ≤ X ∧ E z % 2 = 1 ∧ E z % M = b % M := by
  rw [edisc, Finset.mem_filter, mem_product, mem_Icc, mem_Icc]
  unfold E
  exact ⟨fun h => ⟨h.1.1.1, h.2⟩, fun h =>
    ⟨⟨⟨h.1, by nlinarith [h.2.1]⟩, ⟨by omega, by nlinarith [h.2.1]⟩⟩, h.2⟩⟩

private theorem fiber_odd (M b X : ℕ) :
    ∑ A ∈ (Icc 1 X).filter (fun A => Odd A ∧ A % M = b % M), W 3 A =
    ((edisc M b X).filter fun z => z.1.Coprime z.2).card := by
  let t := (Icc 1 X).filter (fun A => Odd A ∧ A % M = b % M)
  let s := (edisc M b X).filter fun z => z.1.Coprime z.2
  have ht : (s : Set (ℕ × ℕ)).MapsTo E t := by
    intro z hz
    obtain ⟨h, _⟩ := mem_filter.mp (show z ∈ s from hz)
    obtain ⟨_, h1, h2, h3⟩ := mem_edisc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h1⟩, Nat.odd_iff.mpr h2, h3⟩
  rw [card_eq_sum_card_fiberwise ht]
  apply sum_congr rfl
  intro A hA
  obtain ⟨hAI, hodd, hb⟩ := mem_filter.mp hA
  have hu := (mem_Icc.mp hAI).2
  have ho := Nat.odd_iff.mp hodd
  rw [EisenGram.W_three_odd_eq A hodd]
  apply congrArg Finset.card
  ext z
  simp only [s, mem_filter, mem_edisc, primEisen, mem_product, mem_Icc]
  unfold E
  constructor
  · rintro ⟨⟨⟨hp, _⟩, _⟩, he, hc⟩
    exact ⟨⟨⟨hp, he ▸ hu, by rw [he]; exact ho, by rw [he]; exact hb⟩, hc⟩, he⟩
  · rintro ⟨⟨⟨hp, _, _, _⟩, hc⟩, he⟩
    exact ⟨⟨⟨hp, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, he, hc⟩

private def emult (M b X m : ℕ) :=
  (edisc M b X).filter fun z => m ∣ z.1 ∧ m ∣ z.2

private lemma moebius_sum (M b X : ℕ) :
    (((edisc M b X).filter fun z => z.1.Coprime z.2).card : ℝ) =
    ∑ m ∈ Icc 1 X, (μ m : ℝ) * (emult M b X m).card := by
  have h (z : ℕ × ℕ) (hz : z ∈ edisc M b X) :
      (if z.1.Coprime z.2 then (1 : ℝ) else 0) =
        ∑ m ∈ Icc 1 X, if m ∣ z.1 ∧ m ∣ z.2 then (μ m : ℝ) else 0 := by
    have hx := (mem_edisc.mp hz).1
    have hX := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).2
    have hg := Nat.gcd_pos_of_pos_left z.2 hx
    rw [← sum_filter]
    have sd : (Icc 1 X).filter (fun m => m ∣ z.1 ∧ m ∣ z.2) = (z.1.gcd z.2).divisors := by
      ext m
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, hg.ne', ne_eq, not_false_eq_true,
        and_true, Nat.dvd_gcd_iff]
      exact ⟨And.right, fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hx,
        (Nat.le_of_dvd hx hd.1).trans hX⟩, hd⟩⟩
    rw [sd, ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
    simp [Nat.coprime_iff_gcd_eq_one, apply_ite Int.cast]
  simp_rw [emult, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, mul_sum, mul_one, sum_filter]
  rw [sum_comm (s := Icc 1 X)]
  exact sum_congr rfl h

private lemma edisc_bound (M b X : ℕ) : (edisc M b X).card ≤ 2 * X := by
  have sub : edisc M b X ⊆ (Icc 1 (Nat.sqrt X)) ×ˢ (Icc 0 (Nat.sqrt X)) := by
    intro z hz
    obtain ⟨hp, hn, _⟩ := mem_edisc.mp hz
    unfold E at hn
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp, Nat.le_sqrt.mpr (by nlinarith)⟩,
      mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_sqrt.mpr (by nlinarith)⟩⟩
  apply (card_le_card sub).trans
  rw [card_product, Nat.card_Icc, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  nlinarith [Nat.le_sqrt.mp (le_refl (Nat.sqrt X))]

private def escale (m : ℕ) (z : ℕ × ℕ) := (m * z.1, m * z.2)

private lemma E_scale (m : ℕ) (z : ℕ × ℕ) : E (escale m z) = m ^ 2 * E z := by
  simp only [escale, E]
  ring

private lemma mult_coprime {M b X m : ℕ} (hb : b.Coprime M) {z : ℕ × ℕ}
    (hz : z ∈ emult M b X m) : m.Coprime (2 * M) := by
  obtain ⟨hz, hx, hy⟩ := mem_filter.mp hz
  obtain ⟨_, _, ho, hb'⟩ := mem_edisc.mp hz
  have hd : m ∣ E z := by
    unfold E
    exact dvd_add (dvd_add (dvd_pow hx (by decide : (2 : ℕ) ≠ 0)) (dvd_mul_of_dvd_left hx z.2))
      (dvd_pow hy (by decide : (2 : ℕ) ≠ 0))
  apply Nat.Coprime.of_dvd_left hd
  refine Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho), ?_⟩
  rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb']
  exact (ZMod.isUnit_iff_coprime _ _).mpr hb

private lemma scaled_class {M b m : ℕ} (hb : b.Coprime M) (hc : m.Coprime (2 * M)) :
    ∃ a : ℕ, a.Coprime M ∧ ∀ n : ℕ, ((m ^ 2 * n) % M = b % M ↔ n % M = a % M) := by
  have h := (Nat.coprime_mul_iff_right.mp hc).2.pow_left 2
  let a := ((↑(m ^ 2 : ℕ) : ZMod M)⁻¹).val * b
  have ha : m ^ 2 * a ≡ b [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
    unfold a
    rw [Nat.cast_mul, ← mul_assoc, ZMod.mul_val_inv h, one_mul]
  have hma : (m ^ 2 * a).Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hb
  refine ⟨a, (Nat.coprime_mul_iff_left.mp hma).2, fun n => ?_⟩
  change m ^ 2 * n ≡ b [MOD M] ↔ n ≡ a [MOD M]
  exact ⟨fun hn => Nat.ModEq.cancel_left_of_coprime h.symm (hn.trans ha.symm),
    fun hn => (hn.mul_left _).trans ha⟩

private lemma scaled_count {M b m a : ℕ} (hm : 0 < m) (hc : m.Coprime (2 * M))
    (ha : ∀ n : ℕ, ((m ^ 2 * n) % M = b % M ↔ n % M = a % M)) (X : ℕ) :
    (emult M b X m).card = (edisc M a (X / m ^ 2)).card := by
  have ho := Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hc).1)
  have he (z : ℕ × ℕ) : escale m z ∈ edisc M b X ↔ z ∈ edisc M a (X / m ^ 2) := by
    rw [mem_edisc, mem_edisc, E_scale, ha, Nat.le_div_iff_mul_le (by positivity),
      mul_comm (E z) (m ^ 2)]
    have hi : (m ^ 2 * E z) % 2 = E z % 2 := by
      rw [Nat.mul_mod, Nat.pow_mod, ho]
      simp
    rw [hi]
    simp [escale, hm]
  symm
  refine card_bij (fun z _ => escale m z) ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨(he z).mpr hz, dvd_mul_right _ _, dvd_mul_right _ _⟩
  · intro z _ w _ e
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm (congrArg Prod.fst e))
      (Nat.eq_of_mul_eq_mul_left hm (congrArg Prod.snd e))
  · rintro ⟨x, y⟩ hz
    obtain ⟨hh, hx, hy⟩ := mem_filter.mp hz
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨(u, v), (he _).mp hh, rfl⟩

private lemma scale_limit {d : ℕ} (hd : 0 < d) {S : ℕ → ℝ} {C : ℝ}
    (h : Tendsto (fun X : ℕ => S X / X) atTop (nhds C)) :
    Tendsto (fun X : ℕ => S (X / d) / X) atTop (nhds (C / d)) := by
  have hf : Tendsto (fun X : ℕ => ((X / d : ℕ) : ℝ) / X) atTop (nhds (1 / (d : ℝ))) := by
    have hh := (tendsto_nat_floor_mul_div_atTop (a := 1 / (d : ℝ)) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine hh.congr' (Eventually.of_forall fun X => ?_)
    simp only [Function.comp_apply, one_div, inv_mul_eq_div, Nat.floor_div_eq_div]
  rw [show C / (d : ℝ) = C * (1 / (d : ℝ)) by ring]
  refine ((h.comp (Nat.tendsto_div_const_atTop hd.ne')).mul hf).congr' ?_
  filter_upwards [eventually_ge_atTop d] with X hX
  have pos : 0 < X / d := Nat.div_pos hX hd
  have ne : ((X / d : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, div_mul_cancel₀ _ ne]

private lemma mult_empty {M b m : ℕ} (hb : b.Coprime M) (hc : ¬ m.Coprime (2 * M)) (X : ℕ) :
    emult M b X m = ∅ :=
  eq_empty_of_forall_notMem fun _ hz => hc (mult_coprime hb hz)

private noncomputable def eterm (M b X m : ℕ) : ℝ :=
  (μ m : ℝ) * (emult M b X m).card / X

private noncomputable def ecoeff (M m : ℕ) : ℝ :=
  if m.Coprime (2 * M) then (μ m : ℝ) / (m : ℝ) ^ 2 else 0

private lemma nonzero {m M : ℕ} (hc : m.Coprime (2 * M)) : 0 < m := by
  have := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hc).1
  obtain ⟨k, hk⟩ := this
  omega

private lemma partition (M b X : ℕ) (hM : 0 < M) :
    (edisc M b X).card =
      ∑ r ∈ goodClasses3 M b, (eisenClass (2 * M) r.1 r.2 X).card := by
  let S := ((Icc 1 X) ×ˢ (Icc 0 X)).filter (fun z : ℕ × ℕ => E z ≤ X)
  let f (z : ℕ × ℕ) := (z.1 % (2 * M), z.2 % (2 * M))
  have hs : edisc M b X = S.filter fun z => f z ∈ goodClasses3 M b := by
    ext z
    have h1 := Nat.mod_modEq z.1 (2 * M)
    have h2 := Nat.mod_modEq z.2 (2 * M)
    have hu : E (f z) ≡ E z [MOD 2 * M] :=
      ((h1.pow 2).add (h1.mul h2)).add (h2.pow 2)
    have ht : E (f z) % 2 = E z % 2 := hu.of_dvd (dvd_mul_right _ _)
    have hm : E (f z) % M = E z % M := hu.of_dvd (dvd_mul_left _ _)
    have hf : f z ∈ (range (2 * M)) ×ˢ (range (2 * M)) :=
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
        mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
    unfold S
    rw [edisc, mem_filter, mem_filter, mem_filter, goodClasses3, mem_filter]
    unfold E at *
    rw [ht, hm]
    tauto
  rw [hs, ← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro r _
  apply congrArg Finset.card
  ext z
  unfold S
  rw [mem_filter, eisenClass, mem_filter, mem_filter]
  simp only [f, E, and_assoc, Prod.ext_iff]

private theorem edisc_limit (M : ℕ) (hM : 0 < M) (hs : Squarefree M)
    (hp : ∀ p ∈ M.primeFactors, p % 12 = 1) (b : ℕ) (hb : b.Coprime M) :
    Tendsto (fun X : ℕ => ((edisc M b X).card : ℝ) / X) atTop
      (nhds (Real.pi * (M.totient : ℝ) / (4 * Real.sqrt 3 * (M : ℝ) ^ 2))) := by
  have he : Real.pi * (M.totient : ℝ) / (4 * Real.sqrt 3 * (M : ℝ) ^ 2) =
      ∑ _r ∈ goodClasses3 M b, Real.pi / (3 * Real.sqrt 3 * ((↑(2 * M : ℕ) : ℝ) ^ 2)) := by
    rw [sum_const, nsmul_eq_mul, EisenResidue.card_goodClasses3 M hM hs hp b hb]
    push_cast
    have hrt : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [partition M b _ hM, Nat.cast_sum, sum_div]
  rw [he]
  apply tendsto_finsetSum
  intro r hr
  obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hr).1
  exact EisenDisc.eisenClass_limit _ _ _ (by positivity) (mem_range.mp h1) (mem_range.mp h2)

private lemma mobius_inverse (N : ℕ) [NeZero N] :
    ((∏ p ∈ N.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) * (Real.pi ^ 2 / 6)) *
        (∑' m : ℕ, if m.Coprime N then (μ m : ℝ) / (m : ℝ) ^ 2 else 0) = 1 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have H := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ N) hs
  have hL := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
    (N := N) (show (2 : ℂ) ≠ 1 by norm_num)
  rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries _ hs,
      riemannZeta_two] at hL
  rw [hL] at H
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, Complex.ofReal_mul]
  refine Eq.trans ?_ H
  congr 1
  · simp [Complex.cpow_neg]
  · rw [Complex.ofReal_tsum, LSeries]
    apply tsum_congr
    intro m
    by_cases hz : m = 0
    · simp [hz, LSeries.term_def]
    by_cases hm : m.Coprime N
    · have hχ : (1 : DirichletCharacter ℂ N) m = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime m N).mpr hm)
      rw [if_pos hm]
      simp [hz, hχ]
    · have hχ : (1 : DirichletCharacter ℂ N) m = 0 :=
        MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime m N).mp hm)
      simp [hm, hz, hχ]

private lemma totient_product (M : ℕ) :
    (M.totient : ℝ) ^ 2 =
      (∏ p ∈ M.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) *
      (∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1)) * (M : ℝ) ^ 2 := by
  have ht : (M.totient : ℝ) = M * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa [Rat.cast_prod] using congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors M)
  rw [ht, mul_pow, mul_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have h : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  field_simp
  ring

private theorem mobius_const3 (M : ℕ) (hM_pos : 0 < M) (hM_sf : Squarefree M)
    (hM_primes : ∀ p ∈ M.primeFactors, p % 12 = 1) :
    (∑' m : ℕ, ecoeff M m) * (Real.pi * (M.totient : ℝ) / (4 * Real.sqrt 3 * (M : ℝ) ^ 2)) =
      (2 / (Real.pi * Real.sqrt 3)) / (M.totient : ℝ) *
        ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
  have h2 : 2 ∉ M.primeFactors := by
    intro h
    have := hM_primes 2 h
    omega
  have hM : M ≠ 0 := hM_sf.ne_zero
  have : NeZero (2 * M) := ⟨by positivity⟩
  have H := mobius_inverse (2 * M)
  rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hM, Nat.prime_two.primeFactors,
      Finset.singleton_union, Finset.prod_insert h2] at H
  let S := ∑' m : ℕ, ecoeff M m
  let P := ∏ p ∈ M.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)
  let R := ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1)
  have hc : S * P * Real.pi ^ 2 = 8 := by
    change (1 - ((↑(2 : ℕ) : ℝ) ^ 2)⁻¹) * P * (Real.pi ^ 2 / 6) * S = 1 at H
    norm_num at H
    linarith
  have hp : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM_pos
  have hrt : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hphi : (M.totient : ℝ) ^ 2 = P * R * (M : ℝ) ^ 2 := totient_product M
  calc
    _ = S * P * Real.pi ^ 2 / 8 * ((2 / (Real.pi * Real.sqrt 3)) / (M.totient : ℝ)) * R := by
      change S * _ = _
      field_simp [Real.pi_ne_zero, hrt.ne', hp.ne']
      rw [hphi]
      ring
    _ = _ := by rw [hc, div_self (by norm_num : (8 : ℝ) ≠ 0), one_mul]

private theorem odd_ap_limit (M : ℕ) (hM_pos : 0 < M) (hM_sf : Squarefree M)
    (hM_primes : ∀ p ∈ M.primeFactors, p % 12 = 1) (b : ℕ) (hb : b.Coprime M) :
    Tendsto (fun X : ℕ =>
        ((∑ A ∈ (Icc 1 X).filter (fun A => Odd A ∧ A % M = b % M), W 3 A : ℕ) : ℝ) / X)
      atTop (nhds ((2 / (Real.pi * Real.sqrt 3)) / (M.totient : ℝ) *
        ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1))) := by
  rw [← mobius_const3 M hM_pos hM_sf hM_primes, ← tsum_mul_right]
  have hd := edisc_limit M hM_pos hM_sf hM_primes
  have hlim : ∀ m : ℕ, Tendsto (fun X : ℕ => eterm M b X m) atTop
      (nhds (ecoeff M m * (Real.pi * (M.totient : ℝ) / (4 * Real.sqrt 3 * (M : ℝ) ^ 2)))) := by
    intro m
    by_cases hc : m.Coprime (2 * M)
    · obtain ⟨a, hac, ha⟩ := scaled_class hb hc
      have hp := nonzero hc
      have h := (scale_limit (d := m ^ 2) (S := fun n => ((edisc M a n).card : ℝ))
        (by positivity) (hd a hac)).const_mul (μ m : ℝ)
      simp only [eterm, scaled_count hp hc ha, ecoeff, if_pos hc, mul_div_assoc]
      convert h using 2
      push_cast
      ring
    · simp [eterm, ecoeff, hc, mult_empty hb hc]
  have hbnd : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, ‖eterm M b X m‖ ≤ 2 * (1 / (m : ℝ) ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with X hX m
    by_cases hc : m.Coprime (2 * M)
    · obtain ⟨a, _, ha⟩ := scaled_class hb hc
      have hp := nonzero hc
      have hμ : |(μ m : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := m)
      have hB := edisc_bound M a (X / m ^ 2)
      have hle : (edisc M a (X / m ^ 2)).card * m ^ 2 ≤ 2 * X := by
        apply (Nat.mul_le_mul_right (m ^ 2) hB).trans
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self X (m ^ 2))
      unfold eterm
      rw [scaled_count hp hc ha, Real.norm_eq_abs, abs_div, abs_mul,
        Nat.abs_cast, Nat.abs_cast, ← mul_div_assoc, mul_one]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) hμ).trans (by exact_mod_cast hle)
    · simp only [eterm, mult_empty hb hc, card_empty, Nat.cast_zero, mul_zero, zero_div, norm_zero]
      positivity
  have h := tendsto_tsum_of_dominated_convergence (f := eterm M b)
    (hasSum_zeta_two.summable.mul_left 2) hlim hbnd
  refine h.congr' (Eventually.of_forall fun X => ?_)
  dsimp only
  rw [fiber_odd, moebius_sum, sum_div]
  apply tsum_eq_sum
  intro m hm
  have e : emult M b X m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    have hp := nonzero (mult_coprime hb hz)
    obtain ⟨hz, hx, _⟩ := mem_filter.mp hz
    have h1 := (mem_edisc.mp hz).1
    have h2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).2
    exact hm (mem_Icc.mpr ⟨hp, (Nat.le_of_dvd h1 hx).trans h2⟩)
  simp [eterm, e]

end EisenAP

/-- Full AP mean value for W 3 A in unit progressions mod squarefree M with all p | M having p % 12 = 1. -/
theorem ap_mean_value_d3 (M : ℕ) (hM_pos : 0 < M) (hM_sf : Squarefree M)
    (hM_primes : ∀ p ∈ M.primeFactors, p % 12 = 1)
    (b : ℕ) (hb : Nat.Coprime b M) :
    Filter.Tendsto
      (fun X : ℕ =>
        ((∑ A ∈ (Finset.Icc 1 X).filter (fun A => A % M = b % M), W 3 A : ℕ) : ℝ) / X)
      Filter.atTop
      (nhds ((4 / (Real.pi * Real.sqrt 3)) / (Nat.totient M : ℝ) *
        ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1))) := by
  have co2 : Nat.Coprime 2 M := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    intro hd
    have e := hM_primes 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hM_pos.ne'⟩)
    norm_num at e
  let b' : ℕ := ((↑(2 : ℕ) : ZMod M)⁻¹).val * b
  have hb'eq : 2 * b' ≡ b [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
    unfold b'
    rw [Nat.cast_mul, ← mul_assoc, ZMod.mul_val_inv co2, one_mul]
  have hb'cop : b'.Coprime M := by
    have h2b' : (2 * b').Coprime M := by
      rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb'eq]
      exact (ZMod.isUnit_iff_coprime _ _).mpr hb
    exact (Nat.coprime_mul_iff_left.mp h2b').2
  have hmod_iff : ∀ B : ℕ, (2 * B) % M = b % M ↔ B % M = b' % M := by
    intro B
    change 2 * B ≡ b [MOD M] ↔ B ≡ b' [MOD M]
    exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime co2.symm (h.trans hb'eq.symm),
      fun h => (h.mul_left 2).trans hb'eq⟩
  have hsplit (X : ℕ) :
      (∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M), W 3 A) =
      (∑ A ∈ (Icc 1 X).filter (fun A => Odd A ∧ A % M = b % M), W 3 A) +
      2 * (∑ B ∈ (Icc 1 (X / 2)).filter (fun B => Odd B ∧ B % M = b' % M), W 3 B) := by
    let S := (Icc 1 X).filter (fun A => A % M = b % M)
    let S1 := S.filter (fun A => Odd A)
    let S2 := S.filter (fun A => ¬ Odd A ∧ Odd (A / 2))
    let S4 := S.filter (fun A => ¬ Odd A ∧ ¬ Odd (A / 2))
    have h1 : S1 = (Icc 1 X).filter (fun A => Odd A ∧ A % M = b % M) := by
      ext A; simp only [S1, S, mem_filter]; tauto
    have hS : ∑ A ∈ S, W 3 A = (∑ A ∈ S1, W 3 A) + (∑ A ∈ S2, W 3 A) + (∑ A ∈ S4, W 3 A) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun A => Odd A)]
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun A => ¬ Odd A)) (fun A => Odd (A / 2))]
      simp only [S1, S2, S4, Finset.filter_filter]
      ring
    have hS4 : ∑ A ∈ S4, W 3 A = 0 := by
      apply Finset.sum_eq_zero
      intro A hA
      have hcond := (mem_filter.mp hA).2
      have h4 : 4 ∣ A := by
        rw [Nat.odd_iff, Nat.odd_iff] at hcond
        omega
      exact EisenGram.W_three_four_dvd A h4
    have hS2 : ∑ A ∈ S2, W 3 A =
        2 * ∑ B ∈ (Icc 1 (X / 2)).filter (fun B => Odd B ∧ B % M = b' % M), W 3 B := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun B _ => 2 * B) ?_ ?_ ?_ ?_
      · intro B hB
        simp only [mem_filter, mem_Icc] at hB
        obtain ⟨⟨hB1, hB2⟩, hBodd, hBmod⟩ := hB
        simp only [S2, S, mem_filter, mem_Icc]
        refine ⟨⟨⟨by omega, by omega⟩, (hmod_iff B).mpr hBmod⟩, ?_, ?_⟩
        · rw [Nat.odd_iff]; omega
        · rw [Nat.mul_div_cancel_left B (by decide)]; exact hBodd
      · intro B₁ _ B₂ _ h; omega
      · intro A hA
        simp only [S2, S, mem_filter, mem_Icc] at hA
        obtain ⟨⟨⟨hA1, hA2⟩, hAmod⟩, hAev, hAdiv⟩ := hA
        rw [Nat.odd_iff] at hAev
        have hAe : 2 * (A / 2) = A := by omega
        refine ⟨A / 2, ?_, hAe⟩
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hAdiv, (hmod_iff (A / 2)).mp (by rw [hAe]; exact hAmod)⟩
      · intro B hB
        have hBodd := (mem_filter.mp hB).2.1
        exact (EisenGram.W_three_two_mul B hBodd).symm
    rw [hS, h1, hS2, hS4, add_zero]
  have hodd1 := EisenAP.odd_ap_limit M hM_pos hM_sf hM_primes b hb
  have hodd2 := EisenAP.odd_ap_limit M hM_pos hM_sf hM_primes b' hb'cop
  have hodd2_scaled := (EisenAP.scale_limit (d := 2) (by decide) hodd2).const_mul 2
  have hsum := hodd1.add hodd2_scaled
  have hconst :
      (2 / (Real.pi * Real.sqrt 3)) / (M.totient : ℝ) *
          (∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1)) +
      2 * ((2 / (Real.pi * Real.sqrt 3)) / (M.totient : ℝ) *
          (∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1)) / (2 : ℕ)) =
      (4 / (Real.pi * Real.sqrt 3)) / (M.totient : ℝ) *
          ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
    push_cast
    ring
  rw [hconst] at hsum
  refine hsum.congr' (Eventually.of_forall fun X => ?_)
  dsimp only
  rw [hsplit X]
  push_cast
  ring

end A121085Team

namespace A121085Team.Split
open Finset
noncomputable section

def R (n : ℕ) [NeZero n] : Finset (ZMod n) := univ.filter (fun x => x ^ 2 + 3 = 0)
def K (n : ℕ) [NeZero n] (h : ℤ) : ℂ := ∑ x ∈ R n, ZMod.stdAddChar ((h : ZMod n) * x)

private theorem crt_mem {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n)
    (x : ZMod (m*n)) :
    x ∈ R (m*n) ↔ ZMod.chineseRemainder co x ∈ R m ×ˢ R n := by
  simp only [R, mem_product, mem_filter, mem_univ, true_and]
  rw [← (ZMod.chineseRemainder co).injective.eq_iff, map_add, map_ofNat,
    map_zero, map_pow, Prod.ext_iff]
  simp only [pow_two, Prod.fst_add, Prod.fst_mul, Prod.fst_ofNat, Prod.fst_zero,
    Prod.snd_add, Prod.snd_mul, Prod.snd_ofNat, Prod.snd_zero]

theorem crtCard {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n) :
    (R (m*n)).card = (R m).card * (R n).card := by
  rw [← card_product]
  exact card_equiv (ZMod.chineseRemainder co).toEquiv (crt_mem co)

theorem crtSum {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n)
    (f : ZMod m → ZMod n → ℂ) :
    (∑ x ∈ R (m*n), f (ZMod.chineseRemainder co x).1 (ZMod.chineseRemainder co x).2)
    = ∑ y ∈ R m, ∑ z ∈ R n, f y z := by
  rw [← sum_product']
  exact sum_equiv (ZMod.chineseRemainder co).toEquiv (crt_mem co) (fun _ _ => rfl)

theorem crtK {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n)
    (h u v : ℤ) (uv : n * u + m * v = (1:ℤ)) :
    K (m*n) h = K m (h*u) * K n (h*v) := by
  unfold K
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← crtSum co (fun y z =>
    ZMod.stdAddChar (((h*u : ℤ) : ZMod m) * y) * ZMod.stdAddChar (((h*v : ℤ) : ZMod n) * z))]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast]
  simp only [Prod.fst_intCast, Prod.snd_intCast, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ← Complex.exp_add]
  congr 1
  push_cast
  have huv : (n : ℂ) * u + m * v = 1 := by exact_mod_cast uv
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  calc
    _ = 2 * Real.pi * Complex.I * ((h : ℂ) * t) / ((m : ℂ) * n) *
        ((n : ℂ) * u + m * v) := by rw [huv,mul_one]
    _ = _ := by field_simp

end
end A121085Team.Split



noncomputable section

namespace A121085Team
open Finset
open scoped ComplexConjugate

/-- A pointwise estimate turning the local defect into a linear character sum. -/
private theorem defect_point {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    (1 - (ZMod.stdAddChar (z + z)).re) / 4 ≤
      1 - ‖ZMod.stdAddChar z + ZMod.stdAddChar (-z)‖ / 2 := by
  have hc : conj (ZMod.stdAddChar (-z)) = ZMod.stdAddChar z := by
    rw [AddChar.starComp_apply (by rw [ringChar.eq (ZMod p) p]; exact (Fact.out : p.Prime).pos),
      AddChar.inv_apply,neg_neg]
  have hn (a : ZMod p) : Complex.normSq (ZMod.stdAddChar a) = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.normSq_coe]
  have h : ‖ZMod.stdAddChar z + ZMod.stdAddChar (-z)‖ ^ 2 =
      1 + 1 + 2 * (ZMod.stdAddChar (z + z)).re := by
    rw [Complex.sq_norm, Complex.normSq_add, hn, hn, hc, AddChar.map_add_eq_mul]
  nlinarith [sq_nonneg (2 - ‖ZMod.stdAddChar z + ZMod.stdAddChar (-z)‖)]

/-- The nonzero residue classes lose at least one quarter of their mass. -/
theorem localDefect {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (c : ZMod p) (hc : c ≠ 0) :
    ((p : ℝ) - 1) / 4 ≤ ∑ x : (ZMod p)ˣ,
      (1 - ‖ZMod.stdAddChar (c * (x : ZMod p)⁻¹) +
        ZMod.stdAddChar (-(c * (x : ZMod p)⁻¹))‖ / 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hc2 : c + c ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hc
  have vanish := AddChar.sum_mulShift (c+c) (ZMod.isPrimitive_stdAddChar p)
  rw [if_neg hc2] at vanish
  let f (z : ZMod p) : ℝ := (1 - (ZMod.stdAddChar (z * (c+c))).re) / 4
  have whole : ∑ z : ZMod p, f z = (p : ℝ) / 4 := by
    unfold f
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Complex.re_sum, vanish]
    simp [ZMod.card]
  have erase : ∑ z ∈ univ.erase (0 : ZMod p), f z = (p : ℝ) / 4 := by
    rw [Finset.sum_erase_eq_sub (mem_univ _), whole]
    simp [f]
  calc
    _ ≤ (p : ℝ) / 4 := by linarith
    _ = ∑ z ∈ univ.erase (0 : ZMod p), f z := erase.symm
    _ = ∑ x : (ZMod p)ˣ, f (x : ZMod p)⁻¹ := by
      symm
      refine sum_bij (fun x _ => (x : ZMod p)⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x _
        exact mem_erase.mpr ⟨inv_ne_zero x.ne_zero,mem_univ _⟩
      · intro x _ y _ h
        exact Units.ext (inv_injective h)
      · intro z hz
        exact ⟨Units.mk0 z⁻¹ (inv_ne_zero (mem_erase.mp hz).1), mem_univ _, inv_inv z⟩
    _ ≤ _ := by
      refine sum_le_sum (fun x _ => ?_)
      unfold f
      rw [mul_add,mul_comm _ c]
      exact defect_point _

end A121085Team
end



namespace A121085Team
open Finset Filter

private theorem apLift_scale {p : ℕ} (hp : 0 < p) (S : ℕ → ℝ) (C : ℝ)
    (h : Tendsto (fun X : ℕ => S X / X) atTop (nhds C)) :
    Tendsto (fun X : ℕ => S (X / p) / X) atTop (nhds (C / p)) := by
  have hf : Tendsto (fun X : ℕ => ((X / p : ℕ) : ℝ) / X) atTop (nhds (1 / (p : ℝ))) := by
    have hh := (tendsto_nat_floor_mul_div_atTop (a := 1 / (p : ℝ)) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine hh.congr' (Eventually.of_forall fun X => ?_)
    simp only [Function.comp_apply, one_div, inv_mul_eq_div, Nat.floor_div_eq_div]
  rw [show C / (p : ℝ) = C * (1 / (p : ℝ)) by ring]
  refine ((h.comp (Nat.tendsto_div_const_atTop hp.ne')).mul hf).congr' ?_
  filter_upwards [eventually_ge_atTop p] with X hX
  have pos : 0 < X / p := Nat.div_pos hX hp
  have ne : ((X / p : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, div_mul_cancel₀ _ ne]

private theorem apLift_class {p M b : ℕ} [Fact p.Prime] (hM : 0 < M) (hpM : p.Coprime M)
    (hb : b.Coprime M)
    (u : (ZMod p)ˣ) :
    ∃ a : ℕ, a.Coprime (p*M) ∧ ∀ B : ℕ,
      (B % (p*M) = a % (p*M) ↔ (B : ZMod p) = (u : ZMod p) ∧ (p*B) % M = b % M) := by
  have : NeZero M := ⟨hM.ne'⟩
  let r := ((p : ZMod M)⁻¹ * b).val
  have pr : p*r ≡ b [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [r, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
      ZMod.coe_mul_inv_eq_one p hpM, one_mul]
  obtain ⟨a, au, ar⟩ := Nat.chineseRemainder hpM (u : ZMod p).val r
  have hu : (a : ZMod p) = (u : ZMod p) := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr au, ZMod.natCast_zmod_val]
  have ha : p*a ≡ b [MOD M] := (ar.mul_left p).trans pr
  have hh : (p*a).Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hb
  refine ⟨a, Nat.coprime_mul_iff_right.mpr ⟨?_,(Nat.coprime_mul_iff_left.mp hh).2⟩, ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, hu]
    exact u.isUnit
  intro B
  change B ≡ a [MOD p*M] ↔ (B : ZMod p) = (u : ZMod p) ∧ p*B ≡ b [MOD M]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hpM, ← hu, ZMod.natCast_eq_natCast_iff]
  exact and_congr_right (fun _ => ⟨fun h => (h.mul_left p).trans ha,
    fun h => Nat.ModEq.cancel_left_of_coprime hpM.symm (h.trans ha.symm)⟩)

private theorem apLift_reindex {p M b : ℕ} [Fact p.Prime] (g : ℕ → ℝ) (f : ZMod p → ℝ)
    (a : (ZMod p)ˣ → ℕ) (ha : ∀ u : (ZMod p)ˣ, ∀ B : ℕ,
      B % (p*M) = a u % (p*M) ↔ (B : ZMod p) = (u : ZMod p) ∧ (p*B) % M = b % M)
    (X : ℕ) :
    (∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M),
      if p ∣ A ∧ p.Coprime (A / p) then g (A / p) * f ((A / p : ℕ) : ZMod p) else 0) =
    ∑ u : (ZMod p)ˣ, (∑ B ∈ (Icc 1 (X / p)).filter
      (fun B => B % (p*M) = a u % (p*M)), g B) * f (u : ZMod p) := by
  have hp := (Fact.out : p.Prime).pos
  let T := (Icc 1 (X/p)).filter fun B => (p*B) % M = b % M ∧ p.Coprime B
  calc
    _ = ∑ B ∈ T, g B * f (B : ZMod p) := by
      rw [← sum_filter]
      symm
      refine sum_bij (fun B _ => p*B) ?_ ?_ ?_ ?_
      · intro B hB
        obtain ⟨hB,h1,h2⟩ := mem_filter.mp hB
        obtain ⟨lo,hi⟩ := mem_Icc.mp hB
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,h1⟩,
          dvd_mul_right _ _, by rwa [Nat.mul_div_cancel_left B hp]⟩
        · exact Nat.mul_pos hp lo
        · rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hp).mp hi
      · intro B _ D _ eq
        exact Nat.eq_of_mul_eq_mul_left hp eq
      · intro A hA
        obtain ⟨hA,d,c⟩ := mem_filter.mp hA
        obtain ⟨hA,h1⟩ := mem_filter.mp hA
        obtain ⟨lo,hi⟩ := mem_Icc.mp hA
        refine ⟨A/p, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,Nat.div_le_div_right hi⟩,
          by rwa [Nat.mul_div_cancel' d], c⟩,Nat.mul_div_cancel' d⟩
        exact Nat.div_pos (Nat.le_of_dvd lo d) hp
      · intro B _
        rw [Nat.mul_div_cancel_left B hp]
    _ = _ := by
      simp_rw [sum_mul, sum_filter]
      rw [sum_comm]
      unfold T
      rw [sum_filter]
      refine sum_congr rfl fun B _ => ?_
      simp_rw [ha]
      by_cases good : (p*B) % M = b % M ∧ p.Coprime B
      · let u := ZMod.unitOfCoprime B good.2.symm
        rw [if_pos good, sum_eq_single u]
        · simp [u,good.1]
        · intro v _ h
          rw [if_neg]
          exact fun hv => h (Units.ext hv.1.symm)
        · simp
      · rw [if_neg good, sum_eq_zero]
        intro v _
        rw [if_neg]
        intro hv
        apply good
        exact ⟨hv.2, ((ZMod.isUnit_iff_coprime _ _).mp (hv.1.symm ▸ v.isUnit)).symm⟩

/-- Extract the terms with exactly one factor of p in an arithmetic progression.
The average of their remaining weight is uniform over the units modulo p. -/
theorem apLift {p M b : ℕ} [Fact p.Prime] (hM : 0 < M) (hpM : p.Coprime M)
    (hb : b.Coprime M) (g : ℕ → ℝ) (f : ZMod p → ℝ) (C : ℝ)
    (hm : ∀ a : ℕ, a.Coprime (p*M) → Tendsto (fun X : ℕ =>
      (∑ A ∈ (Icc 1 X).filter (fun A => A % (p*M) = a % (p*M)), g A) / X)
        atTop (nhds C)) :
    Tendsto (fun X : ℕ => (∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M),
      if p ∣ A ∧ p.Coprime (A / p) then g (A / p) * f ((A / p : ℕ) : ZMod p) else 0) / X)
      atTop (nhds (C / p * ∑ x : (ZMod p)ˣ, f (x : ZMod p))) := by
  choose a hc ha using apLift_class hM hpM hb
  simp_rw [apLift_reindex g f a ha, sum_div]
  rw [mul_sum]
  apply tendsto_finsetSum
  intro u _
  simp_rw [mul_div_right_comm]
  exact (apLift_scale (Fact.out : p.Prime).pos
    (fun Y => ∑ B ∈ (Icc 1 Y).filter (fun B => B % (p*M) = a u % (p*M)), g B)
    C (hm (a u) (hc u))).mul_const (f (u : ZMod p))

end A121085Team



namespace A121085Team.Split
noncomputable section
open Finset

/-- Density of a unit class modulo the product of the chosen split primes. -/
def dens (M : ℕ) : ℝ :=
  (4 / (Real.pi * Real.sqrt 3)) / (Nat.totient M : ℝ) *
    ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1)

theorem dens_pos {M : ℕ} (hm : 0 < M) : 0 < dens M := by
  have ht := Nat.totient_pos.mpr hm
  unfold dens
  refine mul_pos (by positivity) (prod_pos fun p hp => ?_)
  have one : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact div_pos (sub_pos.mpr one) (by positivity)

theorem dens_mul {p M : ℕ} (hp : p.Prime) (hm : 0 < M) (hc : p.Coprime M) :
    dens (p*M) = dens M / ((p : ℝ) + 1) := by
  have dis := hc.disjoint_primeFactors
  have one : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : (0 : ℝ) < Nat.totient M := by exact_mod_cast Nat.totient_pos.mpr hm
  have hsub := sub_pos.mpr one
  unfold dens
  rw [hc.primeFactors_mul, prod_union dis, hp.primeFactors, prod_singleton,
    Nat.totient_mul hc,Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
  field_simp

theorem dens_one : dens 1 = 4 / (Real.pi * Real.sqrt 3) := by
  simp [dens, Nat.totient_one]

theorem ap_extend {p M : ℕ} (hp : p.Prime) (hp1 : p % 12 = 1) (hm : 0 < M)
    (hc : p.Coprime M) (hs : Squarefree M) (hg : ∀ q ∈ M.primeFactors, q % 12 = 1) :
    Squarefree (p*M) ∧ ∀ q ∈ (p*M).primeFactors, q % 12 = 1 := by
  refine ⟨(Nat.squarefree_mul hc).mpr ⟨hp.prime.squarefree,hs⟩, ?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero hm.ne',hp.primeFactors]
  intro q hq
  rcases mem_union.mp hq with h | h
  · exact (mem_singleton.mp h).symm ▸ hp1
  · exact hg q h

end
end A121085Team.Split



namespace A121085Team
open Finset Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology
noncomputable section

/-- A residue-class pole forces divergence of the ordinary reciprocal primes.
After scaling by x - 1, each prime term is at most 1/p, uniformly for x > 1. -/
theorem splitPrimeDivergence {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then 1 / (n : ℝ) else 0 := by
  intro H
  let f (x : ℝ) (n : ℕ) := (residueClass a n / (n : ℝ) ^ x) * (x - 1)
  have ht : Tendsto (fun x => ∑' n, f x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hc (n : ℕ) : Tendsto (fun x => f x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f]
      have hp : (n : ℝ) ≠ 0 := by positivity
      have hcont : Continuous fun x => f x n := by
        unfold f
        fun_prop (disch := intros; positivity)
      simpa [f] using (hcont.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto
    have hs := H.add (summable_residueClass_non_primes_div a)
    suffices Tendsto (fun x => ∑' n, f x n) (𝓝[>] (1 : ℝ)) (𝓝 (∑' _n : ℕ, (0 : ℝ))) by
      simpa using this
    refine tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hs hc ?_
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx
    intro n
    have hpos : 0 < x - 1 := sub_pos.mpr hx.1
    have hle : x - 1 ≤ 1 := by linarith [hx.2]
    have hn0 := residueClass_nonneg a n
    change ‖f x n‖ ≤ _ + _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x n by unfold f; positivity)]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f]
    have hp : (0 : ℝ) < n := by positivity
    by_cases h : n.Prime
    · by_cases eq : (n : ZMod q) = a
      · have hv : residueClass a n = Real.log n := by
          simp [residueClass, eq, vonMangoldt_apply_prime h]
        simp only [f,h,eq,hv,true_and,if_true,zero_div,add_zero]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hp, one_mul]
        have hl := (le_div_iff₀ hpos).mp (Real.log_le_rpow_div hp.le hpos)
        calc
          _ ≤ (n : ℝ) ^ (x-1) * n := mul_le_mul_of_nonneg_right hl hp.le
          _ = _ := by rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
      · simp [f,h,eq,residueClass]
    · simp only [f,h,false_and,if_false,zero_add]
      refine (mul_le_of_le_one_right (by positivity) hle).trans ?_
      apply div_le_div_of_nonneg_left hn0 hp
      conv_lhs => rw [← Real.rpow_one n]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hc : Tendsto (fun x : ℝ => C * (x-1)) (𝓝[>] 1) (𝓝 0) := by
    have hcont : Continuous fun x : ℝ => C * (x-1) := by fun_prop
    simpa using (hcont.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto
  have hlim : (q.totient : ℝ)⁻¹ ≤ 0 + 0 := by
    apply ge_of_tendsto (ht.add hc)
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with x hx
    simp only [f,tsum_mul_right,← add_mul]
    exact (div_le_iff₀ (sub_pos.mpr hx.1)).mp (sub_le_iff_le_add.mp (hC hx))
  have hq : 0 < (q.totient : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)
  linarith

theorem smallPrimeProduct (h : ℤ) (hh : h ≠ 0) (ε : ℝ) (he : 0 < ε) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 12 = 1 ∧ ¬ p ∣ h.natAbs) ∧
      (∏ p ∈ P, (1 - 1 / (4 * (p : ℝ)))) < ε := by
  let good (p : ℕ) := p.Prime ∧ p % 12 = 1 ∧ ¬ p ∣ h.natAbs
  classical
  let g (n : ℕ) : ℝ := if good n then 1 / (n : ℝ) else 0
  have hns : ¬ Summable g := by
    intro hsum
    apply splitPrimeDivergence (a := (1 : ZMod 12)) isUnit_one
    refine (summable_congr_atTop ?_).mp hsum
    filter_upwards [eventually_gt_atTop h.natAbs] with p hp
    have hd : ¬ p ∣ h.natAbs :=
      fun hdiv => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hh) hdiv)
    have hmod : (p : ZMod 12) = 1 ↔ p % 12 = 1 := by
      simpa using ZMod.natCast_eq_natCast_iff' p 1 12
    simp [g, good,hd,hmod]
  obtain ⟨s,hs⟩ : ∃ s : Finset ℕ, -4 * Real.log ε < ∑ n ∈ s, g n := by
    by_contra! hbound
    exact hns (summable_of_sum_le (fun n => by unfold g; split <;> positivity) hbound)
  let P := s.filter good
  refine ⟨P, fun p hp => (mem_filter.mp hp).2, ?_⟩
  have hsum : -4 * Real.log ε < ∑ n ∈ P, 1 / (n : ℝ) := by
    simpa only [P,sum_filter,g] using hs
  calc
    _ ≤ ∏ p ∈ P, Real.exp (-(1 / (4 * (p : ℝ)))) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hprime := ((mem_filter.mp hp).2 : good p).1
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
        exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
      · intro p _
        rw [sub_eq_neg_add]
        exact Real.add_one_le_exp _
    _ = Real.exp ((-1 / 4) * ∑ n ∈ P, 1 / (n : ℝ)) := by
      rw [← Real.exp_sum,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ < ε := by rw [← Real.lt_log_iff_exp_lt he]; linarith

end
end A121085Team

namespace A121085Team
open Finset Filter
open scoped Topology
noncomputable section

namespace Split

theorem sumR (A : ℕ) [NeZero A] (f : ZMod (2*A) → ℂ) :
    (∑ u ∈ roots 3 A, f u) = ∑ x ∈ R (2*A), f x := by
  apply sum_bij' (fun (u : ℕ) _ => (u : ZMod (2*A))) (fun (x : ZMod (2*A)) _ => x.val)
  · intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa using (ZMod.natCast_eq_zero_iff (u^2+3) (2*A)).mpr (mem_filter.mp hu).2
  · intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr x.val_lt,?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using (mem_filter.mp hx).2
  · intro u hu
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu).1)]
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intros
    rfl

theorem cardR (A : ℕ) [NeZero A] : (R (2*A)).card = W 3 A := by
  have hh := sumR A (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  unfold W
  exact_mod_cast hh.symm

theorem expEq (A : ℕ) [NeZero A] (h : ℤ) :
    (∑ u ∈ roots 3 A, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
        ((u : ℝ) / (2 * A)))) = K (2*A) h := by
  unfold K
  rw [← sumR]
  refine sum_congr rfl fun u _ => ?_
  have eq : (h : ZMod (2*A)) * u = ((h * (u : ℤ) : ℤ) : ZMod (2*A)) := by simp
  rw [eq,ZMod.stdAddChar_coe]
  push_cast
  ring_nf

def Good (p : ℕ) : Prop := Nat.Prime p ∧ p % 12 = 1

theorem five {p : ℕ} (hp : Good p) : 5 ≤ p := by
  have := hp.1.two_le
  have := hp.2
  omega

theorem hasRoot (p : ℕ) (hp : Good p) : ∃ y : ZMod p, y ^ 2 = -3 := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hp4 : p % 4 = 1 := by have := hp.2; omega
  have one : (p : ZMod 3) = 1 := by
    have e : p % 3 = 1 := by have := hp.2; omega
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 3).mpr (by simpa using e)
  have sq : IsSquare ((3 : ℕ) : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by decide : (3 : ℕ) ≠ 2)).mpr
      (by rw [one]; exact ⟨1,by simp⟩)
  have neg := ZMod.exists_sq_eq_neg_one_iff (p := p) |>.mpr (by omega)
  obtain ⟨y,hy⟩ := neg.mul sq
  push_cast at hy
  exact ⟨y,by rw [pow_two,← hy]; ring⟩

open scoped Classical in
def rt (p : ℕ) : ZMod p := if hp : Good p then (hasRoot p hp).choose else 0

theorem rt_sq {p : ℕ} (hp : Good p) : rt p ^ 2 = -3 := by
  rw [rt,dif_pos hp]
  exact (hasRoot p hp).choose_spec

theorem two_ne {p : ℕ} (hp : Good p) : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := five hp; omega)

theorem rt_ne {p : ℕ} (hp : Good p) : rt p ≠ 0 := by
  have : Fact p.Prime := ⟨hp.1⟩
  intro h
  have := rt_sq hp
  rw [h] at this
  have nz : ((3 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.1.two_le; have := hp.2; omega)
  exact nz (by simpa using this.symm)

theorem pairR {p : ℕ} [NeZero p] (hp : Good p) : R p = {rt p,-rt p} := by
  have : Fact p.Prime := ⟨hp.1⟩
  ext x
  simp only [R,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  rw [← sq_eq_sq_iff_eq_or_eq_neg,rt_sq hp]
  exact add_eq_zero_iff_eq_neg

theorem cardPair {p : ℕ} [NeZero p] (hp : Good p) : (R p).card = 2 := by
  have : Fact p.Prime := ⟨hp.1⟩
  have ne : rt p ≠ -rt p := by
    intro h
    exact mul_ne_zero (two_ne hp) (rt_ne hp) (by rw [two_mul,add_eq_zero_iff_eq_neg.mpr h])
  rw [pairR hp,card_pair ne]

abbrev Coeff := (p : ℕ) → ZMod p

open scoped Classical in
def ratio (p : ℕ) (z : ZMod p) : ℝ :=
  if _hp : NeZero p then ‖ZMod.stdAddChar z + ZMod.stdAddChar (-z)‖ / 2 else 1

def factor (c : Coeff) (p A : ℕ) : ℝ :=
  if p ∣ A ∧ p.Coprime (A / p) then ratio p (c p * (↑(A / p) : ZMod p)⁻¹) else 1

def scale (c : Coeff) (p : ℕ) : Coeff := fun q => c q * (p : ZMod q)⁻¹

def weight (P : Finset ℕ) (c : Coeff) (A : ℕ) : ℝ :=
  W 3 A * ∏ p ∈ P, factor c p A

theorem good_coprime_two {p : ℕ} (hp : Good p) : p.Coprime 2 := by
  exact hp.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide)
    (by have := five hp; omega))

theorem W_mul {p B : ℕ} (hp : Good p) (co : p.Coprime B) :
    W 3 (p*B) = 2 * W 3 B := by
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have : NeZero B := ⟨by
    intro e
    rw [e,Nat.coprime_zero_right] at co
    exact hp.1.ne_one co⟩
  have h := crtCard ((good_coprime_two hp).mul_right co)
  rw [cardPair hp,cardR] at h
  rw [← cardR]
  have same (a b : ℕ) [NeZero a] [NeZero b] (e : a = b) : (R a).card = (R b).card := by subst b; rfl
  exact (same _ _ (by ring : 2*(p*B) = p*(2*B))).trans h

theorem factor_mul {p q : ℕ} (hp : Good p) (hq : Good q) (ne : q ≠ p) (c : Coeff) (B : ℕ) :
    factor c q (p*B) = factor (scale c p) q B := by
  have : Fact q.Prime := ⟨hq.1⟩
  have co : q.Coprime p := (Nat.coprime_primes hq.1 hp.1).mpr ne
  have iff : q ∣ p*B ↔ q ∣ B := co.dvd_mul_left
  unfold factor
  by_cases dvd : q ∣ B
  · have eq : p*B/q = p*(B/q) := Nat.mul_div_assoc p dvd
    have he : q.Coprime (p*(B/q)) ↔ q.Coprime (B/q) := Nat.coprime_mul_iff_right.trans (and_iff_right co)
    simp only [iff,dvd,eq,he,true_and]
    simp only [scale,Nat.cast_mul,mul_inv,mul_assoc]
  · simp [iff,dvd]

theorem weight_mul {P : Finset ℕ} {p : ℕ} (hg : ∀ q ∈ P, Good q) (hp : Good p)
    (hn : p ∉ P) (c : Coeff) (B : ℕ) (co : p.Coprime B) :
    weight P c (p*B) = 2 * weight P (scale c p) B := by
  have eq := prod_congr (s₁ := P) (s₂ := P) rfl
    (fun q hq => factor_mul hp (hg q hq) (fun e => hn (e ▸ hq)) c B)
  unfold weight
  rw [W_mul hp co,eq,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

def defect (p : ℕ) (u z : ZMod p) : ℝ := 1 - ratio p (u * z⁻¹)

def loss (p : ℕ) : ℝ :=
  if hp : p.Prime then
    have : Fact p.Prime := ⟨hp⟩
    ∑ x : (ZMod p)ˣ, defect p 1 x
  else 0

def shrink (p : ℕ) : ℝ := 1 - 2 * loss p / ((p : ℝ) * (p + 1))

theorem loss_eq {p : ℕ} [Fact p.Prime] (u : ZMod p) (hu : u ≠ 0) :
    ∑ x : (ZMod p)ˣ, defect p u x = loss p := by
  rw [loss,dif_pos (Fact.out : p.Prime)]
  let v := Units.mk0 _ hu
  refine Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ _ fun x => ?_
  change defect p u x = defect p 1 (↑(v⁻¹ * x) : ZMod p)
  unfold defect
  rw [Units.val_mul,Units.val_inv_eq_inv_val,mul_inv,inv_inv,one_mul]
  rfl

theorem shrink_bounds {p : ℕ} (hp : Good p) :
    0 ≤ shrink p ∧ shrink p ≤ 1 - 1 / (4 * (p : ℝ)) := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hlo : ((p : ℝ) - 1) / 4 ≤ loss p := by
    rw [← loss_eq 1 one_ne_zero]
    simpa only [defect,ratio,dif_pos (inferInstance : NeZero p)] using
      localDefect (five hp) (1 : ZMod p) one_ne_zero
  have hhi : loss p ≤ (p : ℝ) - 1 := by
    rw [← loss_eq 1 one_ne_zero]
    calc
      _ ≤ ∑ _x : (ZMod p)ˣ, (1 : ℝ) := by
        apply sum_le_sum
        intro x _
        simp only [defect,ratio,dif_pos (inferInstance : NeZero p)]
        exact sub_le_self _ (by positivity)
      _ = _ := by
        simp [ZMod.card_units_eq_totient, Nat.totient_prime hp.1, Nat.cast_sub hp.1.one_le]
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast five hp
  have pos : 0 < (p:ℝ) := by linarith
  unfold shrink
  constructor
  · rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith
  · rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem insert_weight {P : Finset ℕ} {p : ℕ} (hg : ∀ q ∈ P, Good q) (hp : Good p)
    (hn : p ∉ P) (c : Coeff) (A : ℕ) :
    weight (insert p P) c A = weight P c A - 2 *
      (if p ∣ A ∧ p.Coprime (A / p) then
        weight P (scale c p) (A / p) * defect p (c p) ((A / p : ℕ) : ZMod p) else 0) := by
  have eq : weight (insert p P) c A = weight P c A * factor c p A := by
    unfold weight
    rw [prod_insert hn]
    ring
  rw [eq,factor]
  split
  · rename_i h
    have hmul := weight_mul hg hp hn c (A / p) h.2
    rw [Nat.mul_div_cancel' h.1] at hmul
    rw [hmul]
    unfold defect
    ring
  · ring

def AP : Prop :=
  ∀ (M : ℕ), 0 < M → Squarefree M → (∀ p ∈ M.primeFactors, p % 12 = 1) →
    ∀ b : ℕ, b.Coprime M →
    Tendsto (fun X : ℕ => ((∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M), W 3 A : ℕ) : ℝ) / X)
      atTop (nhds (dens M))

theorem mean_weight (ap : AP) (P : Finset ℕ) (hg : ∀ p ∈ P, Good p)
    (c : Coeff) (hc : ∀ p ∈ P, c p ≠ 0)
    (M : ℕ) (hm : 0 < M) (hs : Squarefree M) (hq : ∀ q ∈ M.primeFactors, q%12 = 1)
    (cop : ∀ p ∈ P, p.Coprime M) (b : ℕ) (hb : b.Coprime M) :
    Tendsto (fun X : ℕ => (∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M), weight P c A) / X)
      atTop (nhds (dens M * ∏ p ∈ P, shrink p)) := by
  induction P using Finset.induction_on generalizing M b c with
  | empty => simpa [weight] using ap M hm hs hq b hb
  | @insert p P hn ih =>
    have hp := hg p (mem_insert_self _ _)
    have : Fact p.Prime := ⟨hp.1⟩
    have hpM := cop p (mem_insert_self _ _)
    have good (q) (h : q ∈ P) := hg q (mem_insert_of_mem h)
    have nz (q) (h : q ∈ P) := hc q (mem_insert_of_mem h)
    have rel (q) (h : q ∈ P) := cop q (mem_insert_of_mem h)
    have dist (q) (h : q ∈ P) : q.Coprime p :=
      (Nat.coprime_primes (good q h).1 hp.1).mpr (fun e => hn (e ▸ h))
    have sc (q) (h : q ∈ P) : scale c p q ≠ 0 := by
      have : Fact q.Prime := ⟨(good q h).1⟩
      exact mul_ne_zero (nz q h) (inv_ne_zero (fun e =>
        (good q h).1.coprime_iff_not_dvd.mp (dist q h) ((ZMod.natCast_eq_zero_iff p q).mp e)))
    have old := ih good c nz M hm hs hq rel b hb
    obtain ⟨hs',hq'⟩ := ap_extend hp.1 hp.2 hm hpM hs hq
    have extra := apLift hm hpM hb (weight P (scale c p)) (defect p (c p)) _
      (ih good (scale c p) sc (p*M) (Nat.mul_pos hp.1.pos hm) hs' hq'
        (fun q h => (dist q h).mul_right (rel q h)))
    rw [loss_eq _ (hc p (mem_insert_self _ _)),dens_mul hp.1 hm hpM] at extra
    have H := old.sub (extra.const_mul 2)
    rw [prod_insert hn]
    have pos : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
    have eq (z : ℝ) : dens M * (shrink p * z) =
        dens M * z - 2 * (dens M / ((p:ℝ)+1) * z / p * loss p) := by
      unfold shrink
      field_simp
    rw [eq]
    refine H.congr' (Eventually.of_forall fun X => ?_)
    simp only [insert_weight good hp hn,sum_sub_distrib,← mul_sum,sub_div,mul_div_assoc]

end Split
end
end A121085Team

namespace A121085Team.Split
open Finset
noncomputable section

private def phaseCoeff (h : ℤ) : Coeff := fun q =>
  (h : ZMod q) * rt q * (2 : ZMod q)⁻¹

private theorem k_modulus {m n : ℕ} [NeZero m] [NeZero n] (eq : m = n) (h : ℤ) :
    K m h = K n h := by
  subst n
  rfl

private theorem weight_bezout (P : Finset ℕ) {p B : ℕ} {u v : ℤ}
    (uv : ((2*B : ℕ) : ℤ) * u + p * v = 1) (h : ℤ) :
    weight P (phaseCoeff (h*v)) B = weight P (scale (phaseCoeff h) p) B := by
  unfold weight
  congr 1
  refine prod_congr rfl fun q _ => ?_
  by_cases dvd : q ∣ B
  · have hb := (ZMod.natCast_eq_zero_iff B q).mpr dvd
    have hv : (p : ZMod q)⁻¹ = (v : ZMod q) := by
      apply ZMod.inv_eq_of_mul_eq_one
      have hh := congrArg (fun z : ℤ => (z : ZMod q)) uv
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
        hb,mul_zero,zero_mul,zero_add,Int.cast_one] using hh
    have eq : phaseCoeff (h*v) q = scale (phaseCoeff h) p q := by
      simp only [scale, phaseCoeff, Int.cast_mul, hv]
      ring
    simp only [factor,eq]
  · simp [factor,dvd]

private theorem norm_k_prime {p B : ℕ} [Fact p.Prime] (hp : Good p) (h u v : ℤ)
    (uv : ((2*B : ℕ) : ℤ) * u + p * v = 1) (co : p.Coprime B) :
    ‖K p (h*u)‖ = 2 * factor (phaseCoeff h) p (p*B) := by
  have inv : ((2 : ZMod p) * B)⁻¹ = (u : ZMod p) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have hh := congrArg (fun z : ℤ => (z : ZMod p)) uv
    change (↑(((2*B : ℕ) : ℤ) * u + p * v) : ZMod p) = ↑(1:ℤ) at hh
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      Nat.cast_mul,Nat.cast_two,ZMod.natCast_self,zero_mul,add_zero,Int.cast_one] at hh
    exact hh
  have eq : ((h*u : ℤ) : ZMod p) * rt p = phaseCoeff h p * (B : ZMod p)⁻¹ := by
    rw [Int.cast_mul, ← inv, mul_inv, phaseCoeff]
    ring
  have ne : rt p ≠ -rt p := by
    intro e
    exact mul_ne_zero (two_ne hp) (rt_ne hp) (by rw [two_mul,add_eq_zero_iff_eq_neg.mpr e])
  rw [K,pairR hp,sum_pair ne,mul_neg,eq]
  simp only [factor,dvd_mul_right,Nat.mul_div_cancel_left _ hp.1.pos,true_and]
  rw [if_pos co,ratio,dif_pos (inferInstance : NeZero p)]
  ring

theorem boundK {P : Finset ℕ} (hg : ∀ p ∈ P, Good p) (h : ℤ) (A : ℕ) [NeZero A] :
    ‖K (2*A) h‖ ≤ weight P (fun q => (h : ZMod q) * rt q * (2 : ZMod q)⁻¹) A := by
  change ‖K (2*A) h‖ ≤ weight P (phaseCoeff h) A
  induction P using Finset.induction_on generalizing h A with
  | empty =>
    unfold K
    apply (norm_sum_le _ _).trans
    simp [weight, ZMod.stdAddChar_apply, Circle.norm_coe, cardR]
  | @insert p P hn ih =>
    have hp := hg p (mem_insert_self _ _)
    have hP : ∀ q ∈ P, Good q := fun q hq => hg q (mem_insert_of_mem hq)
    have : Fact p.Prime := ⟨hp.1⟩
    have expand : weight (insert p P) (phaseCoeff h) A =
        factor (phaseCoeff h) p A * weight P (phaseCoeff h) A := by
      rw [weight,prod_insert hn,weight,mul_left_comm]
    rw [expand]
    by_cases cond : p ∣ A ∧ p.Coprime (A / p)
    · obtain ⟨B,eq⟩ := cond.1
      subst A
      have co := cond.2
      rw [Nat.mul_div_cancel_left _ hp.1.pos] at co
      have : NeZero B := ⟨right_ne_zero_of_mul (NeZero.ne (p*B))⟩
      have cop := (good_coprime_two hp).mul_right co
      obtain ⟨u,v,bez⟩ := Nat.isCoprime_iff_coprime.mpr cop.symm
      have uv : ((2*B : ℕ) : ℤ) * u + p * v = 1 := by rw [mul_comm _ u,mul_comm _ v,bez]
      have hi := ih hP (h*v) B
      rw [weight_bezout P uv] at hi
      rw [k_modulus (Nat.mul_left_comm 2 p B), crtK cop h u v uv, norm_mul,
        weight_mul hP hp hn _ B co]
      apply (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans
      rw [norm_k_prime hp h u v uv co]
      exact le_of_eq (by ring)
    · rw [factor,if_neg cond,one_mul]
      exact ih hP h A

end
end A121085Team.Split

/-! === BEGIN ENDGAME === -/

namespace A121085Team
open Finset Filter

/-- Squeeze the normalized exponential sums between zero in norm and
averages of finite products with arbitrarily small limiting constants. -/
theorem finishCancel (h : ℤ) (hh : h ≠ 0)
    (bound : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 12 = 1 ∧ ¬ p ∣ h.natAbs) →
      ∃ (g : ℕ → ℝ) (C : ℝ), (∀ A : ℕ, 0 < A →
        ‖∑ u ∈ roots 3 A, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
          ((u : ℝ) / (2 * A)))‖ ≤ g A) ∧
        Tendsto (fun X : ℕ => (∑ A ∈ Icc 1 X, g A) / X) atTop (nhds C) ∧
        C ≤ (4 / (Real.pi * Real.sqrt 3)) * ∏ p ∈ P, (1 - 1 / (4 * (p : ℝ)))) :
    Tendsto (fun X : ℕ => (∑ A ∈ Finset.Icc 1 X, ∑ u ∈ roots 3 A,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
      atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨P,hP,hsmall⟩ := smallPrimeProduct h hh (ε / (4 / (Real.pi * Real.sqrt 3))) (by positivity)
  obtain ⟨g,C,hg,hC,hbound⟩ := bound P hP
  have hlt : C < ε := by
    refine hbound.trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < 4 / (Real.pi * Real.sqrt 3))).mp hsmall
  filter_upwards [hC.eventually (gt_mem_nhds hlt)] with X hx
  rw [dist_zero_right, norm_div, Complex.norm_natCast]
  apply lt_of_le_of_lt _ hx
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun A hA => hg A (mem_Icc.mp hA).1)

end A121085Team

namespace A121085Team
open Finset Filter Split

theorem exp_sum_vanish_d3
    (ap : ∀ (M : ℕ), 0 < M → Squarefree M → (∀ p ∈ M.primeFactors, p % 12 = 1) →
      ∀ b : ℕ, b.Coprime M →
      Tendsto (fun X : ℕ => ((∑ A ∈ (Icc 1 X).filter (fun A => A % M = b % M), W 3 A : ℕ) : ℝ) / X)
        atTop (nhds ((4 / (Real.pi * Real.sqrt 3)) / (Nat.totient M : ℝ) *
          ∏ p ∈ M.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1))))
    (h : ℤ) (hh : h ≠ 0) :
    Tendsto (fun X : ℕ => (∑ A ∈ Finset.Icc 1 X, ∑ u ∈ roots 3 A,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u : ℝ) / (2 * A)))) / (X : ℂ))
        atTop (nhds 0) := by
  apply finishCancel h hh
  intro P hP
  let c : Coeff := fun q => (h : ZMod q) * rt q * (2 : ZMod q)⁻¹
  have good (p) (hp : p ∈ P) : Good p := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have nz (p) (hp : p ∈ P) : c p ≠ 0 := by
    have : Fact p.Prime := ⟨(good p hp).1⟩
    have z : (h : ZMod p) ≠ 0 := by
      intro he
      apply (hP p hp).2.2
      exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp he)
    exact mul_ne_zero (mul_ne_zero z (rt_ne (good p hp))) (inv_ne_zero (two_ne (good p hp)))
  refine ⟨weight P c, dens 1 * ∏ p ∈ P, shrink p, ?_, ?_, ?_⟩
  · intro A ha
    have : NeZero A := ⟨ha.ne'⟩
    rw [expEq]
    exact boundK good h A
  · have H := mean_weight ap P good c nz 1 (by decide) squarefree_one
      (by simp) (by simp) 0 (by simp)
    simpa [Nat.mod_one] using H
  · rw [dens_one]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun p hp => (shrink_bounds (good p hp)).1)
      (fun p hp => (shrink_bounds (good p hp)).2)) (by positivity)

end A121085Team

theorem OMA.solution : type_of% @OMA.S_oeis_a121085.main := by
  have h0 : Filter.Tendsto
      (fun X : ℕ => ((∑ A ∈ Finset.Icc 1 X, A121085Team.W 3 A : ℕ) : ℝ) / X)
      Filter.atTop (nhds (4 / (Real.pi * Real.sqrt 3))) := by
    have h := A121085Team.ap_mean_value_d3 1 (by decide) squarefree_one (by simp) 0 (by simp)
    simpa [Nat.mod_one, Nat.totient_one] using h
  exact A121085Team.finish_a121085 h0
    (fun h hh => A121085Team.exp_sum_vanish_d3 A121085Team.ap_mean_value_d3 h hh)
