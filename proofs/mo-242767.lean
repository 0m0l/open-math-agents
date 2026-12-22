import OMAStatements.S_mo_242767
import Mathlib

-- Problem: Hausdorff Dimension of Exceptional Set for Carleson's Theorem
-- Upstream: formal-conjectures statements/mo-242767.lean:0 (declaration OMA.S_mo_242767.main)
-- Credit: @meishijin10086 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_242767

open Filter MeasureTheory Set BigOperators
open scoped ENNReal NNReal Topology

noncomputable def trigPoly (c : ℤ → ℂ) (S : Finset ℤ) (x : ℝ) : ℂ :=
  ∑ k ∈ S, c k * fourier k (x : AddCircle (1 : ℝ))

lemma fourier_one_eq_exp (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle (1 : ℝ)) = Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  rw [fourier_coe_apply]
  simp

lemma integral_exp_two_pi_I_int (m : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * m * x)) =
      if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * m
    have hc : c ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hm'
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * t) / c) (Complex.exp (c * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (Complex.exp (c * x) * c) x :=
        h1.cexp
      simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * t)) volume (0 : ℝ) 1 := by
      exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have h1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      have heq : c * (1 : ℝ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp [c]; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have h0 : Complex.exp (c * (0 : ℝ)) = 1 := by
      simp
    have hfun : (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * m * x)) =
        (fun t : ℝ => Complex.exp (c * t)) := by
      funext t
      simp [c]
    rw [hfun, hval, h1, h0, sub_self]

lemma parseval_trigPoly (c : ℤ → ℂ) (S : Finset ℤ) :
    (∫ x in (0 : ℝ)..1, ‖trigPoly c S x‖ ^ 2) = ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have hpoint : ∀ x : ℝ,
      ‖trigPoly c S x‖ ^ 2 =
        (∑ k ∈ S, ∑ l ∈ S,
          (c k * starRingEnd ℂ (c l)) *
            Complex.exp (2 * Real.pi * Complex.I * (k - l : ℤ) * x)).re := by
    intro x
    have hsq : ‖trigPoly c S x‖ ^ 2 = (trigPoly c S x * starRingEnd ℂ (trigPoly c S x)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsq]
    congr 1
    simp only [trigPoly, fourier_one_eq_exp, map_sum, map_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * l * x)) =
        Complex.exp (-(2 * Real.pi * Complex.I * l * x)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [hconj]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * k * x) *
        Complex.exp (-(2 * Real.pi * Complex.I * l * x)) =
        Complex.exp (2 * Real.pi * Complex.I * (k - l : ℤ) * x) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      c k * Complex.exp (2 * Real.pi * Complex.I * k * x) *
          (starRingEnd ℂ (c l) * Complex.exp (-(2 * Real.pi * Complex.I * l * x)))
        = (c k * starRingEnd ℂ (c l)) *
          (Complex.exp (2 * Real.pi * Complex.I * k * x) *
            Complex.exp (-(2 * Real.pi * Complex.I * l * x))) := by ring
      _ = (c k * starRingEnd ℂ (c l)) *
          Complex.exp (2 * Real.pi * Complex.I * (k - l : ℤ) * x) := by rw [hexp]
  simp_rw [hpoint]
  have hint_inner : ∀ k ∈ S, IntervalIntegrable
      (fun x : ℝ => ∑ l ∈ S, (c k * starRingEnd ℂ (c l)) *
        Complex.exp (2 * Real.pi * Complex.I * (k - l : ℤ) * x)) volume 0 1 := by
    intro k _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint_all : IntervalIntegrable
      (fun x : ℝ => ∑ k ∈ S, ∑ l ∈ S, (c k * starRingEnd ℂ (c l)) *
        Complex.exp (2 * Real.pi * Complex.I * (k - l : ℤ) * x)) volume 0 1 := by
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint_all
  change (∫ x in (0 : ℝ)..1, Complex.reCLM (∑ k ∈ S, ∑ l ∈ S,
    (c k * starRingEnd ℂ (c l)) *
      Complex.exp (2 * Real.pi * Complex.I * (k - l : ℤ) * x))) = _
  rw [hre]
  simp only [Complex.reCLM_apply]
  rw [intervalIntegral.integral_finsetSum hint_inner]
  have hterm : ∀ k ∈ S,
      (∫ x in (0 : ℝ)..1, ∑ l ∈ S, (c k * starRingEnd ℂ (c l)) *
        Complex.exp (2 * Real.pi * Complex.I * (k - l : ℤ) * x)) =
      c k * starRingEnd ℂ (c k) := by
    intro k hk
    have hint_l : ∀ l ∈ S, IntervalIntegrable
        (fun x : ℝ => (c k * starRingEnd ℂ (c l)) *
          Complex.exp (2 * Real.pi * Complex.I * (k - l : ℤ) * x)) volume 0 1 := by
      intro l _
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_finsetSum hint_l]
    have hsub : ∀ l ∈ S,
        (∫ x in (0 : ℝ)..1, (c k * starRingEnd ℂ (c l)) *
          Complex.exp (2 * Real.pi * Complex.I * (k - l : ℤ) * x)) =
        if l = k then c k * starRingEnd ℂ (c k) else 0 := by
      intro l _
      rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int (k - l)]
      by_cases hlk : l = k
      · subst hlk; simp
      · have hne : k - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlk)
        simp [hlk, hne]
    rw [Finset.sum_congr rfl hsub]
    simp [hk]
  rw [Finset.sum_congr rfl hterm, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma hasDerivAt_trigPoly (c : ℤ → ℂ) (S : Finset ℤ) (x : ℝ) :
    HasDerivAt (trigPoly c S)
      (trigPoly (fun k => (2 * Real.pi * Complex.I * k) * c k) S x) x := by
  have hfun : trigPoly c S = fun t : ℝ => ∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I * k * t) := by
    funext t
    simp only [trigPoly, fourier_one_eq_exp]
  rw [hfun]
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I * k * t))
      (∑ k ∈ S, (2 * Real.pi * Complex.I * k) * c k *
        Complex.exp (2 * Real.pi * Complex.I * k * x)) x := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ))
        (2 * Real.pi * Complex.I * (k : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * Complex.I * (k : ℂ))
    have h2 : HasDerivAt
        (fun t : ℝ => c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))
        ((2 * Real.pi * Complex.I * (k : ℂ)) * c k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) x :=
      ((h1.cexp).const_mul (c k)).congr_deriv (by ring)
    exact h2
  simpa only [trigPoly, fourier_one_eq_exp] using hsum

lemma continuous_trigPoly (c : ℤ → ℂ) (S : Finset ℤ) : Continuous (trigPoly c S) := by
  have hfun : trigPoly c S = fun t : ℝ => ∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I * k * t) := by
    funext t
    simp only [trigPoly, fourier_one_eq_exp]
  rw [hfun]
  fun_prop

lemma parseval_trigPoly_deriv (c : ℤ → ℂ) (S : Finset ℤ) :
    (∫ x in (0 : ℝ)..1,
      ‖trigPoly (fun k => (2 * Real.pi * Complex.I * k) * c k) S x‖ ^ 2) =
    ∑ k ∈ S, (2 * Real.pi * (k : ℝ)) ^ 2 * ‖c k‖ ^ 2 := by
  rw [parseval_trigPoly]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnorm : ‖(2 * Real.pi * Complex.I * (k : ℂ)) * c k‖ = |2 * Real.pi * (k : ℝ)| * ‖c k‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    simp [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
  rw [hnorm, mul_pow, sq_abs]

lemma intervalIntegral_sq_le_mul_integral_sq {f : ℝ → ℝ} {u h : ℝ} (hh : 0 < h)
    (hf : Continuous f) :
    (∫ r in u..(u + h), f r) ^ 2 ≤ h * (∫ r in u..(u + h), (f r) ^ 2) := by
  set I : ℝ := ∫ r in u..(u + h), f r
  set c : ℝ := I / h
  have hnonneg : 0 ≤ ∫ r in u..(u + h), (f r - c) ^ 2 := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro r _
    exact sq_nonneg _
  have hexp : (∫ r in u..(u + h), (f r - c) ^ 2) =
      (∫ r in u..(u + h), (f r) ^ 2) - 2 * c * I + c ^ 2 * h := by
    have h1 : (fun r => (f r - c) ^ 2) = (fun r => (f r) ^ 2 - 2 * c * f r + c ^ 2) := by
      funext r; ring
    rw [h1]
    have hi1 : IntervalIntegrable (fun r => (f r) ^ 2) volume u (u + h) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hi2 : IntervalIntegrable (fun r => 2 * c * f r) volume u (u + h) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hi3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume u (u + h) :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp [smul_eq_mul, I, mul_comm]
  rw [hexp] at hnonneg
  have hmul : 0 ≤ h * ((∫ r in u..(u + h), (f r) ^ 2) - 2 * c * I + c ^ 2 * h) :=
    mul_nonneg hh.le hnonneg
  have hsimp : h * ((∫ r in u..(u + h), (f r) ^ 2) - 2 * c * I + c ^ 2 * h) =
      h * (∫ r in u..(u + h), (f r) ^ 2) - I ^ 2 := by
    have hhne : h ≠ 0 := hh.ne'
    dsimp only [c]
    field_simp
    ring
  linarith

lemma norm_sq_le_sobolev {g g' : ℝ → ℂ} {u h : ℝ} (hh : 0 < h)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') :
    ∀ x ∈ Set.Icc u (u + h),
      ‖g x‖ ^ 2 ≤ (2 / h) * (∫ t in u..(u + h), ‖g t‖ ^ 2) +
        2 * h * (∫ t in u..(u + h), ‖g' t‖ ^ 2) := by
  intro x hx
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  set J : ℝ := ∫ r in u..(u + h), ‖g' r‖
  have hJ_sq : J ^ 2 ≤ h * (∫ r in u..(u + h), ‖g' r‖ ^ 2) :=
    intervalIntegral_sq_le_mul_integral_sq hh (continuous_norm.comp hg')
  have hpt : ∀ t ∈ Set.Icc u (u + h),
      ‖g x‖ ^ 2 ≤ 2 * ‖g t‖ ^ 2 + 2 * h * (∫ r in u..(u + h), ‖g' r‖ ^ 2) := by
    intro t ht
    have hftc : (∫ r in t..x, g' r) = g x - g t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hg r)
        (hg'.intervalIntegrable t x)
    have hdiff : ‖g x - g t‖ ≤ J := by
      rw [← hftc]
      have h1 : ‖∫ r in t..x, g' r‖ ≤ |∫ r in t..x, ‖g' r‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
      have h2 : |∫ r in t..x, ‖g' r‖| ≤ J := by
        rcases le_total t x with htx | hxt
        · rw [abs_of_nonneg (intervalIntegral.integral_nonneg htx fun r _ => norm_nonneg _)]
          have hlo : (∫ r in u..t, ‖g' r‖) ≥ 0 :=
            intervalIntegral.integral_nonneg ht.1 fun r _ => norm_nonneg _
          have hhi : (∫ r in x..(u + h), ‖g' r‖) ≥ 0 :=
            intervalIntegral.integral_nonneg hx.2 fun r _ => norm_nonneg _
          have hadd1 := intervalIntegral.integral_add_adjacent_intervals
            ((continuous_norm.comp hg').intervalIntegrable (μ := volume) u t)
            ((continuous_norm.comp hg').intervalIntegrable (μ := volume) t x)
          have hadd2 := intervalIntegral.integral_add_adjacent_intervals
            ((continuous_norm.comp hg').intervalIntegrable (μ := volume) u x)
            ((continuous_norm.comp hg').intervalIntegrable (μ := volume) x (u + h))
          dsimp only [J, Function.comp_apply] at hadd1 hadd2 ⊢
          linarith
        · rw [intervalIntegral.integral_symm x t, abs_neg]
          rw [abs_of_nonneg (intervalIntegral.integral_nonneg hxt fun r _ => norm_nonneg _)]
          have hlo : (∫ r in u..x, ‖g' r‖) ≥ 0 :=
            intervalIntegral.integral_nonneg hx.1 fun r _ => norm_nonneg _
          have hhi : (∫ r in t..(u + h), ‖g' r‖) ≥ 0 :=
            intervalIntegral.integral_nonneg ht.2 fun r _ => norm_nonneg _
          have hadd1 := intervalIntegral.integral_add_adjacent_intervals
            ((continuous_norm.comp hg').intervalIntegrable (μ := volume) u x)
            ((continuous_norm.comp hg').intervalIntegrable (μ := volume) x t)
          have hadd2 := intervalIntegral.integral_add_adjacent_intervals
            ((continuous_norm.comp hg').intervalIntegrable (μ := volume) u t)
            ((continuous_norm.comp hg').intervalIntegrable (μ := volume) t (u + h))
          dsimp only [J, Function.comp_apply] at hadd1 hadd2 ⊢
          linarith
      exact h1.trans h2
    have htri : ‖g x‖ ≤ ‖g t‖ + J := by
      have := norm_le_norm_add_norm_sub' (g x) (g t)
      linarith
    have hgx_sq : ‖g x‖ ^ 2 ≤ (‖g t‖ + J) ^ 2 := by
      nlinarith [norm_nonneg (g x), norm_nonneg (g t),
        show 0 ≤ J from intervalIntegral.integral_nonneg (by linarith) fun r _ => norm_nonneg _]
    nlinarith [sq_nonneg (‖g t‖ - J)]
  have hint_le :
      (∫ _t in u..(u + h), ‖g x‖ ^ 2) ≤
      ∫ t in u..(u + h), (2 * ‖g t‖ ^ 2 + 2 * h * (∫ r in u..(u + h), ‖g' r‖ ^ 2)) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact intervalIntegrable_const
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact hpt
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hint_le
  simp only [add_sub_cancel_left, smul_eq_mul] at hint_le
  have hdiv : ‖g x‖ ^ 2 ≤
      (2 * (∫ t in u..(u + h), ‖g t‖ ^ 2) + h * (2 * h * (∫ r in u..(u + h), ‖g' r‖ ^ 2))) / h := by
    rw [le_div_iff₀ hh]
    linarith
  have hsimp :
      (2 * (∫ t in u..(u + h), ‖g t‖ ^ 2) + h * (2 * h * (∫ r in u..(u + h), ‖g' r‖ ^ 2))) / h =
      (2 / h) * (∫ t in u..(u + h), ‖g t‖ ^ 2) + 2 * h * (∫ r in u..(u + h), ‖g' r‖ ^ 2) := by
    have hhne : h ≠ 0 := hh.ne'
    field_simp
  linarith

lemma sum_dyadic_intervalIntegral (f : ℝ → ℝ) (hf : Continuous f) (m : ℕ) :
    (∑ r ∈ Finset.range (2 ^ m),
      ∫ t in ((r : ℝ) * (2 : ℝ)⁻¹ ^ m)..(((r : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m), f t) =
    ∫ t in (0 : ℝ)..1, f t := by
  set h : ℝ := (2 : ℝ)⁻¹ ^ m
  have hgen : ∀ k : ℕ,
      (∑ r ∈ Finset.range k, ∫ t in ((r : ℝ) * h)..(((r : ℝ) + 1) * h), f t) =
      ∫ t in (0 : ℝ)..((k : ℝ) * h), f t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) 0 ((k : ℝ) * h))
        (hf.intervalIntegrable (μ := volume) ((k : ℝ) * h) (((k : ℝ) + 1) * h))
      simpa [Nat.cast_succ] using hadj
  rw [hgen (2 ^ m)]
  have h1 : ((2 ^ m : ℕ) : ℝ) * h = 1 := by
    simp only [h, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
    exact mul_inv_cancel₀ (by positivity)
  rw [h1]

def dyadicNatBlock0 (j q : ℕ) : Finset ℕ :=
  Finset.Ico (q * 2 ^ j) ((q + 1) * 2 ^ j)

def dyadicNatBlock (m j q : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ m + q * 2 ^ j) (2 ^ m + (q + 1) * 2 ^ j)

lemma binary_decomp_Ico : ∀ m L : ℕ, L ≤ 2 ^ m →
    ∃ S : Finset (ℕ × ℕ),
      S.card ≤ m + 1 ∧
      (∀ p ∈ S, p.1 ≤ m ∧ p.2 < 2 ^ (m - p.1)) ∧
      (S : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => dyadicNatBlock0 p.1 p.2) ∧
      S.biUnion (fun p => dyadicNatBlock0 p.1 p.2) = Finset.Ico 0 L := by
  intro m
  induction m with
  | zero =>
    intro L hL
    by_cases h0 : L = 0
    · subst h0
      refine ⟨∅, by simp, by simp, by simp, by simp⟩
    · have h1 : L = 1 := by omega
      subst h1
      refine ⟨{(0, 0)}, by simp, ?_, by simp, ?_⟩
      · intro p hp
        simp only [Finset.mem_singleton] at hp
        subst hp
        simp
      · ext x
        simp [dyadicNatBlock0]
  | succ m ih =>
    intro L hL
    by_cases hfull : L = 2 ^ (m + 1)
    · subst hfull
      refine ⟨{(m + 1, 0)}, by simp, ?_, by simp, ?_⟩
      · intro p hp
        simp only [Finset.mem_singleton] at hp
        subst hp
        simp
      · ext x
        simp [dyadicNatBlock0]
    · have hlt : L < 2 ^ (m + 1) := by omega
      have hhalf : L / 2 ≤ 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      obtain ⟨S₀, hcard₀, hbound₀, hdisj₀, hunion₀⟩ := ih (L / 2) hhalf
      let lift : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 1, p.2)
      have hlift_inj : Function.Injective lift := by
        rintro ⟨a, b⟩ ⟨c, d⟩ h
        simp only [lift, Prod.mk.injEq] at h
        exact Prod.ext (by omega) h.2
      let S₁ : Finset (ℕ × ℕ) := S₀.image lift
      have hcard₁ : S₁.card ≤ m + 1 := (Finset.card_image_le).trans hcard₀
      have hbound₁ : ∀ p ∈ S₁, p.1 ≤ m + 1 ∧ p.2 < 2 ^ (m + 1 - p.1) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨⟨j, q⟩, hmem, rfl⟩
        obtain ⟨hj, hq⟩ := hbound₀ _ hmem
        dsimp only [lift]
        refine ⟨by omega, ?_⟩
        have hsub_eq : m + 1 - (j + 1) = m - j := by omega
        rw [hsub_eq]
        exact hq
      have hblock_div : ∀ j q x : ℕ,
          x ∈ dyadicNatBlock0 (j + 1) q ↔ x / 2 ∈ dyadicNatBlock0 j q := by
        intro j q x
        simp only [dyadicNatBlock0, Finset.mem_Ico]
        have h1 : q * 2 ^ (j + 1) = (q * 2 ^ j) * 2 := by ring
        have h2 : (q + 1) * 2 ^ (j + 1) = ((q + 1) * 2 ^ j) * 2 := by ring
        rw [h1, h2, Nat.le_div_iff_mul_le (by norm_num), Nat.div_lt_iff_lt_mul (by norm_num)]
      have hdisj₁ : (S₁ : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => dyadicNatBlock0 p.1 p.2) := by
        intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
        have hne₀ : p₀ ≠ q₀ := fun heq => hpq (congrArg lift heq)
        have hd₀ : Disjoint (dyadicNatBlock0 p₀.1 p₀.2) (dyadicNatBlock0 q₀.1 q₀.2) :=
          hdisj₀ hp₀ hq₀ hne₀
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left] at hd₀ ⊢
        intro x hx1 hx2
        exact hd₀ ((hblock_div p₀.1 p₀.2 x).mp hx1) ((hblock_div q₀.1 q₀.2 x).mp hx2)
      have hunion₁ : S₁.biUnion (fun p => dyadicNatBlock0 p.1 p.2) = Finset.Ico 0 (2 * (L / 2)) := by
        ext x
        simp only [S₁, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico, zero_le, true_and]
        constructor
        · rintro ⟨p, ⟨p₀, hp₀, rfl⟩, hx⟩
          have hdiv : x / 2 ∈ S₀.biUnion (fun p => dyadicNatBlock0 p.1 p.2) :=
            Finset.mem_biUnion.mpr ⟨p₀, hp₀, (hblock_div p₀.1 p₀.2 x).mp hx⟩
          rw [hunion₀, Finset.mem_Ico] at hdiv
          omega
        · intro hx
          have hdiv : x / 2 ∈ Finset.Ico 0 (L / 2) := by
            rw [Finset.mem_Ico]
            omega
          rw [← hunion₀, Finset.mem_biUnion] at hdiv
          rcases hdiv with ⟨p₀, hp₀, hxp⟩
          exact ⟨lift p₀, ⟨p₀, hp₀, rfl⟩, (hblock_div p₀.1 p₀.2 x).mpr hxp⟩
      by_cases heven : L % 2 = 0
      · refine ⟨S₁, by omega, hbound₁, hdisj₁, ?_⟩
        rw [hunion₁]
        congr 1
        omega
      · have hlast_not : (0, 2 * (L / 2)) ∉ S₁ := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨p₀, _, heq⟩
          simp [lift] at heq
        refine ⟨insert (0, 2 * (L / 2)) S₁, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hlast_not]
          omega
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · simp only [Nat.sub_zero]
            exact ⟨Nat.zero_le _, by omega⟩
          · exact hbound₁ p hp'
        · rw [Finset.coe_insert]
          refine Set.pairwiseDisjoint_insert.mpr ⟨hdisj₁, ?_⟩
          intro q hq _
          have hsub : dyadicNatBlock0 q.1 q.2 ⊆ Finset.Ico 0 (2 * (L / 2)) := by
            rw [← hunion₁]
            exact Finset.subset_biUnion_of_mem (fun p => dyadicNatBlock0 p.1 p.2) hq
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hmem := hsub hx2
          simp only [dyadicNatBlock0, Finset.mem_Ico] at hx1 hmem
          omega
        · rw [Finset.biUnion_insert, hunion₁]
          ext x
          simp only [Finset.mem_union, dyadicNatBlock0, Finset.mem_Ico, zero_le, true_and]
          omega

def symSet (B : Finset ℕ) : Finset ℤ :=
  B.image (fun n : ℕ => (n : ℤ)) ∪ B.image (fun n : ℕ => -(n : ℤ))

lemma symSet_pos_disjoint {B : Finset ℕ} (hB : ∀ n ∈ B, 1 ≤ n) :
    Disjoint (B.image (fun n : ℕ => (n : ℤ))) (B.image (fun n : ℕ => -(n : ℤ))) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rcases Finset.mem_image.mp hz1 with ⟨n, hn, rfl⟩
  rcases Finset.mem_image.mp hz2 with ⟨k, hk, heq⟩
  have hn1 := hB n hn
  have hk1 := hB k hk
  omega

lemma symSet_disjoint_of_disjoint {B₁ B₂ : Finset ℕ}
    (h1 : ∀ n ∈ B₁, 1 ≤ n) (h2 : ∀ n ∈ B₂, 1 ≤ n) (hd : Disjoint B₁ B₂) :
    Disjoint (symSet B₁) (symSet B₂) := by
  rw [Finset.disjoint_left] at hd ⊢
  intro z hz1 hz2
  simp only [symSet, Finset.mem_union, Finset.mem_image] at hz1 hz2
  rcases hz1 with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ <;> rcases hz2 with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
  · exact hd hn (by exact (show k = n by omega) ▸ hk)
  · have := h1 n hn; have := h2 k hk; omega
  · have := h1 n hn; have := h2 k hk; omega
  · exact hd hn (by exact (show k = n by omega) ▸ hk)

lemma symSet_biUnion {ι : Type*} (S : Finset ι) (f : ι → Finset ℕ) :
    symSet (S.biUnion f) = S.biUnion (fun i => symSet (f i)) := by
  ext z
  simp only [symSet, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro (⟨n, ⟨i, hi, hn⟩, rfl⟩ | ⟨n, ⟨i, hi, hn⟩, rfl⟩)
    · exact ⟨i, hi, Or.inl ⟨n, hn, rfl⟩⟩
    · exact ⟨i, hi, Or.inr ⟨n, hn, rfl⟩⟩
  · rintro ⟨i, hi, ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩⟩
    · exact Or.inl ⟨n, ⟨i, hi, hn⟩, rfl⟩
    · exact Or.inr ⟨n, ⟨i, hi, hn⟩, rfl⟩

lemma sum_symSet {B : Finset ℕ} (hB : ∀ n ∈ B, 1 ≤ n) (f : ℤ → ℝ) :
    (∑ k ∈ symSet B, f k) = ∑ n ∈ B, (f (n : ℤ) + f (-(n : ℤ))) := by
  rw [symSet, Finset.sum_union (symSet_pos_disjoint hB)]
  rw [Finset.sum_image (g := fun n : ℕ => (n : ℤ)) (fun a _ b _ h => Int.ofNat.inj h)]
  rw [Finset.sum_image (g := fun n : ℕ => -(n : ℤ)) (fun a _ b _ h => Int.ofNat.inj (neg_inj.mp h))]
  rw [Finset.sum_add_distrib]

lemma partialSum_sub_eq_trigPoly (a : ℤ → ℂ) {m N : ℕ} (hN : 2 ^ m ≤ N) (x : ℝ) :
    OMA.S_mo_242767.partialSum a N x - OMA.S_mo_242767.partialSum a (2 ^ m - 1) x =
      trigPoly a (symSet (Finset.Ico (2 ^ m) (N + 1))) x := by
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsub : Finset.Icc (-((2 ^ m - 1 : ℕ) : ℤ)) ((2 ^ m - 1 : ℕ) : ℤ) ⊆
      Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hsdiff : Finset.Icc (-(N : ℤ)) (N : ℤ) \
      Finset.Icc (-((2 ^ m - 1 : ℕ) : ℤ)) ((2 ^ m - 1 : ℕ) : ℤ) =
      symSet (Finset.Ico (2 ^ m) (N + 1)) := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Icc, symSet, Finset.mem_union,
      Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hnot⟩
      by_cases hpos : 0 ≤ k
      · left
        refine ⟨k.toNat, ⟨?_, ?_⟩, by omega⟩ <;> omega
      · right
        refine ⟨(-k).toNat, ⟨?_, ?_⟩, by omega⟩ <;> omega
    · rintro (⟨n, ⟨hn1, hn2⟩, rfl⟩ | ⟨n, ⟨hn1, hn2⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
  unfold OMA.S_mo_242767.partialSum trigPoly
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]

noncomputable def blockWeight (a : ℤ → ℂ) (m j q r : ℕ) : ℝ :=
  let S := symSet (dyadicNatBlock m j q)
  let h : ℝ := (2 : ℝ)⁻¹ ^ m
  let u : ℝ := (r : ℝ) * h
  (2 / h) * (∫ t in u..(u + h), ‖trigPoly a S t‖ ^ 2) +
    2 * h * (∫ t in u..(u + h),
      ‖trigPoly (fun k => (2 * Real.pi * Complex.I * k) * a k) S t‖ ^ 2)

noncomputable def intervalWeight (a : ℤ → ℂ) (m r : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) *
    ∑ j ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (2 ^ (m - j)), blockWeight a m j q r

lemma blockWeight_nonneg (a : ℤ → ℂ) (m j q r : ℕ) : 0 ≤ blockWeight a m j q r := by
  unfold blockWeight
  dsimp only
  have hh : 0 < (2 : ℝ)⁻¹ ^ m := by positivity
  have h1 : 0 ≤ ∫ t in ((r : ℝ) * (2 : ℝ)⁻¹ ^ m)..(((r : ℝ) * (2 : ℝ)⁻¹ ^ m) + (2 : ℝ)⁻¹ ^ m),
      ‖trigPoly a (symSet (dyadicNatBlock m j q)) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
  have h2 : 0 ≤ ∫ t in ((r : ℝ) * (2 : ℝ)⁻¹ ^ m)..(((r : ℝ) * (2 : ℝ)⁻¹ ^ m) + (2 : ℝ)⁻¹ ^ m),
      ‖trigPoly (fun k => (2 * Real.pi * Complex.I * k) * a k)
        (symSet (dyadicNatBlock m j q)) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
  positivity

lemma intervalWeight_nonneg (a : ℤ → ℂ) (m r : ℕ) : 0 ≤ intervalWeight a m r := by
  unfold intervalWeight
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro q _
  exact blockWeight_nonneg a m j q r

lemma partialSum_sub_sq_le_intervalWeight (a : ℤ → ℂ) {m N r : ℕ}
    (hNlo : 2 ^ m ≤ N) (hNhi : N < 2 ^ (m + 1))
    {x : ℝ} (hx : x ∈ Set.Icc ((r : ℝ) * (2 : ℝ)⁻¹ ^ m) (((r : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m)) :
    ‖OMA.S_mo_242767.partialSum a N x - OMA.S_mo_242767.partialSum a (2 ^ m - 1) x‖ ^ 2 ≤
      intervalWeight a m r := by
  rw [partialSum_sub_eq_trigPoly a hNlo x]
  set L : ℕ := N + 1 - 2 ^ m
  have hL : L ≤ 2 ^ m := by
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  obtain ⟨S, hScard, hSbound, hSdisj, hSunion⟩ := binary_decomp_Ico m L hL
  have hIco_eq : Finset.Ico (2 ^ m) (N + 1) = S.biUnion (fun p => dyadicNatBlock m p.1 p.2) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_biUnion, dyadicNatBlock]
    constructor
    · intro hn
      have hmem : n - 2 ^ m ∈ Finset.Ico 0 L := by
        rw [Finset.mem_Ico]
        omega
      rw [← hSunion, Finset.mem_biUnion] at hmem
      rcases hmem with ⟨p, hp, hnp⟩
      simp only [dyadicNatBlock0, Finset.mem_Ico] at hnp
      exact ⟨p, hp, by omega, by omega⟩
    · rintro ⟨p, hp, hn1, hn2⟩
      have hmem : n - 2 ^ m ∈ S.biUnion (fun p => dyadicNatBlock0 p.1 p.2) := by
        refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
        simp only [dyadicNatBlock0, Finset.mem_Ico]
        omega
      rw [hSunion, Finset.mem_Ico] at hmem
      omega
  have hdisj_shift : (S : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => dyadicNatBlock m p.1 p.2) := by
    intro p hp q hq hpq
    have hd : Disjoint (dyadicNatBlock0 p.1 p.2) (dyadicNatBlock0 q.1 q.2) := hSdisj hp hq hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left] at hd ⊢
    intro n hn1 hn2
    simp only [dyadicNatBlock, Finset.mem_Ico] at hn1 hn2
    have h1 : n - 2 ^ m ∈ dyadicNatBlock0 p.1 p.2 := by
      simp only [dyadicNatBlock0, Finset.mem_Ico]; omega
    have h2 : n - 2 ^ m ∈ dyadicNatBlock0 q.1 q.2 := by
      simp only [dyadicNatBlock0, Finset.mem_Ico]; omega
    exact hd h1 h2
  have hdisj_sym : (S : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p => symSet (dyadicNatBlock m p.1 p.2)) := by
    intro p hp q hq hpq
    refine symSet_disjoint_of_disjoint ?_ ?_ (hdisj_shift hp hq hpq)
    · intro n hn
      simp only [dyadicNatBlock, Finset.mem_Ico] at hn
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    · intro n hn
      simp only [dyadicNatBlock, Finset.mem_Ico] at hn
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  have hpoly_sum :
      trigPoly a (symSet (Finset.Ico (2 ^ m) (N + 1))) x =
        ∑ p ∈ S, trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x := by
    rw [hIco_eq, symSet_biUnion]
    unfold trigPoly
    exact Finset.sum_biUnion hdisj_sym
  rw [hpoly_sum]
  have hcs : ‖∑ p ∈ S, trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2 ≤
      (S.card : ℝ) * ∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2 := by
    have h1 : ‖∑ p ∈ S, trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ≤
        ∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ := norm_sum_le _ _
    have h2 : (∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖) ^ 2 ≤
        (S.card : ℝ) * ∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := S)
        (f := fun p => ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖)
    calc
      ‖∑ p ∈ S, trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2
        ≤ (∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (S.card : ℝ) * ∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2 := h2
  have hterm_le : ∀ p ∈ S,
      ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2 ≤ blockWeight a m p.1 p.2 r := by
    intro p _
    have hh : 0 < (2 : ℝ)⁻¹ ^ m := by positivity
    have hx' : x ∈ Set.Icc ((r : ℝ) * (2 : ℝ)⁻¹ ^ m)
        (((r : ℝ) * (2 : ℝ)⁻¹ ^ m) + (2 : ℝ)⁻¹ ^ m) := by
      simpa [add_mul, one_mul] using hx
    exact norm_sq_le_sobolev hh
      (hasDerivAt_trigPoly a (symSet (dyadicNatBlock m p.1 p.2)))
      (continuous_trigPoly (fun k => (2 * Real.pi * Complex.I * k) * a k)
        (symSet (dyadicNatBlock m p.1 p.2)))
      x hx'
  let fullIdx : Finset (ℕ × ℕ) :=
    (Finset.range (m + 1)).biUnion fun j =>
      (Finset.range (2 ^ (m - j))).image fun q => (j, q)
  have hSsub : S ⊆ fullIdx := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hSbound p hp
    simp only [fullIdx, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨p.1, by omega, p.2, hp2, rfl⟩
  have hsum_full :
      (∑ p ∈ fullIdx, blockWeight a m p.1 p.2 r) =
        ∑ j ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (2 ^ (m - j)), blockWeight a m j q r := by
    have hd : ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun j => (Finset.range (2 ^ (m - j))).image fun q => (j, q)) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨q₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [Finset.sum_biUnion hd]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image]
    intro q₁ _ q₂ _ h
    exact (Prod.mk.inj h).2
  have hsum_le :
      (∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2) ≤
        ∑ j ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (2 ^ (m - j)), blockWeight a m j q r := by
    calc
      (∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2)
        ≤ ∑ p ∈ S, blockWeight a m p.1 p.2 r := Finset.sum_le_sum hterm_le
      _ ≤ ∑ p ∈ fullIdx, blockWeight a m p.1 p.2 r :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun p _ _ => blockWeight_nonneg a m p.1 p.2 r
      _ = ∑ j ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (2 ^ (m - j)), blockWeight a m j q r :=
          hsum_full
  have hcard_cast : (S.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hScard
  have hsum_nn : 0 ≤ ∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  unfold intervalWeight
  calc
    ‖∑ p ∈ S, trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2
      ≤ (S.card : ℝ) * ∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2 := hcs
    _ ≤ ((m + 1 : ℕ) : ℝ) * ∑ p ∈ S, ‖trigPoly a (symSet (dyadicNatBlock m p.1 p.2)) x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_cast hsum_nn
    _ ≤ ((m + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (2 ^ (m - j)), blockWeight a m j q r :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)

lemma sum_blockWeight_over_r (a : ℤ → ℂ) {m j q : ℕ} (hj : j ≤ m) (hq : q < 2 ^ (m - j)) :
    (∑ r ∈ Finset.range (2 ^ m), blockWeight a m j q r) ≤
      (2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m *
        ∑ n ∈ dyadicNatBlock m j q, (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2) := by
  set S := symSet (dyadicNatBlock m j q)
  set h : ℝ := (2 : ℝ)⁻¹ ^ m
  have hsum_eq :
      (∑ r ∈ Finset.range (2 ^ m), blockWeight a m j q r) =
      (2 / h) * (∫ t in (0 : ℝ)..1, ‖trigPoly a S t‖ ^ 2) +
        2 * h * (∫ t in (0 : ℝ)..1,
          ‖trigPoly (fun k => (2 * Real.pi * Complex.I * k) * a k) S t‖ ^ 2) := by
    dsimp only [blockWeight]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have heq1 : ∀ r : ℕ, ((r : ℝ) * (2 : ℝ)⁻¹ ^ m + (2 : ℝ)⁻¹ ^ m) =
        ((r : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m := fun r => by ring
    simp_rw [heq1]
    rw [sum_dyadic_intervalIntegral (fun t => ‖trigPoly a S t‖ ^ 2)
          (by exact (continuous_norm.comp (continuous_trigPoly a S)).pow 2) m,
        sum_dyadic_intervalIntegral
          (fun t => ‖trigPoly (fun k => (2 * Real.pi * Complex.I * k) * a k) S t‖ ^ 2)
          (by exact (continuous_norm.comp
            (continuous_trigPoly (fun k => (2 * Real.pi * Complex.I * k) * a k) S)).pow 2) m]
  rw [hsum_eq, parseval_trigPoly, parseval_trigPoly_deriv]
  have hB_pos : ∀ n ∈ dyadicNatBlock m j q, 1 ≤ n := by
    intro n hn
    simp only [dyadicNatBlock, Finset.mem_Ico] at hn
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hB_upper : ∀ k ∈ S, ((k : ℝ) ^ 2) ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 := by
    intro k hk
    have hq_bound : (q + 1) * 2 ^ j ≤ 2 ^ m := by
      have h1 : q + 1 ≤ 2 ^ (m - j) := hq
      calc
        (q + 1) * 2 ^ j ≤ 2 ^ (m - j) * 2 ^ j := Nat.mul_le_mul_right _ h1
        _ = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hj]
    have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    simp only [S, symSet, Finset.mem_union, Finset.mem_image, dyadicNatBlock, Finset.mem_Ico] at hk
    rcases hk with ⟨n, ⟨hn1, hn2⟩, rfl⟩ | ⟨n, ⟨hn1, hn2⟩, rfl⟩
    · have hle : (n : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast (show n ≤ 2 ^ (m + 1) by omega)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · have hle : (n : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast (show n ≤ 2 ^ (m + 1) by omega)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hderiv_le :
      (∑ k ∈ S, (2 * Real.pi * (k : ℝ)) ^ 2 * ‖a k‖ ^ 2) ≤
        (16 * Real.pi ^ 2 * ((2 : ℝ) ^ m) ^ 2) * ∑ k ∈ S, ‖a k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 := hB_upper k hk
    have h4 : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 * ((2 : ℝ) ^ m) ^ 2 := by ring
    rw [h4] at hk2
    have hmul : (2 * Real.pi * (k : ℝ)) ^ 2 ≤ 16 * Real.pi ^ 2 * ((2 : ℝ) ^ m) ^ 2 := by
      have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  have h2div : 2 / h = 2 * (2 : ℝ) ^ m := by
    simp only [h, inv_pow, div_inv_eq_mul]
  have hmulh : 2 * h * (16 * Real.pi ^ 2 * ((2 : ℝ) ^ m) ^ 2) = 32 * Real.pi ^ 2 * (2 : ℝ) ^ m := by
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    simp only [h, inv_pow]
    field_simp
    ring
  have hsum_sym : (∑ k ∈ S, ‖a k‖ ^ 2) =
      ∑ n ∈ dyadicNatBlock m j q, (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2) :=
    sum_symSet hB_pos (fun k => ‖a k‖ ^ 2)
  have hhh : 0 ≤ 2 * h := by positivity
  calc
    (2 / h) * (∑ k ∈ S, ‖a k‖ ^ 2) + 2 * h * (∑ k ∈ S, (2 * Real.pi * (k : ℝ)) ^ 2 * ‖a k‖ ^ 2)
      ≤ (2 / h) * (∑ k ∈ S, ‖a k‖ ^ 2) +
          2 * h * ((16 * Real.pi ^ 2 * ((2 : ℝ) ^ m) ^ 2) * ∑ k ∈ S, ‖a k‖ ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hderiv_le hhh]
    _ = (2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m * ∑ k ∈ S, ‖a k‖ ^ 2 := by
        rw [h2div, ← mul_assoc, hmulh]
        ring
    _ = (2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m *
          ∑ n ∈ dyadicNatBlock m j q, (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2) := by
        rw [hsum_sym]

lemma sum_dyadicNatBlock_partition (f : ℕ → ℝ) {m j : ℕ} (hj : j ≤ m) :
    (∑ q ∈ Finset.range (2 ^ (m - j)), ∑ n ∈ dyadicNatBlock m j q, f n) =
      ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n := by
  have hd : ((Finset.range (2 ^ (m - j)) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun q => dyadicNatBlock m j q) := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [dyadicNatBlock, Finset.mem_Ico] at hn1 hn2
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q₁ + 1) * 2 ^ j ≤ q₂ * 2 ^ j := Nat.mul_le_mul_right _ hlt
      omega
    · have : (q₂ + 1) * 2 ^ j ≤ q₁ * 2 ^ j := Nat.mul_le_mul_right _ hgt
      omega
  rw [← Finset.sum_biUnion hd]
  congr 1
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_range, dyadicNatBlock, Finset.mem_Ico]
  have hmul : 2 ^ (m - j) * 2 ^ j = 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  constructor
  · rintro ⟨q, hq, hn1, hn2⟩
    have hq1 : (q + 1) * 2 ^ j ≤ 2 ^ m := by
      calc
        (q + 1) * 2 ^ j ≤ 2 ^ (m - j) * 2 ^ j := Nat.mul_le_mul_right _ hq
        _ = 2 ^ m := hmul
    omega
  · intro ⟨hn1, hn2⟩
    refine ⟨(n - 2 ^ m) / 2 ^ j, ?_, ?_, ?_⟩
    · have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      rw [Nat.div_lt_iff_lt_mul hpos, hmul]
      omega
    · have := Nat.div_mul_le_self (n - 2 ^ m) (2 ^ j)
      omega
    · have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      have := Nat.lt_div_mul_add (a := n - 2 ^ m) hpos
      have hmul' : ((n - 2 ^ m) / 2 ^ j + 1) * 2 ^ j = (n - 2 ^ m) / 2 ^ j * 2 ^ j + 2 ^ j := by
        ring
      omega

lemma sum_intervalWeight_le (s : ℝ) (hs : 0 < s) (a : ℤ → ℂ)
    (hsum : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2)) (m : ℕ) :
    (∑ r ∈ Finset.range (2 ^ m), intervalWeight a m r) ≤
      (2 + 32 * Real.pi ^ 2) * (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2) *
        ((m + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ (1 - 2 * s)) ^ m := by
  have hswap :
      (∑ r ∈ Finset.range (2 ^ m), intervalWeight a m r) =
      ((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (m + 1),
        ∑ q ∈ Finset.range (2 ^ (m - j)), ∑ r ∈ Finset.range (2 ^ m), blockWeight a m j q r := by
    have h1 : (∑ r ∈ Finset.range (2 ^ m), intervalWeight a m r) =
        ((m + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (2 ^ m),
          ∑ j ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (2 ^ (m - j)), blockWeight a m j q r := by
      simp only [intervalWeight, ← Finset.mul_sum]
    rw [h1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ j ∈ Finset.range (m + 1),
      (∑ q ∈ Finset.range (2 ^ (m - j)), ∑ r ∈ Finset.range (2 ^ m), blockWeight a m j q r) ≤
      (2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m *
        ∑ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      (∑ q ∈ Finset.range (2 ^ (m - j)), ∑ r ∈ Finset.range (2 ^ m), blockWeight a m j q r)
        ≤ ∑ q ∈ Finset.range (2 ^ (m - j)),
            (2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m *
              ∑ n ∈ dyadicNatBlock m j q, (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2) :=
          Finset.sum_le_sum fun q hq => sum_blockWeight_over_r a hjm (Finset.mem_range.mp hq)
      _ = (2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m *
            ∑ q ∈ Finset.range (2 ^ (m - j)),
              ∑ n ∈ dyadicNatBlock m j q, (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ = (2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m *
            ∑ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2) := by
          rw [sum_dyadicNatBlock_partition _ hjm]
  have hsum_j :
      (∑ j ∈ Finset.range (m + 1),
        ∑ q ∈ Finset.range (2 ^ (m - j)), ∑ r ∈ Finset.range (2 ^ m), blockWeight a m j q r) ≤
      ((m + 1 : ℕ) : ℝ) * ((2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m *
        ∑ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2)) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (m + 1),
            (2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m *
              ∑ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2) :=
          Finset.sum_le_sum hinner
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hshell :
      (∑ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2)) ≤
      ((2 : ℝ) ^ (-2 * s)) ^ m * (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2) := by
    have hpos_ico : ∀ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), 1 ≤ n := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    rw [← sum_symSet hpos_ico (fun k => ‖a k‖ ^ 2)]
    set S₀ := symSet (Finset.Ico (2 ^ m) (2 ^ (m + 1)))
    have hweight : ∀ k ∈ S₀,
        ((2 : ℝ) ^ (2 * s)) ^ m * ‖a k‖ ^ 2 ≤ (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2 := by
      intro k hk
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hk_sq : ((2 : ℝ) ^ m) ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by
        simp only [S₀, symSet, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hk
        rcases hk with ⟨n, ⟨hn1, _⟩, rfl⟩ | ⟨n, ⟨hn1, _⟩, rfl⟩
        · have hle : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast hn1
          push_cast
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]
        · have hle : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast hn1
          push_cast
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]
      have hpow_eq : ((2 : ℝ) ^ (2 * s)) ^ m = (((2 : ℝ) ^ m) ^ 2) ^ s := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * s)) m,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (2 : ℝ) m,
          ← Real.rpow_natCast ((2 : ℝ) ^ (m : ℝ)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
      rw [hpow_eq]
      exact Real.rpow_le_rpow (by positivity) hk_sq hs.le
    have hle1 : ((2 : ℝ) ^ (2 * s)) ^ m * ∑ k ∈ S₀, ‖a k‖ ^ 2 ≤
        ∑ k ∈ S₀, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hweight
    have hle2 : (∑ k ∈ S₀, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2) ≤
        ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2 :=
      hsum.sum_le_tsum S₀ fun k _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    have hinv : ((2 : ℝ) ^ (-2 * s)) ^ m * ((2 : ℝ) ^ (2 * s)) ^ m = 1 := by
      rw [← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    have hpos_pow : 0 ≤ ((2 : ℝ) ^ (-2 * s)) ^ m := by positivity
    calc
      (∑ k ∈ S₀, ‖a k‖ ^ 2)
        = ((2 : ℝ) ^ (-2 * s)) ^ m * (((2 : ℝ) ^ (2 * s)) ^ m * ∑ k ∈ S₀, ‖a k‖ ^ 2) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ ((2 : ℝ) ^ (-2 * s)) ^ m * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hle1.trans hle2) hpos_pow
  have h2pow : (2 : ℝ) ^ m * ((2 : ℝ) ^ (-2 * s)) ^ m = ((2 : ℝ) ^ (1 - 2 * s)) ^ m := by
    rw [← mul_pow]
    congr 1
    rw [show (1 - 2 * s : ℝ) = 1 + (-2 * s) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one]
  have hC_nn : 0 ≤ (2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m := by positivity
  calc
    ((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (m + 1),
        ∑ q ∈ Finset.range (2 ^ (m - j)), ∑ r ∈ Finset.range (2 ^ m), blockWeight a m j q r
      ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ((2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m *
          ∑ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (‖a (n : ℤ)‖ ^ 2 + ‖a (-(n : ℤ))‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum_j (Nat.cast_nonneg _)
    _ ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ((2 + 32 * Real.pi ^ 2) * (2 : ℝ) ^ m *
          (((2 : ℝ) ^ (-2 * s)) ^ m * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hshell hC_nn
    _ = (2 + 32 * Real.pi ^ 2) * (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2) *
          ((m + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ m * ((2 : ℝ) ^ (-2 * s)) ^ m) := by ring
    _ = (2 + 32 * Real.pi ^ 2) * (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2) *
          ((m + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ (1 - 2 * s)) ^ m := by rw [h2pow]

noncomputable def badIndices (a : ℤ → ℂ) (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter fun r =>
    (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ < intervalWeight a m r

def dyadicInterval (m r : ℕ) : Set ℝ :=
  Set.Icc ((r : ℝ) * (2 : ℝ)⁻¹ ^ m) (((r : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m)

lemma badIndices_card_le (s : ℝ) (hs : 0 < s) (a : ℤ → ℂ)
    (hsum : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2)) (m : ℕ) :
    ((badIndices a m).card : ℝ) ≤
      (2 + 32 * Real.pi ^ 2) * (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2) *
        ((m + 1 : ℕ) : ℝ) ^ 6 * ((2 : ℝ) ^ (1 - 2 * s)) ^ m := by
  have h1 : ((badIndices a m).card : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ ≤
      ∑ r ∈ badIndices a m, intervalWeight a m r := by
    have := Finset.card_nsmul_le_sum (badIndices a m) (fun r => intervalWeight a m r)
      ((((m + 1 : ℕ) : ℝ) ^ 4)⁻¹) fun r hr => (Finset.mem_filter.mp hr).2.le
    simpa [nsmul_eq_mul] using this
  have h2 : (∑ r ∈ badIndices a m, intervalWeight a m r) ≤
      ∑ r ∈ Finset.range (2 ^ m), intervalWeight a m r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ =>
      intervalWeight_nonneg a m r
  have h3 := sum_intervalWeight_le s hs a hsum m
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 4 := by positivity
  have hle : ((badIndices a m).card : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ ≤
      (2 + 32 * Real.pi ^ 2) * (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2) *
        ((m + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ (1 - 2 * s)) ^ m :=
    (h1.trans h2).trans h3
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  have hcancel : ((badIndices a m).card : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ * ((m + 1 : ℕ) : ℝ) ^ 4 =
      ((badIndices a m).card : ℝ) := by
    field_simp
  rw [hcancel] at hmul
  calc
    ((badIndices a m).card : ℝ)
      ≤ (2 + 32 * Real.pi ^ 2) * (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2) *
          ((m + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ (1 - 2 * s)) ^ m * ((m + 1 : ℕ) : ℝ) ^ 4 := hmul
    _ = (2 + 32 * Real.pi ^ 2) * (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2) *
          ((m + 1 : ℕ) : ℝ) ^ 6 * ((2 : ℝ) ^ (1 - 2 * s)) ^ m := by ring

lemma mem_dyadicInterval_exists (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r ∈ Finset.range (2 ^ m), x ∈ dyadicInterval m r := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  by_cases hx1 : x = 1
  · subst hx1
    refine ⟨2 ^ m - 1, Finset.mem_range.mpr (Nat.sub_lt (Nat.two_pow_pos m) one_pos), ?_⟩
    simp only [dyadicInterval, Set.mem_Icc]
    have h1le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hcast : (((2 ^ m - 1 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ m := by
      rw [Nat.cast_sub h1le]
      simp
    constructor
    · rw [inv_pow]
      have : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sub_le (2 ^ m) 1
      calc
        ((2 ^ m - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 := mul_inv_cancel₀ hpow_pos.ne'
    · rw [hcast, inv_pow, mul_inv_cancel₀ hpow_pos.ne']
  · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
    set r : ℕ := Nat.floor (x * (2 : ℝ) ^ m)
    have hr_lt : r < 2 ^ m := by
      rw [Nat.floor_lt (mul_nonneg hx.1 hpow_pos.le)]
      have : x * (2 : ℝ) ^ m < 1 * (2 : ℝ) ^ m := mul_lt_mul_of_pos_right hxlt hpow_pos
      simpa using this
    refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    simp only [dyadicInterval, Set.mem_Icc, inv_pow]
    have hlo : (r : ℝ) ≤ x * (2 : ℝ) ^ m := Nat.floor_le (mul_nonneg hx.1 hpow_pos.le)
    have hhi : x * (2 : ℝ) ^ m < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    constructor
    · calc
        (r : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ (x * (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right hlo (by positivity)
        _ = x := mul_inv_cancel_right₀ hpow_pos.ne' x
    · calc
        x = (x * (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹ := (mul_inv_cancel_right₀ hpow_pos.ne' x).symm
        _ ≤ ((r : ℝ) + 1) * ((2 : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right hhi.le (by positivity)

lemma divergenceSet_subset_tail_union (a : ℤ → ℂ) (M : ℕ) :
    OMA.S_mo_242767.divergenceSet a ⊆
      ⋃ (m : {m : ℕ // M ≤ m}) (r : {r : ℕ // r ∈ badIndices a m.1}),
        dyadicInterval m.1 r.1 := by
  intro x hx
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  have hgood : ∀ m : ℕ, M ≤ m → ∀ N : ℕ, 2 ^ m ≤ N → N < 2 ^ (m + 1) →
      ‖OMA.S_mo_242767.partialSum a N x - OMA.S_mo_242767.partialSum a (2 ^ m - 1) x‖ ≤
        (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro m hm N hNlo hNhi
    obtain ⟨r, hr_mem, hxr⟩ := mem_dyadicInterval_exists m hx.1
    have hr_not_bad : r ∉ badIndices a m := by
      intro hbad
      exact hnot ⟨m, hm⟩ ⟨r, hbad⟩ hxr
    have hw : intervalWeight a m r ≤ (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
      by_contra hgt
      push Not at hgt
      exact hr_not_bad (Finset.mem_filter.mpr ⟨hr_mem, hgt⟩)
    have hsq := (partialSum_sub_sq_le_intervalWeight a hNlo hNhi hxr).trans hw
    have hrhs : (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ = ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 := by
      ring
    rw [hrhs] at hsq
    nlinarith [norm_nonneg (OMA.S_mo_242767.partialSum a N x -
      OMA.S_mo_242767.partialSum a (2 ^ m - 1) x),
      show (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ by positivity]
  have hdyad_dist : ∀ m : ℕ, M ≤ m →
      dist (OMA.S_mo_242767.partialSum a (2 ^ m - 1) x)
        (OMA.S_mo_242767.partialSum a (2 ^ (m + 1) - 1) x) ≤ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro m hm
    rw [dist_comm, dist_eq_norm]
    have h1 : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have h2 : 2 ^ (m + 1) - 1 < 2 ^ (m + 1) := Nat.sub_lt (Nat.two_pow_pos _) one_pos
    exact hgood m hm (2 ^ (m + 1) - 1) h1 h2
  have hsum_inv : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr h0
  have hcauchy_shift : CauchySeq (fun k : ℕ => OMA.S_mo_242767.partialSum a (2 ^ (M + k) - 1) x) := by
    apply cauchySeq_of_summable_dist
    have hsum_shift : Summable (fun k : ℕ => (((M + k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have := (summable_nat_add_iff M).mpr hsum_inv
      simpa [add_comm, add_left_comm, add_assoc] using this
    refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) (fun k => ?_) hsum_shift
    simpa [Nat.add_assoc] using hdyad_dist (M + k) (Nat.le_add_right M k)
  obtain ⟨z, hz_shift⟩ := cauchySeq_tendsto_of_complete hcauchy_shift
  have hz : Tendsto (fun m : ℕ => OMA.S_mo_242767.partialSum a (2 ^ m - 1) x) atTop (𝓝 z) := by
    rw [← tendsto_add_atTop_iff_nat M]
    simpa [add_comm] using hz_shift
  apply hx.2
  refine ⟨z, ?_⟩
  rw [Metric.tendsto_atTop] at hz ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hz (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (Real.sqrt (2 / ε))
  refine ⟨2 ^ (max M (max M₁ M₂)), fun N hN => ?_⟩
  set m : ℕ := Nat.log 2 N
  have hm_ge : max M (max M₁ M₂) ≤ m :=
    (Nat.le_log_iff_pow_le (by norm_num) (lt_of_lt_of_le (Nat.two_pow_pos _) hN).ne').mpr hN
  have hmM : M ≤ m := (le_max_left _ _).trans hm_ge
  have hmM₁ : M₁ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge
  have hmM₂ : M₂ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm_ge
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos _) hN
  have hNlo : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have hNhi : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hpart1 : dist (OMA.S_mo_242767.partialSum a N x)
      (OMA.S_mo_242767.partialSum a (2 ^ m - 1) x) ≤ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [dist_eq_norm]
    exact hgood m hmM N hNlo hNhi
  have hpart1_lt : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ < ε / 2 := by
    have hgt : Real.sqrt (2 / ε) < ((m + 1 : ℕ) : ℝ) := by
      have hm_cast : (M₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM₂
      push_cast
      linarith
    have hsq : 2 / ε < ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (2 / ε) := Real.sqrt_nonneg _
      have hsq1 : (Real.sqrt (2 / ε)) ^ 2 < ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (by positivity)] at hsq1
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hsq (show (0 : ℝ) < ε / 2 by linarith)
    have h1 : 2 / ε * (ε / 2) = 1 := by field_simp
    linarith
  have hpart2 : dist (OMA.S_mo_242767.partialSum a (2 ^ m - 1) x) z < ε / 2 := hM₁ m hmM₁
  calc
    dist (OMA.S_mo_242767.partialSum a N x) z
      ≤ dist (OMA.S_mo_242767.partialSum a N x) (OMA.S_mo_242767.partialSum a (2 ^ m - 1) x) +
        dist (OMA.S_mo_242767.partialSum a (2 ^ m - 1) x) z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

lemma ediam_dyadicInterval (m r : ℕ) :
    Metric.ediam (dyadicInterval m r) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := by
  unfold dyadicInterval
  rw [Real.ediam_Icc]
  congr 1
  ring

lemma summable_poly_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 6 * r ^ m) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 6 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 6 (by rw [Real.norm_of_nonneg hr0]; exact hr1)
  have hshift := (summable_nat_add_iff 1).mpr h1
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    simp only [Finset.mem_singleton] at hm
    simp [hm]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    have heq : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 6 * r ^ m) =
        (fun m : ℕ => r⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 6 * r ^ (m + 1))) := by
      funext m
      rw [pow_succ]
      field_simp
      ring
    rw [heq]
    exact hshift.mul_left r⁻¹

lemma hausdorffMeasure_divergenceSet_ne_top (s : ℝ) (hs0 : 0 < s) (a : ℤ → ℂ)
    (hsum : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2))
    (d' : ℝ≥0) (hd' : 1 - 2 * s < (d' : ℝ)) :
    μH[(d' : ℝ)] (OMA.S_mo_242767.divergenceSet a) ≠ ⊤ := by
  set δ : ℝ := (d' : ℝ) - (1 - 2 * s)
  have hδ : 0 < δ := by linarith
  set C₀ : ℝ := (2 + 32 * Real.pi ^ 2) * (∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2)
  have hC₀ : 0 ≤ C₀ := by
    apply mul_nonneg (by positivity)
    exact tsum_nonneg fun k => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  set ρ : ℝ := (2 : ℝ) ^ (-δ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum_real : Summable (fun m : ℕ => C₀ * (((m + 1 : ℕ) : ℝ) ^ 6 * ρ ^ m)) :=
    (summable_poly_mul_geom hρ0.le hρ1).mul_left C₀
  set B : ℝ≥0∞ := ENNReal.ofReal (∑' m : ℕ, C₀ * (((m + 1 : ℕ) : ℝ) ^ 6 * ρ ^ m))
  have hB_lt : B < ⊤ := ENNReal.ofReal_lt_top
  let ι : ℕ → Type := fun M => Σ m : {m : ℕ // M ≤ m}, {r : ℕ // r ∈ badIndices a m.1}
  let t : ∀ M : ℕ, ι M → Set ℝ := fun _ i => dyadicInterval i.1.1 i.2.1
  let rad : ℕ → ℝ≥0∞ := fun M => ENNReal.ofReal ((2 : ℝ)⁻¹ ^ M)
  have hrad : Tendsto rad atTop (𝓝 0) := by
    have h0 : Tendsto (fun M : ℕ => (2 : ℝ)⁻¹ ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [rad] using ENNReal.tendsto_ofReal h0
  have hdiam : ∀ M : ℕ, ∀ i : ι M, Metric.ediam (t M i) ≤ rad M := by
    intro M i
    simp only [t, rad, ediam_dyadicInterval]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) i.1.2
  have hcov : ∀ M : ℕ, OMA.S_mo_242767.divergenceSet a ⊆ ⋃ i : ι M, t M i := by
    intro M x hx
    have hmem := divergenceSet_subset_tail_union a M hx
    simp only [Set.mem_iUnion] at hmem ⊢
    rcases hmem with ⟨m, r, hxr⟩
    exact ⟨⟨m, r⟩, hxr⟩
  have hmeas_le : μH[(d' : ℝ)] (OMA.S_mo_242767.divergenceSet a) ≤
      liminf (fun M : ℕ => ∑' i : ι M, Metric.ediam (t M i) ^ (d' : ℝ)) atTop :=
    Measure.hausdorffMeasure_le_liminf_tsum (d' : ℝ) (OMA.S_mo_242767.divergenceSet a)
      rad hrad t (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  have htsum_bound : ∀ M : ℕ, (∑' i : ι M, Metric.ediam (t M i) ^ (d' : ℝ)) ≤ B := by
    intro M
    have hterm_m : ∀ m : ℕ,
        (∑' r : {r : ℕ // r ∈ badIndices a m},
          Metric.ediam (dyadicInterval m r.1) ^ (d' : ℝ)) ≤
        ENNReal.ofReal (C₀ * (((m + 1 : ℕ) : ℝ) ^ 6 * ρ ^ m)) := by
      intro m
      simp_rw [ediam_dyadicInterval]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [ENNReal.ofReal_rpow_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ ^ m by positivity),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hcard := badIndices_card_le s hs0 a hsum m
      have hpow_d : ((2 : ℝ)⁻¹ ^ m) ^ (d' : ℝ) = ((2 : ℝ) ^ (-(d' : ℝ))) ^ m := by
        rw [inv_pow, Real.inv_rpow (by positivity),
          ← Real.rpow_natCast (2 : ℝ) m,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(d' : ℝ))) m,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      have hpow_comb : ((2 : ℝ) ^ (1 - 2 * s)) ^ m * ((2 : ℝ) ^ (-(d' : ℝ))) ^ m = ρ ^ m := by
        rw [← mul_pow]
        congr 1
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        dsimp only [δ]
        ring
      calc
        ((badIndices a m).card : ℝ) * ((2 : ℝ)⁻¹ ^ m) ^ (d' : ℝ)
          ≤ (C₀ * ((m + 1 : ℕ) : ℝ) ^ 6 * ((2 : ℝ) ^ (1 - 2 * s)) ^ m) *
              ((2 : ℝ)⁻¹ ^ m) ^ (d' : ℝ) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = C₀ * (((m + 1 : ℕ) : ℝ) ^ 6 *
              (((2 : ℝ) ^ (1 - 2 * s)) ^ m * ((2 : ℝ) ^ (-(d' : ℝ))) ^ m)) := by
            rw [hpow_d]; ring
        _ = C₀ * (((m + 1 : ℕ) : ℝ) ^ 6 * ρ ^ m) := by rw [hpow_comb]
    calc
      (∑' i : ι M, Metric.ediam (t M i) ^ (d' : ℝ))
        = ∑' m : {m : ℕ // M ≤ m}, ∑' r : {r : ℕ // r ∈ badIndices a m.1},
            Metric.ediam (dyadicInterval m.1 r.1) ^ (d' : ℝ) :=
          ENNReal.tsum_sigma (f := fun (m : {m : ℕ // M ≤ m}) (r : {r : ℕ // r ∈ badIndices a m.1}) =>
            Metric.ediam (dyadicInterval m.1 r.1) ^ (d' : ℝ))
      _ ≤ ∑' m : {m : ℕ // M ≤ m}, ENNReal.ofReal (C₀ * (((m.1 + 1 : ℕ) : ℝ) ^ 6 * ρ ^ m.1)) :=
          ENNReal.tsum_le_tsum fun m => hterm_m m.1
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (C₀ * (((m + 1 : ℕ) : ℝ) ^ 6 * ρ ^ m)) := by
          exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
      _ = B := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun m => mul_nonneg hC₀ (by positivity)) hsum_real]
  have hlim_le : liminf (fun M : ℕ => ∑' i : ι M, Metric.ediam (t M i) ^ (d' : ℝ)) atTop ≤ B :=
    liminf_le_of_frequently_le' (Eventually.of_forall htsum_bound).frequently
  exact ne_of_lt ((hmeas_le.trans hlim_le).trans_lt hB_lt)

end OMA.P_mo_242767

theorem OMA.solution : type_of% @OMA.S_mo_242767.main := by
  intro s a hs0 _ hsum
  apply dimH_le
  intro d' hd'
  by_contra hlt
  have hreal : 1 - 2 * s < (d' : ℝ) := by
    by_contra hle
    push Not at hle
    apply hlt
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  exact OMA.P_mo_242767.hausdorffMeasure_divergenceSet_ne_top s hs0 a hsum d' hreal hd'
