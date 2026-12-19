import OMAStatements.S_oeis_a046963
import Mathlib

namespace OMA.OEIS_A046963

open OMA.S_oeis_a046963

/-!
## 1. Termwise differentiation of `besselJ0`, the harmonic series `besselS`, and `besselY0`
-/

private noncomputable def g0 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

private noncomputable def g1 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 1) /
    (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))

private noncomputable def g2 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * (2 * (k : ℝ) + 1) * x ^ (2 * k) /
    (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))

private noncomputable def g0' (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 => g1 m x

private noncomputable def besselJ0' (x : ℝ) : ℝ := ∑' k : ℕ, g1 k x

private noncomputable def besselJ0'' (x : ℝ) : ℝ := ∑' k : ℕ, g2 k x

private lemma besselJ0_eq_tsum (x : ℝ) : besselJ0 x = ∑' k : ℕ, g0 k x := rfl

private lemma g0_eq (k : ℕ) (x : ℝ) :
    g0 k x = (-1 : ℝ) ^ k * x ^ (2 * k) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) := by
  unfold g0
  have h4 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
    rw [pow_mul]
    norm_num
  rw [div_pow, h4]
  ring

private lemma hasDerivAt_g0 (k : ℕ) (x : ℝ) : HasDerivAt (g0 k) (g0' k x) x := by
  cases k with
  | zero =>
    have hconst : g0 0 = fun _ => (1 : ℝ) := by
      ext y
      simp [g0]
    rw [hconst]
    simpa [g0'] using hasDerivAt_const x (1 : ℝ)
  | succ m =>
    have hfun : g0 (m + 1) = fun y =>
        ((-1 : ℝ) ^ (m + 1) / ((4 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) ^ 2)) *
          y ^ (2 * (m + 1)) := by
      ext y
      rw [g0_eq]
      ring
    rw [hfun]
    have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * (m + 1)))
        (((2 * (m + 1) : ℕ) : ℝ) * x ^ (2 * (m + 1) - 1)) x := hasDerivAt_pow (2 * (m + 1)) x
    have hmul := hpow.const_mul
      ((-1 : ℝ) ^ (m + 1) / ((4 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) ^ 2))
    refine hmul.congr_deriv ?_
    simp only [g0', g1]
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hm1 : (Nat.factorial (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hexp, pow_succ]
    push_cast
    rw [hfac] at hm1 ⊢
    field_simp
    ring

private lemma hasDerivAt_g1 (k : ℕ) (x : ℝ) : HasDerivAt (g1 k) (g2 k x) x := by
  have hfun : g1 k = fun y =>
      ((-1 : ℝ) ^ (k + 1) /
        (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))) *
        y ^ (2 * k + 1) := by
    ext y
    unfold g1
    ring
  rw [hfun]
  have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * k + 1))
      (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k + 1 - 1)) x := hasDerivAt_pow (2 * k + 1) x
  have hmul := hpow.const_mul
    ((-1 : ℝ) ^ (k + 1) /
      (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)))
  refine hmul.congr_deriv ?_
  unfold g2
  have hexp : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hexp]
  push_cast
  ring

private lemma norm_g0_le (k : ℕ) (x : ℝ) :
    ‖g0 k x‖ ≤ (x ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  rw [g0_eq, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < (4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2 := by positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k) = (x ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow]
  have hfac1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden_ge : (Nat.factorial k : ℝ) ≤ (4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2 := by
    have h1 : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) hfacpos hden_ge

private lemma norm_g1_le (k : ℕ) (x : ℝ) :
    ‖g1 k x‖ ≤ |x| * ((x ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
  unfold g1
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < 2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k + 1) = |x| * (x ^ 2) ^ k := by
    rw [pow_succ, pow_mul, sq_abs, mul_comm]
  rw [hpow, mul_div_assoc]
  have hfac1ge : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + 1)
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden_ge : (Nat.factorial k : ℝ) ≤
      2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    have h1 : (Nat.factorial k : ℝ) ≤ 2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) := by nlinarith
    nlinarith
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) hfacpos hden_ge) (abs_nonneg x)

private lemma norm_g2_le (k : ℕ) (x : ℝ) :
    ‖g2 k x‖ ≤ (x ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  unfold g2
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow]
  have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
  rw [abs_of_nonneg h2k1]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < 2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k) = (x ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow]
  have hfac_eq : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [div_le_div_iff₀ hden hfacpos]
  have hnum : (2 * (k : ℝ) + 1) * (Nat.factorial k : ℝ) ≤
      2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    rw [hfac_eq]
    have h1 : 2 * (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
    have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have ha : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * (Nat.factorial k : ℝ) :=
      le_mul_of_one_le_right hk1 hfac_ge1
    have h2 : 2 * ((k : ℝ) + 1) ≤ 2 * (4 : ℝ) ^ k * (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) := by
      nlinarith
    nlinarith
  have hxk : 0 ≤ (x ^ 2) ^ k := by positivity
  nlinarith

private lemma summable_g0 (x : ℝ) : Summable (fun k => g0 k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (x ^ 2)) (fun k => norm_g0_le k x)

private lemma summable_g1 (x : ℝ) : Summable (fun k => g1 k x) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (x ^ 2)).mul_left |x|)
    (fun k => norm_g1_le k x)

private lemma summable_g2 (x : ℝ) : Summable (fun k => g2 k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (x ^ 2)) (fun k => norm_g2_le k x)

private lemma hasDerivAt_besselJ0 (x : ℝ) : HasDerivAt besselJ0 (besselJ0' x) x := by
  set R : ℝ := |x| + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |x| := abs_nonneg x
    linarith
  let t : Set ℝ := Set.Ioo (-R) R
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ t := by
    have h1 : -|x| ≤ x := neg_abs_le x
    have h2 : x ≤ |x| := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => R * ((R ^ 2) ^ m / (Nat.factorial m : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (R ^ 2)).mul_left R
  have hbound : ∀ k y, y ∈ t → ‖g0' k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    cases k with
    | zero =>
      simp [g0', u]
    | succ m =>
      simp only [g0', u]
      have h1 := norm_g1_le m y
      have hysq : y ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
      have hpow : (y ^ 2) ^ m ≤ (R ^ 2) ^ m := pow_le_pow_left₀ (sq_nonneg y) hysq m
      exact h1.trans (mul_le_mul hyR (div_le_div_of_nonneg_right hpow (by positivity))
        (by positivity) (le_of_lt hRpos))
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_g0 k y) hbound h0_mem (summable_g0 0) hx_mem
  have htsum : (∑' k : ℕ, g0' k x) = besselJ0' x := by
    have hsum' : Summable (fun k => g0' k x) :=
      Summable.of_norm_bounded hu (fun k => hbound k x hx_mem)
    rw [hsum'.tsum_eq_zero_add]
    simp [g0', besselJ0']
  rw [htsum] at hd
  exact hd

private lemma hasDerivAt_besselJ0' (x : ℝ) : HasDerivAt besselJ0' (besselJ0'' x) x := by
  set R : ℝ := |x| + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |x| := abs_nonneg x
    linarith
  let t : Set ℝ := Set.Ioo (-R) R
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ t := by
    have h1 : -|x| ≤ x := neg_abs_le x
    have h2 : x ≤ |x| := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun k => (R ^ 2) ^ k / (Nat.factorial k : ℝ)
  have hu : Summable u := Real.summable_pow_div_factorial (R ^ 2)
  have hbound : ∀ k y, y ∈ t → ‖g2 k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hysq : y ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
    have hpow : (y ^ 2) ^ k ≤ (R ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg y) hysq k
    exact (norm_g2_le k y).trans (div_le_div_of_nonneg_right hpow (by positivity))
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_g1 k y) hbound h0_mem (summable_g1 0) hx_mem

private lemma besselJ0_ode_term (k : ℕ) (x : ℝ) :
    x * g2 k x + g1 k x + x * g0 k x = 0 := by
  rw [g0_eq]
  unfold g1 g2
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [hfac] at hk1 ⊢
  rw [pow_succ (-1 : ℝ), pow_succ x]
  field_simp
  ring

private lemma besselJ0_ode (x : ℝ) :
    x * besselJ0'' x + besselJ0' x + x * besselJ0 x = 0 := by
  have hs0 := (summable_g0 x).mul_left x
  have hs1 := summable_g1 x
  have hs2 := (summable_g2 x).mul_left x
  rw [besselJ0_eq_tsum, besselJ0', besselJ0'', ← tsum_mul_left, ← tsum_mul_left,
    ← (hs2.tsum_add hs1), ← ((hs2.add hs1).tsum_add hs0)]
  simp [besselJ0_ode_term]

private noncomputable def h0 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (harmonic k : ℝ) * (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

private noncomputable def h1 (k : ℕ) (x : ℝ) : ℝ :=
  (harmonic (k + 1) : ℝ) * g1 k x

private noncomputable def h2 (k : ℕ) (x : ℝ) : ℝ :=
  (harmonic (k + 1) : ℝ) * g2 k x

private noncomputable def h0' (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 => h1 m x

private noncomputable def besselS (x : ℝ) : ℝ := ∑' k : ℕ, h0 k x

private noncomputable def besselS' (x : ℝ) : ℝ := ∑' k : ℕ, h1 k x

private noncomputable def besselS'' (x : ℝ) : ℝ := ∑' k : ℕ, h2 k x

private lemma h0_eq_mul (k : ℕ) (x : ℝ) : h0 k x = (harmonic k : ℝ) * g0 k x := by
  unfold h0 g0
  ring

private lemma harmonic_nonneg_real (k : ℕ) : (0 : ℝ) ≤ (harmonic k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    positivity

private lemma harmonic_le_nat_real (k : ℕ) : (harmonic k : ℝ) ≤ (k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith

private lemma harmonic_le_factorial_real (k : ℕ) :
    (harmonic k : ℝ) ≤ (Nat.factorial k : ℝ) :=
  (harmonic_le_nat_real k).trans (by exact_mod_cast Nat.self_le_factorial k)

private lemma nat_succ_le_four_pow (k : ℕ) : (k : ℝ) + 1 ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma hasDerivAt_h0 (k : ℕ) (x : ℝ) : HasDerivAt (h0 k) (h0' k x) x := by
  have hfun : h0 k = fun y => (harmonic k : ℝ) * g0 k y := funext (h0_eq_mul k)
  rw [hfun]
  refine ((hasDerivAt_g0 k x).const_mul (harmonic k : ℝ)).congr_deriv ?_
  cases k <;> simp [g0', h0', h1]

private lemma hasDerivAt_h1 (k : ℕ) (x : ℝ) : HasDerivAt (h1 k) (h2 k x) x :=
  (hasDerivAt_g1 k x).const_mul (harmonic (k + 1) : ℝ)

private lemma norm_h0_le (k : ℕ) (x : ℝ) :
    ‖h0 k x‖ ≤ (x ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  rw [h0_eq_mul, g0_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (harmonic_nonneg_real k),
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < (4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2 := by positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k) = (x ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow, ← mul_div_assoc, div_le_div_iff₀ hden hfacpos]
  have hh : (harmonic k : ℝ) ≤ (Nat.factorial k : ℝ) := harmonic_le_factorial_real k
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hxk : 0 ≤ (x ^ 2) ^ k := by positivity
  have hcoef : (harmonic k : ℝ) * (Nat.factorial k : ℝ) ≤
      (4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2 := by
    have h1 : (harmonic k : ℝ) * (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
      nlinarith [harmonic_nonneg_real k]
    nlinarith
  nlinarith

private lemma norm_h1_le (k : ℕ) (x : ℝ) :
    ‖h1 k x‖ ≤ |x| * ((x ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
  unfold h1 g1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (harmonic_nonneg_real (k + 1)),
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < 2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k + 1) = |x| * (x ^ 2) ^ k := by
    rw [pow_succ, pow_mul, sq_abs, mul_comm]
  have hlhs : (harmonic (k + 1) : ℝ) * (|x| ^ (2 * k + 1) /
      (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))) =
      |x| * ((harmonic (k + 1) : ℝ) * (x ^ 2) ^ k /
        (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))) := by
    rw [hpow]
    ring
  rw [hlhs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x)
  rw [div_le_div_iff₀ hden hfacpos]
  have hh : (harmonic (k + 1) : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) :=
    harmonic_le_factorial_real (k + 1)
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hxk : 0 ≤ (x ^ 2) ^ k := by positivity
  have hcoef : (harmonic (k + 1) : ℝ) * (Nat.factorial k : ℝ) ≤
      2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    have h1 : (harmonic (k + 1) : ℝ) * (Nat.factorial k : ℝ) ≤
        (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
      nlinarith [harmonic_nonneg_real (k + 1)]
    have h2 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by positivity
    nlinarith
  nlinarith

private lemma norm_h2_le (k : ℕ) (x : ℝ) :
    ‖h2 k x‖ ≤ (x ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  unfold h2 g2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (harmonic_nonneg_real (k + 1)),
    abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
  have h2k1 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
  rw [abs_of_nonneg h2k1]
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hden : (0 : ℝ) < 2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    positivity
  rw [abs_of_pos hden]
  have hpow : |x| ^ (2 * k) = (x ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow, ← mul_div_assoc, div_le_div_iff₀ hden hfacpos]
  have hfac_eq : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hh : (harmonic (k + 1) : ℝ) ≤ (k : ℝ) + 1 := by
    simpa using harmonic_le_nat_real (k + 1)
  have h4 : (k : ℝ) + 1 ≤ (4 : ℝ) ^ k := nat_succ_le_four_pow k
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hxk : 0 ≤ (x ^ 2) ^ k := by positivity
  have hcoef : (harmonic (k + 1) : ℝ) * (2 * (k : ℝ) + 1) ≤
      2 * (4 : ℝ) ^ k * (Nat.factorial (k + 1) : ℝ) := by
    rw [hfac_eq]
    have h1 : (harmonic (k + 1) : ℝ) * (2 * (k : ℝ) + 1) ≤ ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) := by
      have h2 : 2 * (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
      exact mul_le_mul hh h2 h2k1 (by positivity)
    have h2 : ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ≤ 2 * (4 : ℝ) ^ k * ((k : ℝ) + 1) := by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      nlinarith
    have h3 : 2 * (4 : ℝ) ^ k * ((k : ℝ) + 1) ≤
        2 * (4 : ℝ) ^ k * (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) := by
      have ha : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * (Nat.factorial k : ℝ) :=
        le_mul_of_one_le_right (by positivity) hfac_ge1
      nlinarith [show (0 : ℝ) ≤ 2 * (4 : ℝ) ^ k by positivity]
    exact h1.trans (h2.trans h3)
  have hmul : (harmonic (k + 1) : ℝ) * ((2 * (k : ℝ) + 1) * (x ^ 2) ^ k) * (Nat.factorial k : ℝ) ≤
      (x ^ 2) ^ k * (2 * (4 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) := by
    have hstep : (harmonic (k + 1) : ℝ) * (2 * (k : ℝ) + 1) * ((x ^ 2) ^ k * (Nat.factorial k : ℝ)) ≤
        (2 * (4 : ℝ) ^ k * (Nat.factorial (k + 1) : ℝ)) * ((x ^ 2) ^ k * (Nat.factorial k : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    linarith
  exact hmul

private lemma summable_h0 (x : ℝ) : Summable (fun k => h0 k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (x ^ 2)) (fun k => norm_h0_le k x)

private lemma summable_h1 (x : ℝ) : Summable (fun k => h1 k x) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (x ^ 2)).mul_left |x|)
    (fun k => norm_h1_le k x)

private lemma summable_h2 (x : ℝ) : Summable (fun k => h2 k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (x ^ 2)) (fun k => norm_h2_le k x)

private lemma hasDerivAt_besselS (x : ℝ) : HasDerivAt besselS (besselS' x) x := by
  set R : ℝ := |x| + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |x| := abs_nonneg x
    linarith
  let t : Set ℝ := Set.Ioo (-R) R
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ t := by
    have h1 : -|x| ≤ x := neg_abs_le x
    have h2 : x ≤ |x| := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => R * ((R ^ 2) ^ m / (Nat.factorial m : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (R ^ 2)).mul_left R
  have hbound : ∀ k y, y ∈ t → ‖h0' k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    cases k with
    | zero =>
      simp [h0', u]
    | succ m =>
      simp only [h0', u]
      have h1 := norm_h1_le m y
      have hysq : y ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
      have hpow : (y ^ 2) ^ m ≤ (R ^ 2) ^ m := pow_le_pow_left₀ (sq_nonneg y) hysq m
      exact h1.trans (mul_le_mul hyR (div_le_div_of_nonneg_right hpow (by positivity))
        (by positivity) (le_of_lt hRpos))
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_h0 k y) hbound h0_mem (summable_h0 0) hx_mem
  have htsum : (∑' k : ℕ, h0' k x) = besselS' x := by
    have hsum' : Summable (fun k => h0' k x) :=
      Summable.of_norm_bounded hu (fun k => hbound k x hx_mem)
    rw [hsum'.tsum_eq_zero_add]
    simp [h0', besselS']
  rw [htsum] at hd
  exact hd

private lemma hasDerivAt_besselS' (x : ℝ) : HasDerivAt besselS' (besselS'' x) x := by
  set R : ℝ := |x| + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |x| := abs_nonneg x
    linarith
  let t : Set ℝ := Set.Ioo (-R) R
  have h0_mem : (0 : ℝ) ∈ t := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ t := by
    have h1 : -|x| ≤ x := neg_abs_le x
    have h2 : x ≤ |x| := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → ℝ := fun k => (R ^ 2) ^ k / (Nat.factorial k : ℝ)
  have hu : Summable u := Real.summable_pow_div_factorial (R ^ 2)
  have hbound : ∀ k y, y ∈ t → ‖h2 k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hysq : y ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
    have hpow : (y ^ 2) ^ k ≤ (R ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg y) hysq k
    exact (norm_h2_le k y).trans (div_le_div_of_nonneg_right hpow (by positivity))
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_h1 k y) hbound h0_mem (summable_h1 0) hx_mem

private lemma besselS_ode (x : ℝ) :
    x * besselS'' x + besselS' x + x * besselS x = 2 * besselJ0' x := by
  have hs0 := (summable_h0 x).mul_left x
  have hs1 := summable_h1 x
  have hs2 := (summable_h2 x).mul_left x
  rw [besselS, besselS', besselS'', besselJ0', ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← (hs2.tsum_add hs1), ← ((hs2.add hs1).tsum_add hs0)]
  congr 1
  ext k
  rw [h0_eq_mul]
  unfold h1 h2
  have hJ := besselJ0_ode_term k x
  have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + ((k : ℝ) + 1)⁻¹ := by
    rw [harmonic_succ]
    push_cast
    ring
  have hsplit : x * ((harmonic (k + 1) : ℝ) * g2 k x) + (harmonic (k + 1) : ℝ) * g1 k x +
      x * ((harmonic k : ℝ) * g0 k x) =
      (harmonic (k + 1) : ℝ) * (x * g2 k x + g1 k x + x * g0 k x) -
        ((k : ℝ) + 1)⁻¹ * (x * g0 k x) := by
    rw [hharm]
    ring
  rw [hsplit, hJ, mul_zero, zero_sub, g0_eq]
  unfold g1
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkp1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [hfac] at hk1 ⊢
  rw [pow_succ (-1 : ℝ), pow_succ x]
  field_simp

private lemma besselY0_eq (x : ℝ) :
    besselY0 x =
      (2 / Real.pi) *
        ((Real.log (x / 2) + Real.eulerMascheroniConstant) * besselJ0 x - besselS x) := rfl

private noncomputable def besselY0' (x : ℝ) : ℝ :=
  (2 / Real.pi) *
    (x⁻¹ * besselJ0 x +
      (Real.log (x / 2) + Real.eulerMascheroniConstant) * besselJ0' x - besselS' x)

private noncomputable def besselY0'' (x : ℝ) : ℝ :=
  (2 / Real.pi) *
    (-(x ^ 2)⁻¹ * besselJ0 x + 2 * x⁻¹ * besselJ0' x +
      (Real.log (x / 2) + Real.eulerMascheroniConstant) * besselJ0'' x - besselS'' x)

private lemma hasDerivAt_log_half_add_gamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (y / 2) + Real.eulerMascheroniConstant) x⁻¹ x := by
  have hdiv : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x :=
    (hasDerivAt_id x).div_const 2
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y / 2)) ((1 / 2) / (x / 2)) x :=
    hdiv.log (by positivity)
  refine (hlog.add_const Real.eulerMascheroniConstant).congr_deriv ?_
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp

private lemma hasDerivAt_besselY0 {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselY0 (besselY0' x) x := by
  have hfun : besselY0 = fun y =>
      (2 / Real.pi) *
        ((Real.log (y / 2) + Real.eulerMascheroniConstant) * besselJ0 y - besselS y) := rfl
  rw [hfun]
  have h1 := (hasDerivAt_log_half_add_gamma hx).mul (hasDerivAt_besselJ0 x)
  have h2 := h1.sub (hasDerivAt_besselS x)
  exact h2.const_mul (2 / Real.pi)

private lemma hasDerivAt_besselY0' {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselY0' (besselY0'' x) x := by
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
  have h1 := hinv.mul (hasDerivAt_besselJ0 x)
  have h2 := (hasDerivAt_log_half_add_gamma hx).mul (hasDerivAt_besselJ0' x)
  have h3 := (h1.add h2).sub (hasDerivAt_besselS' x)
  refine (h3.const_mul (2 / Real.pi)).congr_deriv ?_
  unfold besselY0''
  ring

private lemma besselY0_ode {x : ℝ} (hx : 0 < x) :
    x * besselY0'' x + besselY0' x + x * besselY0 x = 0 := by
  rw [besselY0_eq]
  unfold besselY0' besselY0''
  have hJ := besselJ0_ode x
  have hS := besselS_ode x
  have hx_ne : x ≠ 0 := hx.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  linear_combination
    2 * (Real.log (x / 2) + Real.eulerMascheroniConstant) * x * hJ - 2 * x * hS

private lemma besselJ0_one_bounds : (2 : ℝ) / 3 ≤ besselJ0 1 ∧ besselJ0 1 ≤ 5 / 6 := by
  have hgeom1 : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact (summable_nat_add_iff 1).mpr h
  have hgeom2 : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 2)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact (summable_nat_add_iff 2).mpr h
  have hle_any : ∀ m : ℕ, ‖g0 m 1‖ ≤ (1 / 4 : ℝ) ^ m := by
    intro m
    rw [g0_eq, one_pow, mul_one, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    have hden : (0 : ℝ) < (4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2 := by positivity
    rw [abs_of_pos hden, one_div, one_div, inv_pow]
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
      nlinarith
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    rw [inv_le_inv₀ hden h4pos]
    exact le_mul_of_one_le_right (le_of_lt h4pos) hfac1
  have hgeom_val : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = 4 / 3 := by
    have hsum : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = (1 - 1 / 4 : ℝ)⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [hsum]
    norm_num
  constructor
  · rw [besselJ0_eq_tsum, (summable_g0 1).tsum_eq_zero_add]
    have hg00 : g0 0 1 = 1 := by simp [g0]
    rw [hg00]
    have hsum_norm : ‖∑' k : ℕ, g0 (k + 1) 1‖ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) :=
      (norm_tsum_le_tsum_norm ((summable_g0 1).comp_injective Nat.succ_injective).norm).trans
        (Summable.tsum_le_tsum (fun k => hle_any (k + 1))
          ((summable_g0 1).comp_injective Nat.succ_injective).norm hgeom1)
    have hshift : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
      have h1 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
        simp_rw [pow_succ']
        exact tsum_mul_left
      rw [h1, hgeom_val]
      norm_num
    rw [hshift, Real.norm_eq_abs] at hsum_norm
    linarith [(abs_le.mp hsum_norm).1]
  · rw [besselJ0_eq_tsum, (summable_g0 1).tsum_eq_zero_add]
    have hs1 : Summable (fun k : ℕ => g0 (k + 1) 1) :=
      (summable_g0 1).comp_injective Nat.succ_injective
    rw [hs1.tsum_eq_zero_add]
    have hg00 : g0 0 1 = 1 := by simp [g0]
    have hg01 : g0 1 1 = -(1 / 4 : ℝ) := by
      rw [g0_eq]
      norm_num
    rw [hg00, hg01]
    have hs2 : Summable (fun k : ℕ => g0 (k + 2) 1) :=
      hs1.comp_injective Nat.succ_injective
    have hsum_norm : ‖∑' k : ℕ, g0 (k + 2) 1‖ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 2) :=
      (norm_tsum_le_tsum_norm hs2.norm).trans
        (Summable.tsum_le_tsum (fun k => hle_any (k + 2)) hs2.norm hgeom2)
    have hshift2 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 2)) = 1 / 12 := by
      have h1 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 2)) =
          (1 / 16 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
        have hpow : ∀ k : ℕ, (1 / 4 : ℝ) ^ (k + 2) = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
          intro k
          rw [pow_add]
          ring
        simp_rw [hpow]
        exact tsum_mul_left
      rw [h1, hgeom_val]
      norm_num
    rw [hshift2, Real.norm_eq_abs] at hsum_norm
    linarith [(abs_le.mp hsum_norm).2]

private lemma besselS_one_le : besselS 1 ≤ -(5 / 24 : ℝ) := by
  unfold besselS
  rw [(summable_h0 1).tsum_eq_zero_add]
  have hs1 : Summable (fun k : ℕ => h0 (k + 1) 1) :=
    (summable_h0 1).comp_injective Nat.succ_injective
  rw [hs1.tsum_eq_zero_add]
  have hh00 : h0 0 1 = 0 := by simp [h0]
  have hh01 : h0 1 1 = -(1 / 4 : ℝ) := by
    rw [h0_eq_mul, g0_eq]
    simp [harmonic_succ]
    norm_num
  rw [hh00, hh01]
  have hs2 : Summable (fun k : ℕ => h0 (k + 2) 1) :=
    hs1.comp_injective Nat.succ_injective
  have hgeom2 : Summable (fun k : ℕ => (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact ((summable_nat_add_iff 2).mpr h).mul_left (1 / 2)
  have hle : ∀ k : ℕ, ‖h0 (k + 2) 1‖ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) := by
    intro k
    rw [h0_eq_mul, g0_eq, one_pow, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (harmonic_nonneg_real (k + 2)), abs_div, abs_pow, abs_neg, abs_one, one_pow]
    have hden : (0 : ℝ) < (4 : ℝ) ^ (k + 2) * (Nat.factorial (k + 2) : ℝ) ^ 2 := by positivity
    rw [abs_of_pos hden, ← mul_div_assoc, mul_one]
    have hfac2 : (2 : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
      have hnat : 2 ≤ Nat.factorial (k + 2) := by
        have h1 : k + 2 ≤ Nat.factorial (k + 2) := Nat.self_le_factorial (k + 2)
        omega
      exact_mod_cast hnat
    have hh : (harmonic (k + 2) : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) :=
      harmonic_le_factorial_real (k + 2)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k + 2) := by positivity
    have hpow_eq : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) = 1 / (2 * (4 : ℝ) ^ (k + 2)) := by
      rw [div_pow, one_pow]
      ring
    rw [hpow_eq, div_le_div_iff₀ hden (by positivity)]
    have hcoef : 2 * (harmonic (k + 2) : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) ^ 2 := by
      nlinarith [harmonic_nonneg_real (k + 2)]
    nlinarith
  have hsum_norm : ‖∑' k : ℕ, h0 (k + 2) 1‖ ≤ ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) :=
    (norm_tsum_le_tsum_norm hs2.norm).trans
      (Summable.tsum_le_tsum hle hs2.norm hgeom2)
  have hval : (∑' k : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2)) = 1 / 24 := by
    have hsum : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = (1 - 1 / 4 : ℝ)⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hpow : ∀ k : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) =
        (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by
      intro k
      rw [pow_add]
      ring
    simp_rw [hpow]
    rw [tsum_mul_left, hsum]
    norm_num
  rw [hval, Real.norm_eq_abs] at hsum_norm
  linarith [(abs_le.mp hsum_norm).2]

private lemma besselY0_one_pos : 0 < besselY0 1 := by
  rw [besselY0_eq]
  have hcoef : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  refine mul_pos hcoef ?_
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hgamma : (1 : ℝ) / 2 < Real.eulerMascheroniConstant :=
    Real.one_half_lt_eulerMascheroniConstant
  have hfactor : -(1 / 5 : ℝ) < Real.log (1 / 2 : ℝ) + Real.eulerMascheroniConstant := by
    linarith
  have ⟨hJlo, hJhi⟩ := besselJ0_one_bounds
  have hS := besselS_one_le
  have hprod : -(1 / 6 : ℝ) <
      (Real.log (1 / 2 : ℝ) + Real.eulerMascheroniConstant) * besselJ0 1 := by
    nlinarith
  linarith

/-!
## 2. Energy bounds for `u(x) = √x * Y_0(x)`
-/

private noncomputable def uFun (x : ℝ) : ℝ := Real.sqrt x * besselY0 x

private noncomputable def uFun' (x : ℝ) : ℝ :=
  (2 * Real.sqrt x)⁻¹ * besselY0 x + Real.sqrt x * besselY0' x

private noncomputable def uFun'' (x : ℝ) : ℝ :=
  -(4 * x * Real.sqrt x)⁻¹ * besselY0 x + (Real.sqrt x)⁻¹ * besselY0' x +
    Real.sqrt x * besselY0'' x

private lemma hasDerivAt_uFun {x : ℝ} (hx : 0 < x) :
    HasDerivAt uFun (uFun' x) x := by
  have h1 : HasDerivAt Real.sqrt (2 * Real.sqrt x)⁻¹ x := by
    simpa [one_div] using Real.hasDerivAt_sqrt hx.ne'
  have h2 := hasDerivAt_besselY0 hx
  exact h1.mul h2

private lemma hasDerivAt_uFun' {x : ℝ} (hx : 0 < x) :
    HasDerivAt uFun' (uFun'' x) x := by
  have hs : HasDerivAt Real.sqrt (2 * Real.sqrt x)⁻¹ x := by
    simpa [one_div] using Real.hasDerivAt_sqrt hx.ne'
  have hs_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h2s_ne : 2 * Real.sqrt x ≠ 0 := by positivity
  have hinv : HasDerivAt (fun y => (2 * Real.sqrt y)⁻¹) (-(4 * x * Real.sqrt x)⁻¹) x := by
    have h2s : HasDerivAt (fun y => 2 * Real.sqrt y) (2 * (2 * Real.sqrt x)⁻¹) x :=
      hs.const_mul 2
    refine (h2s.inv h2s_ne).congr_deriv ?_
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp
    nlinarith [hsq]
  have hterm1 := hinv.mul (hasDerivAt_besselY0 hx)
  have hterm2 := hs.mul (hasDerivAt_besselY0' hx)
  refine (hterm1.add hterm2).congr_deriv ?_
  unfold uFun''
  field_simp
  ring

private lemma uFun_ode {x : ℝ} (hx : 0 < x) :
    uFun'' x + uFun x = -uFun x / (4 * x ^ 2) := by
  unfold uFun uFun''
  have hode := besselY0_ode hx
  have hs_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  field_simp
  rw [hsq]
  linear_combination 4 * x ^ 2 * hode

private noncomputable def energy (x : ℝ) : ℝ := uFun x ^ 2 + uFun' x ^ 2

private lemma hasDerivAt_energy {x : ℝ} (hx : 0 < x) :
    HasDerivAt energy (-(uFun x * uFun' x) / (2 * x ^ 2)) x := by
  have h1 : HasDerivAt (fun y => uFun y ^ 2) (2 * uFun x ^ (2 - 1) * uFun' x) x :=
    (hasDerivAt_uFun hx).pow 2
  have h2 : HasDerivAt (fun y => uFun' y ^ 2) (2 * uFun' x ^ (2 - 1) * uFun'' x) x :=
    (hasDerivAt_uFun' hx).pow 2
  refine (h1.add h2).congr_deriv ?_
  have hode := uFun_ode hx
  have hx_ne : x ≠ 0 := hx.ne'
  have hpow1 : (2 : ℕ) - 1 = 1 := rfl
  rw [hpow1, pow_one, pow_one]
  have hcomb : 2 * uFun x * uFun' x + 2 * uFun' x * uFun'' x =
      2 * uFun' x * (uFun'' x + uFun x) := by ring
  rw [hcomb, hode]
  field_simp
  ring

private lemma hasDerivAt_inv_four_mul {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => 1 / (4 * y)) (-(1 / (4 * x ^ 2))) x := by
  have h4x : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
    simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
  have hinv := h4x.inv (by positivity : 4 * x ≠ 0)
  have hfun : (fun y : ℝ => 1 / (4 * y)) = (fun y : ℝ => (4 * y)⁻¹) := by
    ext y
    exact one_div (4 * y)
  rw [hfun]
  refine hinv.congr_deriv ?_
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp

private lemma energy_bounds :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ x : ℝ, 1 ≤ x → c1 ≤ energy x ∧ energy x ≤ c2 := by
  have hE1_pos : 0 < energy 1 := by
    unfold energy uFun
    rw [Real.sqrt_one, one_mul]
    have hY1 : 0 < besselY0 1 := besselY0_one_pos
    nlinarith [sq_nonneg (uFun' 1)]
  refine ⟨Real.exp (-(1 / 4 : ℝ)) * energy 1, Real.exp (1 / 4 : ℝ) * energy 1,
    by positivity, by positivity, ?_⟩
  have hF_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => Real.exp (1 / (4 * y)) * energy y)
        (Real.exp (1 / (4 * x)) * -(1 / (4 * x ^ 2)) * energy x +
          Real.exp (1 / (4 * x)) * (-(uFun x * uFun' x) / (2 * x ^ 2))) x := by
    intro x hxpos
    exact (hasDerivAt_inv_four_mul hxpos).exp.mul (hasDerivAt_energy hxpos)
  have hG_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => Real.exp (-(1 / (4 * y))) * energy y)
        (Real.exp (-(1 / (4 * x))) * (1 / (4 * x ^ 2)) * energy x +
          Real.exp (-(1 / (4 * x))) * (-(uFun x * uFun' x) / (2 * x ^ 2))) x := by
    intro x hxpos
    have hneg : HasDerivAt (fun y : ℝ => -(1 / (4 * y))) (1 / (4 * x ^ 2)) x :=
      (hasDerivAt_inv_four_mul hxpos).neg.congr_deriv (neg_neg _)
    exact hneg.exp.mul (hasDerivAt_energy hxpos)
  have hF_anti : AntitoneOn (fun x => Real.exp (1 / (4 * x)) * energy x) (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · intro x hx
      exact (hF_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hF_deriv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      rw [(hF_deriv x hxpos).deriv]
      have hexp : 0 < Real.exp (1 / (4 * x)) := Real.exp_pos _
      have hsq : 0 ≤ (uFun x + uFun' x) ^ 2 := sq_nonneg _
      have hx2 : 0 < 4 * x ^ 2 := by positivity
      have hrewrite : Real.exp (1 / (4 * x)) * -(1 / (4 * x ^ 2)) * energy x +
          Real.exp (1 / (4 * x)) * (-(uFun x * uFun' x) / (2 * x ^ 2)) =
          -(Real.exp (1 / (4 * x)) * (uFun x + uFun' x) ^ 2 / (4 * x ^ 2)) := by
        unfold energy
        field_simp
        ring
      rw [hrewrite]
      exact neg_nonpos.mpr (by positivity)
  have hG_mono : MonotoneOn (fun x => Real.exp (-(1 / (4 * x))) * energy x) (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      exact (hG_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hG_deriv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      rw [(hG_deriv x hxpos).deriv]
      have hexp : 0 < Real.exp (-(1 / (4 * x))) := Real.exp_pos _
      have hsq : 0 ≤ (uFun x - uFun' x) ^ 2 := sq_nonneg _
      have hx2 : 0 < 4 * x ^ 2 := by positivity
      have hrewrite : Real.exp (-(1 / (4 * x))) * (1 / (4 * x ^ 2)) * energy x +
          Real.exp (-(1 / (4 * x))) * (-(uFun x * uFun' x) / (2 * x ^ 2)) =
          Real.exp (-(1 / (4 * x))) * (uFun x - uFun' x) ^ 2 / (4 * x ^ 2) := by
        unfold energy
        field_simp
        ring
      rw [hrewrite]
      positivity
  intro x hx
  have hEx_nonneg : 0 ≤ energy x := by
    unfold energy
    positivity
  have hupper : energy x ≤ Real.exp (1 / 4 : ℝ) * energy 1 := by
    have h1 : Real.exp (1 / (4 * x)) * energy x ≤ Real.exp (1 / (4 * 1)) * energy 1 :=
      hF_anti (Set.self_mem_Ici) hx hx
    have hge1 : 1 ≤ Real.exp (1 / (4 * x)) := Real.one_le_exp (by positivity)
    have h2 : energy x ≤ Real.exp (1 / (4 * x)) * energy x :=
      le_mul_of_one_le_left hEx_nonneg hge1
    simpa [mul_one] using h2.trans h1
  have hlower : Real.exp (-(1 / 4 : ℝ)) * energy 1 ≤ energy x := by
    have h1 : Real.exp (-(1 / (4 * 1))) * energy 1 ≤ Real.exp (-(1 / (4 * x))) * energy x :=
      hG_mono (Set.self_mem_Ici) hx hx
    have hle1 : Real.exp (-(1 / (4 * x))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : Real.exp (-(1 / (4 * x))) * energy x ≤ energy x :=
      mul_le_of_le_one_left hEx_nonneg hle1
    simpa [mul_one] using h1.trans h2
  exact ⟨hlower, hupper⟩

/-!
## 3. Complexified phase convergence and asymptotic formula for `besselY0`
-/

private noncomputable def zFun (x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.I) * ((uFun' x : ℂ) + (uFun x : ℂ) * Complex.I)

private noncomputable def zFun' (x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.I) * (-(uFun x : ℂ) / (4 * (x : ℂ) ^ 2))

private lemma hasDerivAt_zFun {x : ℝ} (hx : 0 < x) : HasDerivAt zFun (zFun' x) x := by
  have h_ofReal : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x :=
    Complex.ofRealCLM.hasDerivAt
  have hexp_arg : HasDerivAt (fun y : ℝ => -(y : ℂ) * Complex.I) (-Complex.I) x := by
    have h1 := h_ofReal.neg.mul_const Complex.I
    simpa using h1
  have hexp : HasDerivAt (fun y : ℝ => Complex.exp (-(y : ℂ) * Complex.I))
      (Complex.exp (-(x : ℂ) * Complex.I) * (-Complex.I)) x :=
    hexp_arg.cexp
  have hu : HasDerivAt (fun y : ℝ => (uFun y : ℂ)) (uFun' x : ℂ) x :=
    (hasDerivAt_uFun hx).ofReal_comp
  have hu' : HasDerivAt (fun y : ℝ => (uFun' y : ℂ)) (uFun'' x : ℂ) x :=
    (hasDerivAt_uFun' hx).ofReal_comp
  have hcomb : HasDerivAt (fun y : ℝ => (uFun' y : ℂ) + (uFun y : ℂ) * Complex.I)
      ((uFun'' x : ℂ) + (uFun' x : ℂ) * Complex.I) x :=
    hu'.add (hu.mul_const Complex.I)
  refine (hexp.mul hcomb).congr_deriv ?_
  unfold zFun'
  have hode : (uFun'' x : ℂ) + (uFun x : ℂ) = -(uFun x : ℂ) / (4 * (x : ℂ) ^ 2) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (uFun_ode hx)
    simpa using h
  calc
    Complex.exp (-(x : ℂ) * Complex.I) * -Complex.I *
          ((uFun' x : ℂ) + (uFun x : ℂ) * Complex.I) +
        Complex.exp (-(x : ℂ) * Complex.I) * ((uFun'' x : ℂ) + (uFun' x : ℂ) * Complex.I)
      = Complex.exp (-(x : ℂ) * Complex.I) * ((uFun'' x : ℂ) + (uFun x : ℂ)) := by
        ring_nf
        rw [Complex.I_sq]
        ring
    _ = Complex.exp (-(x : ℂ) * Complex.I) * (-(uFun x : ℂ) / (4 * (x : ℂ) ^ 2)) := by
        rw [hode]

private lemma norm_zFun (x : ℝ) : ‖zFun x‖ = Real.sqrt (energy x) := by
  unfold zFun energy
  rw [norm_mul]
  have h1 : ‖Complex.exp (-(x : ℂ) * Complex.I)‖ = 1 := by
    have : -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_mul, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  ring_nf

private lemma besselY0_asymptotic :
    ∃ R φ M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∀ x : ℝ, 1 ≤ x → |Real.sqrt x * besselY0 x - R * Real.sin (x + φ)| ≤ M / x := by
  obtain ⟨c1, c2, hc1, hc2, hE⟩ := energy_bounds
  set M : ℝ := Real.sqrt c2 / 4
  have hM_nonneg : 0 ≤ M := by positivity
  have hnorm_deriv : ∀ t : ℝ, 1 ≤ t → ‖zFun' t‖ ≤ M / t ^ 2 := by
    intro t ht
    unfold zFun'
    rw [norm_mul]
    have h1 : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
      have : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4, abs_of_pos htpos]
    have hu_le : |uFun t| ≤ Real.sqrt c2 := by
      have hsq : uFun t ^ 2 ≤ c2 := by
        have hEt := (hE t ht).2
        unfold energy at hEt
        nlinarith [sq_nonneg (uFun' t)]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    calc |uFun t| / (4 * t ^ 2)
        ≤ Real.sqrt c2 / (4 * t ^ 2) := div_le_div_of_nonneg_right hu_le (by positivity)
      _ = M / t ^ 2 := by simp [M, div_div]
  have hz_diff : ∀ x y : ℝ, 1 ≤ x → x ≤ y → ‖zFun y - zFun x‖ ≤ M / x := by
    intro x y hx hxy
    have hcont_u : ContinuousOn uFun (Set.uIcc x y) := by
      intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
      exact (hasDerivAt_uFun htpos).continuousAt.continuousWithinAt
    have hcont_z' : ContinuousOn zFun' (Set.uIcc x y) := by
      unfold zFun'
      have h1 : ContinuousOn (fun t : ℝ => Complex.exp (-(t : ℂ) * Complex.I)) (Set.uIcc x y) :=
        ((Complex.continuous_ofReal.neg.mul continuous_const).cexp).continuousOn
      have h2 : ContinuousOn (fun t : ℝ => -(uFun t : ℂ)) (Set.uIcc x y) :=
        (Complex.continuous_ofReal.comp_continuousOn hcont_u).neg
      have h3 : ContinuousOn (fun t : ℝ => 4 * (t : ℂ) ^ 2) (Set.uIcc x y) :=
        (continuous_const.mul (Complex.continuous_ofReal.pow 2)).continuousOn
      have hne : ∀ t ∈ Set.uIcc x y, 4 * (t : ℂ) ^ 2 ≠ 0 := by
        intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr htpos.ne'))
      exact h1.mul (h2.div h3 hne)
    have hint_z' : IntervalIntegrable zFun' MeasureTheory.volume x y :=
      hcont_z'.intervalIntegrable
    have hftc : ∫ t in x..y, zFun' t = zFun y - zFun x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        exact hasDerivAt_zFun (lt_of_lt_of_le zero_lt_one (hx.trans ht.1))
      · exact hint_z'
    have hcont_rhs : ContinuousOn (fun t : ℝ => M / t ^ 2) (Set.uIcc x y) := by
      refine continuousOn_const.div (continuous_pow 2).continuousOn ?_
      intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      exact pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)).ne'
    have hint_rhs : IntervalIntegrable (fun t : ℝ => M / t ^ 2) MeasureTheory.volume x y :=
      hcont_rhs.intervalIntegrable
    have hftc_rhs : ∫ t in x..y, (M / t ^ 2) = (-M / y) - (-M / x) := by
      have hfun_eq : (fun s : ℝ => -M / s) = (fun s : ℝ => (-M) * s⁻¹) := by
        ext s
        exact div_eq_mul_inv (-M) s
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -M / s)
      · intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
        rw [hfun_eq]
        refine ((hasDerivAt_inv htpos.ne').const_mul (-M)).congr_deriv ?_
        ring_nf
      · exact hint_rhs
    have hnorm_le : ‖∫ t in x..y, zFun' t‖ ≤ ∫ t in x..y, ‖zFun' t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hxy
    have hmono : ∫ t in x..y, ‖zFun' t‖ ≤ ∫ t in x..y, (M / t ^ 2) :=
      intervalIntegral.integral_mono_on hxy hint_z'.norm hint_rhs
        (fun t ht => hnorm_deriv t (hx.trans ht.1))
    rw [← hftc]
    have hypos : 0 < y := lt_of_lt_of_le zero_lt_one (hx.trans hxy)
    have hfinal : (-M / y) - (-M / x) ≤ M / x := by
      have : 0 ≤ M / y := by positivity
      linarith [neg_div y M, neg_div x M]
    exact hnorm_le.trans (hmono.trans (hftc_rhs ▸ hfinal))
  have hcauchy : CauchySeq (fun n : ℕ => zFun ((n : ℝ) + 1)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1m : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hM_lt : ∀ k : ℕ, N ≤ k → M / ((k : ℝ) + 1) < ε := by
      intro k hk
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hkpos]
      have hNk : (N : ℝ) < (k : ℝ) + 1 := by
        have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hM_lt_N : M < ε * (N : ℝ) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hε).mp hN
      nlinarith
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      exact (hz_diff ((m : ℝ) + 1) ((n : ℝ) + 1) h1m
        (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans_lt (hM_lt m hm)
    · exact (hz_diff ((n : ℝ) + 1) ((m : ℝ) + 1) h1n
        (by exact_mod_cast Nat.add_le_add_right hnm 1)).trans_lt (hM_lt n hn)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_norm_ge : Real.sqrt c1 ≤ ‖L‖ := by
    have hnorm_tend : Filter.Tendsto (fun n : ℕ => ‖zFun ((n : ℝ) + 1)‖) Filter.atTop (nhds ‖L‖) :=
      hL.norm
    exact ge_of_tendsto hnorm_tend (Filter.Eventually.of_forall fun n => by
      rw [norm_zFun]
      exact Real.sqrt_le_sqrt (hE ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1)
  have hR_pos : 0 < ‖L‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr hc1) hL_norm_ge
  have hdist_L : ∀ x : ℝ, 1 ≤ x → ‖zFun x - L‖ ≤ M / x := by
    intro x hx
    have htend : Filter.Tendsto (fun n : ℕ => ‖zFun ((n : ℝ) + 1) - zFun x‖)
        Filter.atTop (nhds ‖L - zFun x‖) :=
      (hL.sub tendsto_const_nhds).norm
    have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖zFun ((n : ℝ) + 1) - zFun x‖ ≤ M / x := by
      obtain ⟨N, hN⟩ := exists_nat_ge x
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hxn : x ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact hz_diff x ((n : ℝ) + 1) hx hxn
    rw [norm_sub_rev]
    exact le_of_tendsto htend hev
  refine ⟨‖L‖, Complex.arg L, M, hR_pos, hM_nonneg, ?_⟩
  intro x hx
  have hmul : Complex.exp ((x : ℂ) * Complex.I) * (zFun x - L) =
      ((uFun' x : ℂ) + (uFun x : ℂ) * Complex.I) -
        (‖L‖ : ℂ) * Complex.exp (((x + Complex.arg L : ℝ) : ℂ) * Complex.I) := by
    unfold zFun
    rw [mul_sub, ← mul_assoc, ← Complex.exp_add]
    have h0 : (x : ℂ) * Complex.I + -(x : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
    congr 1
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I L]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have him : (Complex.exp ((x : ℂ) * Complex.I) * (zFun x - L)).im =
      Real.sqrt x * besselY0 x - ‖L‖ * Real.sin (x + Complex.arg L) := by
    rw [hmul]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, zero_mul, add_zero,
      zero_add, Complex.exp_ofReal_mul_I_im, uFun]
  have hnorm_eq : ‖Complex.exp ((x : ℂ) * Complex.I) * (zFun x - L)‖ = ‖zFun x - L‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc |Real.sqrt x * besselY0 x - ‖L‖ * Real.sin (x + Complex.arg L)|
      = |(Complex.exp ((x : ℂ) * Complex.I) * (zFun x - L)).im| := by rw [him]
    _ ≤ ‖Complex.exp ((x : ℂ) * Complex.I) * (zFun x - L)‖ := Complex.abs_im_le_norm _
    _ = ‖zFun x - L‖ := hnorm_eq
    _ ≤ M / x := hdist_L x hx


/-!
## 4. Well-definedness of 046963 and pigeonhole small-sine lemma
-/

private lemma sin_one_gt : (7 / 10 : ℝ) < Real.sin 1 := by
  have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
  have h1pi2 : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hlt : Real.sin (Real.pi / 4) < Real.sin 1 := by
    refine Real.strictMonoOn_sin ?_ ?_ hpi4
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
  rw [Real.sin_pi_div_four] at hlt
  have hsqrt : (7 / 5 : ℝ) < √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma exists_large_sin_ge (θ : ℝ) :
    (1 / 4 : ℝ) ≤ |Real.sin θ| ∨ (1 / 4 : ℝ) ≤ |Real.sin (θ + 1)| := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hcos_sq : (9 / 16 : ℝ) < (Real.cos θ) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    have hsin_sq : (Real.sin θ) ^ 2 < 1 / 16 := by
      have : |Real.sin θ| ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (Real.sin θ)]
      rw [sq_abs] at this
      linarith
    linarith
  have hcos_gt : (3 / 4 : ℝ) < |Real.cos θ| := by
    have hsq : (3 / 4 : ℝ) ^ 2 < |Real.cos θ| ^ 2 := by
      rw [sq_abs]; linarith
    nlinarith [abs_nonneg (Real.cos θ)]
  have hsin1 : (7 / 10 : ℝ) < |Real.sin 1| :=
    lt_of_lt_of_le sin_one_gt (le_abs_self _)
  have hadd : Real.cos θ * Real.sin 1 = Real.sin (θ + 1) - Real.sin θ * Real.cos 1 := by
    rw [Real.sin_add]; ring
  have hle : |Real.cos θ| * |Real.sin 1| < 1 / 2 := by
    rw [← abs_mul, hadd]
    have htri := abs_sub (Real.sin (θ + 1)) (Real.sin θ * Real.cos 1)
    have hcos1 : |Real.cos 1| ≤ 1 := Real.abs_cos_le_one 1
    have hmul : |Real.sin θ * Real.cos 1| ≤ |Real.sin θ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hcos1
    linarith
  have hgt : (21 / 40 : ℝ) < |Real.cos θ| * |Real.sin 1| := by
    have : (3 / 4 : ℝ) * (7 / 10 : ℝ) < |Real.cos θ| * |Real.sin 1| := by
      nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin 1)]
    linarith
  linarith

private lemma exists_next_record (R φ M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (hasymp : ∀ x : ℝ, 1 ≤ x → |Real.sqrt x * besselY0 x - R * Real.sin (x + φ)| ≤ M / x)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, N < m ∧ 0 < |besselY0 (m : ℝ)| ∧ |besselY0 (m : ℝ)| < ε := by
  obtain ⟨M1, hM1⟩ := exists_nat_gt (8 * M / R)
  obtain ⟨M2, hM2⟩ := exists_nat_gt (((R + M) / ε) ^ 2)
  let m0 : ℕ := max (max (N + 1) 1) (max M1 M2)
  have hm0_gt : N < m0 := by omega
  have hm0_pos : 1 ≤ m0 := by omega
  have hm0_M1 : M1 ≤ m0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm0_M2 : M2 ≤ m0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpick : ∃ m : ℕ, (m = m0 ∨ m = m0 + 1) ∧ (1 / 4 : ℝ) ≤ |Real.sin ((m : ℝ) + φ)| := by
    rcases exists_large_sin_ge ((m0 : ℝ) + φ) with h | h
    · exact ⟨m0, Or.inl rfl, h⟩
    · refine ⟨m0 + 1, Or.inr rfl, ?_⟩
      push_cast
      simpa [add_assoc, add_comm, add_left_comm] using h
  obtain ⟨m, hm_eq, hsin_ge⟩ := hpick
  have hm_ge : m0 ≤ m := by rcases hm_eq with rfl | rfl <;> omega
  have hm_N : N < m := lt_of_lt_of_le hm0_gt hm_ge
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hm0_pos hm_ge
  have hmp : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmp
  have hMm : M / (m : ℝ) < R / 8 := by
    have h1 : 8 * M / R < (m : ℝ) := by
      have : (M1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hm0_M1 hm_ge
      linarith
    have h2 : 8 * M < R * (m : ℝ) := by
      have := (div_lt_iff₀ hR).mp h1
      linarith
    rw [div_lt_div_iff₀ hmp (by norm_num : (0 : ℝ) < 8)]
    linarith
  have ha := hasymp (m : ℝ) hm1
  have hu_ge : R / 8 < |uFun (m : ℝ)| := by
    have h1 : |R * Real.sin ((m : ℝ) + φ)| - |uFun (m : ℝ)| ≤
        |uFun (m : ℝ) - R * Real.sin ((m : ℝ) + φ)| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos hR] at h1
    change |uFun (m : ℝ) - R * Real.sin ((m : ℝ) + φ)| ≤ M / (m : ℝ) at ha
    nlinarith
  have hu_le : |uFun (m : ℝ)| ≤ R + M := by
    have h1 : |uFun (m : ℝ)| - |R * Real.sin ((m : ℝ) + φ)| ≤
        |uFun (m : ℝ) - R * Real.sin ((m : ℝ) + φ)| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos hR] at h1
    change |uFun (m : ℝ) - R * Real.sin ((m : ℝ) + φ)| ≤ M / (m : ℝ) at ha
    have hsin1 : |Real.sin ((m : ℝ) + φ)| ≤ 1 := Real.abs_sin_le_one _
    have hMm_le : M / (m : ℝ) ≤ M := div_le_self hM hm1
    nlinarith
  have hu_eq : |uFun (m : ℝ)| = Real.sqrt (m : ℝ) * |besselY0 (m : ℝ)| := by
    unfold uFun
    rw [abs_mul, abs_of_pos hsqrt_pos]
  refine ⟨m, hm_N, ?_, ?_⟩
  · have hpos : 0 < Real.sqrt (m : ℝ) * |besselY0 (m : ℝ)| := by rw [← hu_eq]; linarith
    exact (mul_pos_iff_of_pos_left hsqrt_pos).mp hpos
  · have hsqrt_gt : (R + M) / ε < Real.sqrt (m : ℝ) := by
      have hsq : ((R + M) / ε) ^ 2 < (m : ℝ) := by
        have : (M2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hm0_M2 hm_ge
        linarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (R + M) / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    have hmul : R + M < ε * Real.sqrt (m : ℝ) := by
      have := (div_lt_iff₀ hε).mp hsqrt_gt
      linarith
    have h1 : Real.sqrt (m : ℝ) * |besselY0 (m : ℝ)| < ε * Real.sqrt (m : ℝ) := by
      rw [← hu_eq]; linarith
    nlinarith

private lemma a046963_props (R φ M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (hasymp : ∀ x : ℝ, 1 ≤ x → |Real.sqrt x * besselY0 x - R * Real.sin (x + φ)| ≤ M / x) :
    ∀ n : ℕ, 1 ≤ a046963 n ∧ 0 < |besselY0 (a046963 n : ℝ)| ∧
      a046963 n < a046963 (n + 1) ∧ |besselY0 (a046963 (n + 1) : ℝ)| < |besselY0 (a046963 n : ℝ)| := by
  have hbase : ∀ n : ℕ, 1 ≤ a046963 n ∧ 0 < |besselY0 (a046963 n : ℝ)| := by
    intro n
    induction n with
    | zero =>
      simp only [a046963, Nat.cast_one]
      refine ⟨le_rfl, ?_⟩
      exact lt_of_lt_of_le besselY0_one_pos (le_abs_self _)
    | succ n ih =>
      obtain ⟨hge, hpos⟩ := ih
      let S : Set ℕ :=
        {m : ℕ | a046963 n < m ∧ 0 < |besselY0 (m : ℝ)| ∧ |besselY0 (m : ℝ)| < |besselY0 (a046963 n : ℝ)|}
      have hne : S.Nonempty := exists_next_record R φ M hR hM hasymp (a046963 n) hpos
      have hmem : sInf S ∈ S := Nat.sInf_mem hne
      have hsucc : a046963 (n + 1) = sInf S := rfl
      have hlt : a046963 n < sInf S := hmem.1
      rw [hsucc]
      exact ⟨by omega, hmem.2.1⟩
  intro n
  obtain ⟨hge, hpos⟩ := hbase n
  let S : Set ℕ :=
    {m : ℕ | a046963 n < m ∧ 0 < |besselY0 (m : ℝ)| ∧ |besselY0 (m : ℝ)| < |besselY0 (a046963 n : ℝ)|}
  have hne : S.Nonempty := exists_next_record R φ M hR hM hasymp (a046963 n) hpos
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hsucc : a046963 (n + 1) = sInf S := rfl
  rw [hsucc]
  exact ⟨hge, hpos, hmem.1, hmem.2.2⟩

private lemma sin_nat_ne_zero {d : ℕ} (hd : 0 < d) : Real.sin (d : ℝ) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by
    intro h0
    subst h0
    simp only [Int.cast_zero, zero_mul] at hk
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  have hrat : Real.pi = (((d : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
    push_cast
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    field_simp
    linarith
  exact irrational_pi ⟨(d : ℚ) / (k : ℚ), hrat.symm⟩

private lemma exists_small_sin_arith {d : ℕ} (hd : 0 < d) (θ0 : ℝ) (K : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, K ≤ k ∧ |Real.sin (θ0 + (k : ℝ) * (d : ℝ))| < η := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / η)
  have hM_pos : 0 < M := by
    by_contra h
    push Not at h
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero h
    subst hM0
    have : (0 : ℝ) < 2 * Real.pi / η := div_pos (by linarith [Real.pi_pos]) hη
    simp only [Nat.cast_zero] at hM
    linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  let f : Fin (M + 1) → Fin M := fun i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((i : ℝ) * (d : ℝ) / (2 * Real.pi))), by
      have hf1 : Int.fract ((i : ℝ) * (d : ℝ) / (2 * Real.pi)) < 1 := Int.fract_lt_one _
      have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hmul : (M : ℝ) * Int.fract ((i : ℝ) * (d : ℝ) / (2 * Real.pi)) < (M : ℝ) := by
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))).mpr hmul⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hordered : ∃ p q : ℕ, p < q ∧
      Nat.floor ((M : ℝ) * Int.fract ((p : ℝ) * (d : ℝ) / (2 * Real.pi))) =
      Nat.floor ((M : ℝ) * Int.fract ((q : ℝ) * (d : ℝ) / (2 * Real.pi))) := by
    have hval : (f i).1 = (f j).1 := congrArg Fin.val hfeq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.1, j.1, hlt, hval⟩
    · exact ⟨j.1, i.1, hgt, hval.symm⟩
  obtain ⟨p, q, hpq, hfl⟩ := hordered
  let step : ℕ := q - p
  have hstep_pos : 0 < step := Nat.sub_pos_of_lt hpq
  let fp : ℝ := Int.fract ((p : ℝ) * (d : ℝ) / (2 * Real.pi))
  let fq : ℝ := Int.fract ((q : ℝ) * (d : ℝ) / (2 * Real.pi))
  have hdiff_fract : |fq - fp| < 1 / (M : ℝ) := by
    have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have h1 : (Nat.floor ((M : ℝ) * fp) : ℝ) ≤ (M : ℝ) * fp :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))
    have h2 : (M : ℝ) * fp < (Nat.floor ((M : ℝ) * fp) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (Nat.floor ((M : ℝ) * fq) : ℝ) ≤ (M : ℝ) * fq :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))
    have h4 : (M : ℝ) * fq < (Nat.floor ((M : ℝ) * fq) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl' : (Nat.floor ((M : ℝ) * fp) : ℝ) = (Nat.floor ((M : ℝ) * fq) : ℝ) := by
      dsimp only [fp, fq]
      exact_mod_cast hfl
    have habs : |(M : ℝ) * (fq - fp)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hMp] at habs
    rw [lt_div_iff₀ hMp]
    linarith
  let m : ℤ := ⌊(p : ℝ) * (d : ℝ) / (2 * Real.pi)⌋ - ⌊(q : ℝ) * (d : ℝ) / (2 * Real.pi)⌋
  let α : ℝ := (step : ℝ) * (d : ℝ) + (m : ℝ) * (2 * Real.pi)
  have hα_eq : α = (2 * Real.pi) * (fq - fp) := by
    simp only [α, fq, fp, Int.fract, m, step]
    rw [Nat.cast_sub (le_of_lt hpq)]
    push_cast
    field_simp [ne_of_gt h2pi_pos]
    ring
  have hα_lt : |α| < η := by
    rw [hα_eq, abs_mul, abs_of_pos h2pi_pos]
    have h1 : (2 * Real.pi) * |fq - fp| < (2 * Real.pi) * (1 / (M : ℝ)) :=
      mul_lt_mul_of_pos_left hdiff_fract h2pi_pos
    rw [mul_one_div] at h1
    have h2 : 2 * Real.pi / (M : ℝ) < η := by
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      rw [div_lt_iff₀ hMp]
      have := (div_lt_iff₀ hη).mp hM
      linarith
    linarith
  have hα_ne : α ≠ 0 := by
    intro h0
    have hm0 : m ≠ 0 := by
      intro hm
      have h0' : (step : ℝ) * (d : ℝ) + (m : ℝ) * (2 * Real.pi) = 0 := h0
      rw [hm] at h0'
      simp only [Int.cast_zero, zero_mul, add_zero] at h0'
      have hsd : (0 : ℝ) < (step : ℝ) * (d : ℝ) := by
        exact_mod_cast Nat.mul_pos hstep_pos hd
      linarith
    have hrat : Real.pi = (((-(step * d : ℤ) : ℚ) / ((2 * m : ℤ) : ℚ) : ℚ) : ℝ) := by
      push_cast
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
      field_simp
      linarith [show (step : ℝ) * (d : ℝ) + (m : ℝ) * (2 * Real.pi) = 0 from h0]
    exact irrational_pi ⟨(-(step * d : ℤ) : ℚ) / ((2 * m : ℤ) : ℚ), hrat.symm⟩
  let y0 : ℝ := θ0 + (K : ℝ) * (d : ℝ)
  have hex : ∃ (r : ℕ) (n : ℤ), |y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi)| ≤ |α| := by
    rcases lt_or_gt_of_ne hα_ne with hneg | hpos
    · let n : ℤ := ⌊y0 / (2 * Real.pi)⌋
      have hyn : (n : ℝ) * (2 * Real.pi) ≤ y0 := by
        have := Int.floor_le (y0 / (2 * Real.pi))
        exact (le_div_iff₀ h2pi_pos).mp this
      let r : ℕ := Nat.floor ((y0 - (n : ℝ) * (2 * Real.pi)) / (-α))
      refine ⟨r, n, ?_⟩
      have hma : 0 < -α := by linarith
      have hr1 : (r : ℝ) ≤ (y0 - (n : ℝ) * (2 * Real.pi)) / (-α) :=
        Nat.floor_le (div_nonneg (by linarith) (le_of_lt hma))
      have hr2 : (y0 - (n : ℝ) * (2 * Real.pi)) / (-α) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlo : 0 ≤ y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi) := by
        have := (le_div_iff₀ hma).mp hr1
        linarith
      have hhi : y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi) < -α := by
        have := (div_lt_iff₀ hma).mp hr2
        linarith
      rw [abs_of_nonneg hlo, abs_of_neg hneg]
      linarith
    · let n : ℤ := ⌈y0 / (2 * Real.pi)⌉
      have hyn : y0 ≤ (n : ℝ) * (2 * Real.pi) := by
        have := Int.le_ceil (y0 / (2 * Real.pi))
        exact (div_le_iff₀ h2pi_pos).mp this
      let r : ℕ := Nat.floor (((n : ℝ) * (2 * Real.pi) - y0) / α)
      refine ⟨r, n, ?_⟩
      have hr1 : (r : ℝ) ≤ ((n : ℝ) * (2 * Real.pi) - y0) / α :=
        Nat.floor_le (div_nonneg (by linarith) (le_of_lt hpos))
      have hr2 : ((n : ℝ) * (2 * Real.pi) - y0) / α < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have hhi : y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi) ≤ 0 := by
        have := (le_div_iff₀ hpos).mp hr1
        linarith
      have hlo : -α < y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi) := by
        have := (div_lt_iff₀ hpos).mp hr2
        linarith
      rw [abs_of_nonpos hhi, abs_of_pos hpos]
      linarith
  obtain ⟨r, n, hrn⟩ := hex
  refine ⟨K + r * step, Nat.le_add_right K (r * step), ?_⟩
  have hshift : θ0 + ((K + r * step : ℕ) : ℝ) * (d : ℝ) =
      (y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi)) + ((n - (r : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [y0, α]
    push_cast
    ring
  rw [hshift, Real.sin_add_int_mul_two_pi]
  exact lt_of_le_of_lt (Real.abs_sin_le_abs.trans hrn) hα_lt

/-!
## 5. Disproof of the linear recurrence for 046963
-/

private lemma disproof_core :
    ¬ (∀ n > 11, a046963 n + a046963 (n - 2) = 2 * a046963 (n - 1)) := by
  intro hconj
  obtain ⟨R, φ, M, hR, hM, hasymp⟩ := besselY0_asymptotic
  have hprops := a046963_props R φ M hR hM hasymp
  let a0 : ℕ := a046963 10
  have ha10_lt : a046963 10 < a046963 11 := (hprops 10).2.2.1
  let d : ℕ := a046963 11 - a046963 10
  have hd_pos : 0 < d := Nat.sub_pos_of_lt ha10_lt
  have harith : ∀ k : ℕ, a046963 (10 + k) = a0 + k * d := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [a0]
      | 1 =>
        show a046963 11 = a046963 10 + 1 * (a046963 11 - a046963 10)
        omega
      | k + 2 =>
        have hstep := hconj (10 + (k + 2)) (by omega)
        have h1 : 10 + (k + 2) - 2 = 10 + k := by omega
        have h2 : 10 + (k + 2) - 1 = 10 + (k + 1) := by omega
        rw [h1, h2, ih k (by omega), ih (k + 1) (by omega)] at hstep
        have : a046963 (10 + (k + 2)) + (a0 + k * d) = 2 * (a0 + (k + 1) * d) := hstep
        linarith
  let δ : ℝ := |Real.sin (d : ℝ)|
  have hδ_pos : 0 < δ := abs_pos.mpr (sin_nat_ne_zero hd_pos)
  have hδ_le : δ ≤ 1 := Real.abs_sin_le_one (d : ℝ)
  obtain ⟨K1, hK1⟩ := exists_nat_gt (16 * M / (R * δ))
  let K : ℕ := max K1 1
  obtain ⟨k, hkK, hsin_small⟩ :=
    exists_small_sin_arith hd_pos ((a0 : ℝ) + φ) K (by positivity : (0 : ℝ) < δ / 8)
  let xk : ℝ := (a046963 (10 + k) : ℝ)
  let xk1 : ℝ := (a046963 (10 + k + 1) : ℝ)
  have hxk_eq : xk = (a0 : ℝ) + (k : ℝ) * (d : ℝ) := by
    simp only [xk, harith k]
    push_cast
    ring
  have hxk1_eq : xk1 = xk + (d : ℝ) := by
    have : 10 + k + 1 = 10 + (k + 1) := by omega
    simp only [xk1, this, harith (k + 1), hxk_eq]
    push_cast
    ring
  have hxk_ge1 : 1 ≤ xk := by
    dsimp only [xk]
    exact_mod_cast (hprops (10 + k)).1
  have hxk1_ge1 : 1 ≤ xk1 := by
    dsimp only [xk1]
    exact_mod_cast (hprops (10 + k + 1)).1
  have hxk_ge_d : (d : ℝ) ≤ xk := by
    rw [hxk_eq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right K1 1) hkK
    nlinarith
  have hxk_gt_K1 : 16 * M / (R * δ) < xk := by
    have hk1 : (K1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left K1 1) hkK
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    rw [hxk_eq]
    nlinarith
  have hM_xk : M / xk < R * δ / 16 := by
    have h1 : 16 * M < R * δ * xk := by
      have := (div_lt_iff₀ (mul_pos hR hδ_pos)).mp hxk_gt_K1
      linarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 16)]
    linarith
  have hM_xk1 : M / xk1 < R * δ / 16 := by
    have hle : M / xk1 ≤ M / xk := by
      refine div_le_div_of_nonneg_left hM (by linarith) ?_
      rw [hxk1_eq]
      linarith
    linarith
  let θk : ℝ := xk + φ
  have hsin_θk : |Real.sin θk| < δ / 8 := by
    have hθ : θk = (a0 : ℝ) + φ + (k : ℝ) * (d : ℝ) := by
      dsimp only [θk]
      rw [hxk_eq]
      ring
    rw [hθ]
    exact hsin_small
  have hcos_θk : (7 / 8 : ℝ) < |Real.cos θk| := by
    have hsin_lt : |Real.sin θk| < 1 / 8 := by linarith
    have hsin_sq : (Real.sin θk) ^ 2 < 1 / 64 := by
      have : |Real.sin θk| ^ 2 < (1 / 8 : ℝ) ^ 2 := by nlinarith [abs_nonneg (Real.sin θk)]
      rw [sq_abs] at this
      linarith
    have hcos_sq : (49 / 64 : ℝ) < (Real.cos θk) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θk]
    have hsq : (7 / 8 : ℝ) ^ 2 < |Real.cos θk| ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (Real.cos θk)]
  have hsin_θk1 : (3 / 4 : ℝ) * δ < |Real.sin (xk1 + φ)| := by
    have hθ1 : xk1 + φ = θk + (d : ℝ) := by simp only [θk, hxk1_eq]; ring
    rw [hθ1, Real.sin_add]
    have htri : |Real.cos θk * Real.sin (d : ℝ)| - |Real.sin θk * Real.cos (d : ℝ)| ≤
        |Real.sin θk * Real.cos (d : ℝ) + Real.cos θk * Real.sin (d : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (Real.cos θk * Real.sin (d : ℝ))
        (-(Real.sin θk * Real.cos (d : ℝ)))
      simpa [sub_neg_eq_add, add_comm, abs_neg] using this
    rw [abs_mul, abs_mul] at htri
    have hcosd : |Real.cos (d : ℝ)| ≤ 1 := Real.abs_cos_le_one (d : ℝ)
    have h1 : |Real.sin θk| * |Real.cos (d : ℝ)| ≤ δ / 8 := by
      have := mul_le_mul_of_nonneg_left hcosd (abs_nonneg (Real.sin θk))
      linarith
    have h2 : (7 / 8 : ℝ) * δ < |Real.cos θk| * δ := by nlinarith
    linarith
  have huk_ub : |uFun xk| < (3 / 16 : ℝ) * R * δ := by
    have h1 := hasymp xk hxk_ge1
    change |uFun xk - R * Real.sin θk| ≤ M / xk at h1
    have h2 : |uFun xk| - |R * Real.sin θk| ≤ |uFun xk - R * Real.sin θk| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos hR] at h2
    nlinarith
  have huk1_lb : (11 / 16 : ℝ) * R * δ < |uFun xk1| := by
    have h1 := hasymp xk1 hxk1_ge1
    change |uFun xk1 - R * Real.sin (xk1 + φ)| ≤ M / xk1 at h1
    have h2 : |R * Real.sin (xk1 + φ)| - |uFun xk1| ≤ |uFun xk1 - R * Real.sin (xk1 + φ)| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos hR] at h2
    nlinarith
  have hsqrt_ratio : Real.sqrt xk1 < 2 * Real.sqrt xk := by
    have hle : xk1 ≤ 2 * xk := by rw [hxk1_eq]; linarith
    have hlt : xk1 < 4 * xk := by linarith
    have h4 : Real.sqrt (4 * xk) = 2 * Real.sqrt xk := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
    rw [← h4]
    exact Real.sqrt_lt_sqrt (by linarith) hlt
  have hsqrt_xk : 0 < Real.sqrt xk := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_xk1 : 0 < Real.sqrt xk1 := Real.sqrt_pos.mpr (by linarith)
  have hY0_xk : |besselY0 xk| < (3 / 16 : ℝ) * (R * δ / Real.sqrt xk) := by
    have hu_eq : |uFun xk| = Real.sqrt xk * |besselY0 xk| := by
      unfold uFun; rw [abs_mul, abs_of_pos hsqrt_xk]
    have h1 : |besselY0 xk| < ((3 / 16 : ℝ) * R * δ) / Real.sqrt xk := by
      rw [lt_div_iff₀ hsqrt_xk, mul_comm]
      linarith
    have h2 : ((3 / 16 : ℝ) * R * δ) / Real.sqrt xk = (3 / 16 : ℝ) * (R * δ / Real.sqrt xk) := by
      ring
    linarith
  have hY0_xk1 : (11 / 32 : ℝ) * (R * δ / Real.sqrt xk) < |besselY0 xk1| := by
    have hu_eq : |uFun xk1| = Real.sqrt xk1 * |besselY0 xk1| := by
      unfold uFun; rw [abs_mul, abs_of_pos hsqrt_xk1]
    have h1 : ((11 / 16 : ℝ) * R * δ) / Real.sqrt xk1 < |besselY0 xk1| := by
      rw [div_lt_iff₀ hsqrt_xk1, mul_comm]
      linarith
    have h2 : ((11 / 32 : ℝ) * R * δ) / Real.sqrt xk <
        ((11 / 16 : ℝ) * R * δ) / Real.sqrt xk1 := by
      rw [div_lt_div_iff₀ hsqrt_xk hsqrt_xk1]
      have hpos : 0 < (11 / 32 : ℝ) * R * δ := by positivity
      have hmul : (11 / 32 : ℝ) * R * δ * Real.sqrt xk1 <
          (11 / 32 : ℝ) * R * δ * (2 * Real.sqrt xk) :=
        mul_lt_mul_of_pos_left hsqrt_ratio hpos
      linarith
    have h3 : ((11 / 32 : ℝ) * R * δ) / Real.sqrt xk = (11 / 32 : ℝ) * (R * δ / Real.sqrt xk) := by
      ring
    linarith
  have hdec : |besselY0 xk1| < |besselY0 xk| := (hprops (10 + k)).2.2.2
  have hpos_rhs : 0 < R * δ / Real.sqrt xk := by positivity
  linarith

end OMA.OEIS_A046963

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a046963.main) :=
  OMA.OEIS_A046963.disproof_core
